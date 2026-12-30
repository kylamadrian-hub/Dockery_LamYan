/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.Mixture.Tilt.Variations
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Exponential sums: the value at `0` is controlled by the `L²(0, 1)` norm

For fixed real frequencies `f₁, …, f_m` and a finite-dimensional normed space `F`, the value at
`s = 0` of the exponential sum `p(s) = ∑ᵢ e^{-s fᵢ} cᵢ` (`cᵢ ∈ F`) is bounded by its `L²(0, 1)`
norm, with a constant that depends only on the frequencies: `‖p(0)‖² ≤ C ∫₀¹ ‖p(s)‖² ds`. The
proof is the finite-dimensional compactness argument on a complement of the subspace of
coefficients with `p = 0` on `(0, 1)` (no linear independence of the exponentials is needed).

Application to the tilted family (`varVec_zero_sq_le_integral`): for rates `kᵢ ≥ 0`, there is
`C` such that for all `v > 0` and all directions `g`, `‖δ_g M(0)‖² ≤ C ∫₀¹ ‖δ_g M(s)‖² ds`, since
`U(s)² δ_g M(s) = ∑_{i,j} e^{-s(kᵢ+kⱼ)} vⱼ(kᵢ − kⱼ) gᵢ` and `0 < U(s) ≤ U(0)` for `s ≥ 0`.

## Main statements

* `Dockery.Internal.Linf.expSum_sq_norm_zero_le_integral`.
* `Dockery.Internal.Linf.varVec_zero_sq_le_integral`.
-/

public section

namespace Dockery.Internal.Linf

open Set Filter Topology MeasureTheory Finset Dockery.Internal.ALG2

/-- A continuous nonnegative function that is positive at a point of `(0, 1)` has positive
integral over `(0, 1)`. -/
private theorem intervalIntegral_pos_of_continuous_of_pos {g : ℝ → ℝ} (hg : Continuous g)
    (hg0 : ∀ s, 0 ≤ g s) {s₀ : ℝ} (hs₀ : s₀ ∈ Ioo (0 : ℝ) 1) (hpos : 0 < g s₀) :
    0 < ∫ s in (0 : ℝ)..1, g s := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (isOpen_lt continuous_const hg) s₀ hpos
  set e : ℝ := min (δ / 2) (min (s₀ / 2) ((1 - s₀) / 2)) with he
  have he0 : 0 < e := lt_min (by positivity) (lt_min (by linarith [hs₀.1]) (by linarith [hs₀.2]))
  have he1 : e ≤ δ / 2 := min_le_left _ _
  have he2 : e ≤ s₀ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have he3 : e ≤ (1 - s₀) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have h1 : 0 < ∫ s in (s₀ - e)..(s₀ + e), g s := by
    refine intervalIntegral.intervalIntegral_pos_of_pos_on (hg.intervalIntegrable _ _)
      (fun s hs ↦ ?_) (by linarith)
    have : s ∈ Metric.ball s₀ δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hs.1, hs.2]
    exact hball this
  refine h1.trans_le (intervalIntegral.integral_mono_interval (by linarith [hs₀.1])
    (by linarith) (by linarith [hs₀.2]) (Eventually.of_forall hg0)
    (hg.intervalIntegrable _ _))

/-- **The value at `0` of an exponential sum is controlled by its `L²(0, 1)` norm.** For real
frequencies `fᵢ` (`i` in a finite type) and a finite-dimensional normed space `F`, there is
`C ≥ 0` with `‖∑ᵢ cᵢ‖² ≤ C ∫₀¹ ‖∑ᵢ e^{-s fᵢ} cᵢ‖² ds` for all `c : ι → F`. -/
theorem expSum_sq_norm_zero_le_integral {ι : Type*} [Fintype ι] (f : ι → ℝ)
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ c : ι → F,
      ‖∑ i, c i‖ ^ 2 ≤ C * ∫ s in (0 : ℝ)..1, ‖∑ i, Real.exp (-s * f i) • c i‖ ^ 2 := by
  classical
  set p : (ι → F) → ℝ → F := fun c s ↦ ∑ i, Real.exp (-s * f i) • c i with hpdef
  have hp_cont : Continuous fun q : (ι → F) × ℝ ↦ p q.1 q.2 := by
    simp only [hpdef]
    fun_prop
  have hp_cont' : ∀ c, Continuous (p c) := fun c ↦
    hp_cont.comp (Continuous.prodMk continuous_const continuous_id)
  have hp_add : ∀ c c' s, p (c + c') s = p c s + p c' s := fun c c' s ↦ by
    simp only [hpdef, Pi.add_apply, smul_add, Finset.sum_add_distrib]
  have hp_smul : ∀ (t : ℝ) c s, p (t • c) s = t • p c s := fun t c s ↦ by
    simp only [hpdef, Pi.smul_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ smul_comm _ _ _
  have hp0 : ∀ c, p c 0 = ∑ i, c i := fun c ↦ by simp [hpdef]
  set Q : (ι → F) → ℝ := fun c ↦ ∫ s in (0 : ℝ)..1, ‖p c s‖ ^ 2 with hQdef
  have hQ_nonneg : ∀ c, 0 ≤ Q c := fun c ↦
    intervalIntegral.integral_nonneg zero_le_one fun s _ ↦ sq_nonneg _
  have hc2 : Continuous (Function.uncurry fun c s ↦ ‖p c s‖ ^ 2) := by
    change Continuous fun q : (ι → F) × ℝ ↦ ‖p q.1 q.2‖ ^ 2
    fun_prop
  have hQ_cont : Continuous Q :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc2 0 1
  have hQ_smul : ∀ (t : ℝ) c, Q (t • c) = t ^ 2 * Q c := fun t c ↦ by
    simp only [hQdef, hp_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    exact intervalIntegral.integral_const_mul _ _
  -- the subspace of coefficients whose sum vanishes on `(0, 1)`
  let K : Submodule ℝ (ι → F) :=
    { carrier := {c | ∀ s ∈ Ioo (0 : ℝ) 1, p c s = 0}
      add_mem' := fun {a b} ha hb s hs ↦ by
        simp only [mem_ofPred_eq] at ha hb ⊢; rw [hp_add, ha s hs, hb s hs, add_zero]
      zero_mem' := fun s _ ↦ by simp [hpdef]
      smul_mem' := fun t c hc s hs ↦ by
        simp only [mem_ofPred_eq] at hc ⊢; rw [hp_smul, hc s hs, smul_zero] }
  have hK0 : ∀ c ∈ K, p c 0 = 0 := fun c hc ↦ by
    have hcl : (0 : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by
      rw [closure_Ioo zero_ne_one]; exact ⟨le_rfl, zero_le_one⟩
    have h := Set.EqOn.of_subset_closure (f := p c) (g := fun _ ↦ (0 : F))
      (fun s hs ↦ hc s hs) (hp_cont' c).continuousOn continuousOn_const subset_closure
      subset_rfl
    exact h hcl
  have hKQ : ∀ c, ∀ k ∈ K, Q (k + c) = Q c := fun c k hk ↦ by
    simp only [hQdef]
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      ← setIntegral_congr_set Ioo_ae_eq_Ioc, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    simp only [hp_add, hk s hs, zero_add]
  obtain ⟨W, hKW⟩ := Submodule.exists_isCompl K
  -- a lower bound for `Q` on `W`
  have hW_pos : ∀ w ∈ W, w ≠ 0 → 0 < Q w := by
    intro w hw hw0
    have hwK : w ∉ K := fun h ↦ hw0 ((Submodule.disjoint_def.1 hKW.disjoint) w h hw)
    simp only [K, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, mem_ofPred_eq,
      not_forall] at hwK
    obtain ⟨s₀, hs₀, hne⟩ := hwK
    exact intervalIntegral_pos_of_continuous_of_pos ((hp_cont' w).norm.pow 2)
      (fun s ↦ sq_nonneg _) hs₀ (by positivity)
  obtain ⟨μ, hμ, hμW⟩ : ∃ μ : ℝ, 0 < μ ∧ ∀ w ∈ W, μ * ‖w‖ ^ 2 ≤ Q w := by
    set T : Set (ι → F) := (W : Set (ι → F)) ∩ Metric.sphere 0 1 with hT
    have hTc : IsCompact T :=
      (isCompact_sphere (0 : ι → F) 1).inter_left W.isClosed_of_finiteDimensional
    rcases T.eq_empty_or_nonempty with hTe | hTne
    · refine ⟨1, one_pos, fun w hw ↦ ?_⟩
      by_cases hw0 : w = 0
      · simp [hw0, hQ_nonneg]
      exfalso
      have hn : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw0
      have hmem : ‖w‖⁻¹ • w ∈ T := ⟨W.smul_mem _ hw, by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]⟩
      rw [hTe] at hmem; exact hmem
    obtain ⟨w₁, hw₁T, hmin⟩ := hTc.exists_isMinOn hTne hQ_cont.continuousOn
    have hw₁0 : w₁ ≠ 0 := by
      intro h; have := hw₁T.2; rw [h, mem_sphere_zero_iff_norm, norm_zero] at this
      exact zero_ne_one this
    refine ⟨Q w₁, hW_pos w₁ hw₁T.1 hw₁0, fun w hw ↦ ?_⟩
    by_cases hw0 : w = 0
    · simp [hw0, hQ_nonneg]
    have hn : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw0
    have hmem : ‖w‖⁻¹ • w ∈ T := ⟨W.smul_mem _ hw, by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]⟩
    have h1 : Q w₁ ≤ Q (‖w‖⁻¹ • w) := hmin hmem
    rw [hQ_smul] at h1
    have h2 : 0 < ‖w‖ ^ 2 := by positivity
    calc Q w₁ * ‖w‖ ^ 2 ≤ ‖w‖⁻¹ ^ 2 * Q w * ‖w‖ ^ 2 := mul_le_mul_of_nonneg_right h1 h2.le
      _ = Q w := by field_simp
  -- the bound
  set B : ℝ := (Fintype.card ι : ℝ) with hB
  refine ⟨B ^ 2 / μ, by positivity, fun c ↦ ?_⟩
  obtain ⟨k, hk, w, hw, hkw⟩ := Submodule.mem_sup.1 (hKW.sup_eq_top ▸ Submodule.mem_top (x := c))
  have hLc : ∑ i, c i = p w 0 := by
    rw [← hp0, ← hkw, hp_add, hK0 k hk, zero_add]
  have hQc : Q c = Q w := by rw [← hkw, hKQ w k hk]
  have hLw : ‖p w 0‖ ≤ B * ‖w‖ := by
    rw [hp0]
    calc ‖∑ i, w i‖ ≤ ∑ i, ‖w i‖ := norm_sum_le _ _
      _ ≤ ∑ _i : ι, ‖w‖ := Finset.sum_le_sum fun i _ ↦ norm_le_pi_norm w i
      _ = B * ‖w‖ := by simp [hB]
  rw [hLc]
  change ‖p w 0‖ ^ 2 ≤ B ^ 2 / μ * Q c
  rw [hQc]
  have h1 : ‖p w 0‖ ^ 2 ≤ B ^ 2 * ‖w‖ ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hLw 2
  have h2 := hμW w hw
  calc ‖p w 0‖ ^ 2 ≤ B ^ 2 * ‖w‖ ^ 2 := h1
    _ = B ^ 2 / μ * (μ * ‖w‖ ^ 2) := by field_simp
    _ ≤ B ^ 2 / μ * Q w := mul_le_mul_of_nonneg_left h2 (by positivity)

section Tilt

open Dockery.Internal.ALG7

variable {N : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `U(s)² δ_g M(s) = ∑_{i,j} e^{-s(kᵢ+kⱼ)} vⱼ(kᵢ − kⱼ) gᵢ`. -/
theorem tiltU_sq_smul_varVec (k v : Fin N → ℝ) (s : ℝ) (g : Fin N → E)
    (hU : tiltU univ k v s ≠ 0) :
    tiltU univ k v s ^ 2 • varVec univ k v s g =
      ∑ q : Fin N × Fin N,
        Real.exp (-s * (k q.1 + k q.2)) • ((v q.2 * (k q.1 - k q.2)) • g q.1) := by
  simp only [varVec, Finset.smul_sum, smul_smul, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_smul]
  congr 1
  have e1 : tiltU univ k v s ^ 2 * dMean univ k v s i =
      Real.exp (-s * k i) * (k i * tiltU univ k v s - tiltZ univ k v 1 s) := by
    simp only [dMean, tiltMean]
    field_simp
  rw [e1]
  simp only [tiltU, tiltZ, pow_one, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show -s * (k i + k j) = -s * k i + -s * k j by ring, Real.exp_add]
  ring

/-- **`δ_g M(0)` is controlled by `∫₀¹ ‖δ_g M(s)‖²`**, uniformly in the positive densities `v`:
for rates `kᵢ ≥ 0` there is `C ≥ 0` with `‖δ_g M(0)‖² ≤ C ∫₀¹ ‖δ_g M(s)‖² ds` for all `v > 0`
and all directions `g`. -/
theorem varVec_zero_sq_le_integral [FiniteDimensional ℝ E] (k : Fin N → ℝ) (hk : ∀ i, 0 ≤ k i) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : Fin N → ℝ, (∀ i, 0 < v i) → ∀ g : Fin N → E,
      ‖varVec univ k v 0 g‖ ^ 2 ≤ C * ∫ s in (0 : ℝ)..1, ‖varVec univ k v s g‖ ^ 2 := by
  obtain ⟨C, hC0, hC⟩ := expSum_sq_norm_zero_le_integral
    (fun q : Fin N × Fin N ↦ k q.1 + k q.2) E
  refine ⟨C, hC0, fun v hv g ↦ ?_⟩
  rcases isEmpty_or_nonempty (Fin N) with hN | hN
  · have h0 : varVec univ k v 0 g = 0 := by simp [varVec]
    rw [h0, norm_zero, sq, mul_zero]
    exact mul_nonneg hC0 (intervalIntegral.integral_nonneg zero_le_one fun s _ ↦ sq_nonneg _)
  set U : ℝ → ℝ := fun s ↦ tiltU univ k v s with hUdef
  have hU : ∀ s, 0 < U s := fun s ↦
    Finset.sum_pos (fun i _ ↦ mul_pos (Real.exp_pos _) (hv i)) Finset.univ_nonempty
  have hUle : ∀ s, 0 ≤ s → U s ≤ U 0 := fun s hs ↦ by
    simp only [hUdef, tiltU]
    refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (hv i).le
    rw [Real.exp_le_exp]; nlinarith [hk i]
  have hUc : Continuous U := by simp only [hUdef, tiltU]; fun_prop
  set c : Fin N × Fin N → E := fun q ↦ (v q.2 * (k q.1 - k q.2)) • g q.1 with hc
  have hp : ∀ s, ∑ q : Fin N × Fin N, Real.exp (-s * (k q.1 + k q.2)) • c q =
      U s ^ 2 • varVec univ k v s g := fun s ↦
    (tiltU_sq_smul_varVec k v s g (hU s).ne').symm
  have hvv : ∀ s, varVec univ k v s g = (U s ^ 2)⁻¹ •
      ∑ q : Fin N × Fin N, Real.exp (-s * (k q.1 + k q.2)) • c q := fun s ↦ by
    rw [hp, smul_smul, inv_mul_cancel₀ (pow_ne_zero 2 (hU s).ne'), one_smul]
  have hvc : Continuous fun s ↦ ‖varVec univ k v s g‖ ^ 2 := by
    simp only [hvv]
    refine (Continuous.smul ((hUc.pow 2).inv₀ fun s ↦ pow_ne_zero 2 (hU s).ne') ?_).norm.pow 2
    fun_prop
  have hnorm : ∀ s, ‖U s ^ 2 • varVec univ k v s g‖ ^ 2 =
      U s ^ 4 * ‖varVec univ k v s g‖ ^ 2 := fun s ↦ by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), mul_pow]; ring
  have h1 := hC c
  have h0 : ∑ q, c q = U 0 ^ 2 • varVec univ k v 0 g := by
    rw [← hp 0]; simp
  rw [h0, hnorm] at h1
  simp only [hp, hnorm] at h1
  have h2 : ∫ s in (0 : ℝ)..1, U s ^ 4 * ‖varVec univ k v s g‖ ^ 2 ≤
      U 0 ^ 4 * ∫ s in (0 : ℝ)..1, ‖varVec univ k v s g‖ ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on zero_le_one
      (((hUc.pow 4).mul hvc).intervalIntegrable _ _)
      ((continuous_const.mul hvc).intervalIntegrable _ _) fun s hs ↦ ?_
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    exact pow_le_pow_left₀ (hU s).le (hUle s hs.1) 4
  have hU4 : 0 < U 0 ^ 4 := pow_pos (hU 0) 4
  have h3 : U 0 ^ 4 * ‖varVec univ k v 0 g‖ ^ 2 ≤
      U 0 ^ 4 * (C * ∫ s in (0 : ℝ)..1, ‖varVec univ k v s g‖ ^ 2) := by
    calc U 0 ^ 4 * ‖varVec univ k v 0 g‖ ^ 2 ≤ C * (U 0 ^ 4 *
          ∫ s in (0 : ℝ)..1, ‖varVec univ k v s g‖ ^ 2) :=
          h1.trans (mul_le_mul_of_nonneg_left h2 hC0)
      _ = U 0 ^ 4 * (C * ∫ s in (0 : ℝ)..1, ‖varVec univ k v s g‖ ^ 2) := by ring
  exact le_of_mul_le_mul_left h3 hU4

end Tilt

end Dockery.Internal.Linf
