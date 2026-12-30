/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.Linf.ThmB.Density

/-!
# The dissipation inequality of Theorem B for strong solutions

At every time `t > 0` a strong solution is `C¹` in space up to the boundary, so the pointwise
dissipation inequality (reserve `η = 0.282`, `Dockery.Internal.Port3.pointwise_dissipationp`) and
the density estimate (Corollary 4.6.2, `cor362_integrated_linf`) hold at every time. As in
`Dockery.Internal.Linf.dissipation_key_linf` (Theorem C), the right-hand side is the integral of
the dissipation integrand; the identity with `−ℰ'(t)` is the a.e.-in-time statement
`Dockery.Internal.Linf.LinfEnergyIdentity`.

## Main statements

* `contDiffOn_one_of_hasFDerivAt_of_isOpen`: a function with a continuous derivative on an open
  set is `C¹` there.
* `dissipation_key_B_linf`: `κ (∫_Ω (S − θ)² + ∑_{i ≠ 1} ∫_Ω uᵢ |Dθ|²) ≤ ∫_Ω dissipIntegrand`
  for every `t ≥ 1`, for the normalized profile `20/33 ≤ θ ≤ e^{0.56}·20/33`, under (1.3).

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, revision of 29 December 2026 (bounded measurable `m`), §4.2, §4.4 (Proposition 4.4.1),
  §4.6 (Corollary 4.6.2 and the proof of Theorem B).
-/

public section

namespace Dockery.Internal.Linf

open Set MeasureTheory TauCeti.PDE InnerProductSpace
open scoped NNReal RealInnerProductSpace Gradient
open Dockery.Internal.KEY

/-- A function with a continuous derivative on an open set is `C¹` there. -/
theorem contDiffOn_one_of_hasFDerivAt_of_isOpen {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} (hs : IsOpen s) {f : E → ℝ} {f' : E → E →L[ℝ] ℝ}
    (hf : ∀ x ∈ s, HasFDerivAt f (f' x) x) (hc : ContinuousOn f' s) : ContDiffOn ℝ 1 f s := by
  have h := (contDiffOn_succ_iff_fderiv_of_isOpen (𝕜 := ℝ) (n := 0) (f := f) hs).2
    ⟨fun x hx ↦ (hf x hx).differentiableAt.differentiableWithinAt, by simp,
      contDiffOn_zero.2 (hc.congr fun x hx ↦ (hf x hx).fderiv)⟩
  simpa using h

section Key

open Dockery.Internal.Port3 Dockery.Internal.ALG1 Dockery.Internal.ALG2 Dockery.Proof
  Dockery.Internal.N1

/-- **The dissipation inequality of Theorem B for strong solutions** (as in the proof of
Proposition 4.4.1, with Corollary 4.6.2 as density estimate and the reserve `η = 0.282`;
smooth bounded connected `Ω`, any `n`, `m` of any sign, `m ≤ Mθ` a.e., `θ(x) ≤ e^Θ θ(y)`,
`(M − 1)Θ < 1.128`, normalized `θ`). There is `κ > 0` such that for every `t ≥ 1`,
`κ (∫_Ω (S − θ)² + ∑_{i ≠ 1} ∫_Ω uᵢ |Dθ|²) ≤ ∫_Ω dissipIntegrand`, the integrand being
integrable. As `Dockery.Internal.THMB.dissipation_key_B`, whose right-hand side `−ℰ'(t)` is
replaced by the integral it equals (`LinfEnergyIdentity`, a.e. in `t`). -/
theorem dissipation_key_B_linf (h41 : lemma41p 0.282) {n : ℕ} (hn : 0 < n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩs : IsSmoothConnectedDomain Ω)
    {m : EuclideanSpace ℝ (Fin n) → ℝ}
    (hm_meas : AEStronglyMeasurable m (volume.restrict Ω))
    (hm_bdd : ∃ K : ℝ, ∀ᵐ x ∂(volume.restrict Ω), |m x| ≤ K)
    {N : ℕ} (hN : 2 ≤ N) {d : Fin N → ℝ} (hd_pos : ∀ i, 0 < d i) (hd_mono : StrictMono d)
    {u₀ : Fin N → EuclideanSpace ℝ (Fin n) → ℝ} (hu₀_cont : ∀ i, ContinuousOn (u₀ i) (closure Ω))
    (hu₀_nonneg : ∀ i, ∀ x ∈ closure Ω, 0 ≤ u₀ i x) (hu₀_ne : ∀ i, ∃ x ∈ closure Ω, u₀ i x ≠ 0)
    {u : Fin N → ℝ → EuclideanSpace ℝ (Fin n) → ℝ} (hu : Dockery.Linf.IsStrongSolution Ω m d u₀ u)
    {θ : EuclideanSpace ℝ (Fin n) → ℝ} (hθ : IsSteadyLinf Ω m (d ⟨0, by omega⟩) θ)
    (hθpos : ∀ x ∈ closure Ω, 0 < θ x)
    {Mr Θ : ℝ} (hMr : ∀ᵐ x ∂(volume.restrict Ω), m x ≤ Mr * θ x)
    (hΘ : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, θ x ≤ Real.exp Θ * θ y)
    (h13b : (Mr - 1) * Θ < 1.128)
    (hnorm : ∀ x ∈ closure Ω, 20 / 33 ≤ θ x ∧ θ x ≤ Real.exp 0.56 * (20 / 33)) :
    ∃ κ > 0, ∀ t ≥ (1 : ℝ),
      IntegrableOn (dissipIntegrand (d ⟨0, by omega⟩) d θ (weightW (d ⟨0, by omega⟩) d θ)
        (coefF (d ⟨0, by omega⟩) d θ) (fun j ↦ u j t)) Ω ∧
      κ * ((∫ x in Ω, (∑ j, u j t x - θ x) ^ 2) +
        ∑ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin N),
          ∫ x in Ω, u i t x * ‖fderiv ℝ θ x‖ ^ 2) ≤
      ∫ x in Ω, dissipIntegrand (d ⟨0, by omega⟩) d θ (weightW (d ⟨0, by omega⟩) d θ)
        (coefF (d ⟨0, by omega⟩) d θ) (fun j ↦ u j t) x := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  have hM : 1 ≤ M := by omega
  set i₀ : Fin (M + 1) := ⟨0, M.succ_pos⟩ with hi₀
  set i₁ : Fin (M + 1) := ⟨1, by omega⟩ with hi₁
  set d₀ := d i₀ with hd₀def
  have hd₀ : 0 < d₀ := hd_pos _
  have hΩo : IsOpen Ω := hΩs.isOpen
  have hΩb : Bornology.IsBounded Ω := hΩs.isBounded
  have hcpt : IsCompact (closure Ω) := hΩb.isCompact_closure
  have hms : MeasurableSet Ω := hΩo.measurableSet
  have hG : GreenC1 Ω := greenC1_of_isSmoothConnectedDomain hΩs
  have hθc : ContinuousOn θ (closure Ω) := hθ.1
  obtain ⟨bDθ, hθd⟩ := hθ.bcOn_fderiv hΩo hcpt
  obtain ⟨-, -, -, -, hθ1, -⟩ := hθ.data hΩo
  have hω : ∀ x ∈ closure Ω, 0 ≤ omegaOf θ x ∧ omegaOf θ x ≤ 14 / 25 := fun x hx ↦
    omegaOf_mem (hnorm x hx)
  -- Corollary 4.6.2 at `η = 0.282`
  have hMΘ : (Mr - 1) * Θ < 4 * 0.282 := by linarith
  set c₁ := Dockery.Internal.L361.cor362Const 0.282 ((Mr - 1) * Θ) with hc₁def
  have hc₁ : 0 < c₁ := Dockery.Internal.L361.cor362Const_pos (by norm_num) hMΘ
  -- facts 1 and 2: a uniform bound and positivity at positive times
  obtain ⟨C, hC⟩ := exists_bound_of_isStrongSolution hn hΩs hm_meas hm_bdd hd_pos hu
    hu₀_cont hu₀_nonneg
  have hpos : ∀ j, ∀ t > (0 : ℝ), ∀ x ∈ closure Ω, 0 < u j t x := fun j t ht x hx ↦
    pos_of_isStrongSolution hΩs hm_meas hm_bdd hd_pos hu hu₀_nonneg j (hu₀_ne j) ht hx
  -- the spatial derivative of the solution, continuous on `Ω̄ × (0, ∞)`
  choose Du hDuc hDu using fun j ↦ ((hu j).2.2.2.1).2
  -- the weights and coefficients
  set w := weightW d₀ d θ with hwdef
  set f := coefF d₀ d θ with hfdef
  have hwc : ∀ j, ContinuousOn (w j) (closure Ω) := fun j ↦
    continuousOn_weightW hθc hθpos hω _ d j
  have hw1 : ∀ j, ContDiffOn ℝ 1 (w j) Ω := fun j ↦
    contDiffOn_weightW hθ1 (fun x hx ↦ hθpos x (subset_closure hx))
      (fun x hx ↦ (hω x (subset_closure hx)).2) d₀ d j
  have hf1 : ∀ i, ContDiffOn ℝ 1 (f i) Ω := fun i ↦
    contDiffOn_coefF hθ1 (fun x hx ↦ hθpos x (subset_closure hx))
      (fun x hx ↦ (hω x (subset_closure hx)).2) hd₀.ne' hd_pos i
  have hfc : ∀ i, ContinuousOn (f i) (closure Ω) := fun i ↦
    continuousOn_coefF hθc hθpos hω (Nat.succ_pos M) hd_pos i
  have hwd : ∀ j, ∀ x ∈ Ω, HasFDerivAt (w j) (fderiv ℝ (w j) x) x := fun j x hx ↦
    (((hw1 j).differentiableOn one_ne_zero x hx).differentiableAt (hΩo.mem_nhds hx)).hasFDerivAt
  have hfd : ∀ i, ∀ x ∈ Ω, HasFDerivAt (f i) (fderiv ℝ (f i) x) x := fun i x hx ↦
    (((hf1 i).differentiableOn one_ne_zero x hx).differentiableAt (hΩo.mem_nhds hx)).hasFDerivAt
  have hDw : ∀ j, BCOn Ω (fderiv ℝ (w j)) := fun j ↦
    bcOn_fderiv_weightW hΩo hcpt hθc hθ1 hθpos hω bDθ d₀ d j
  have hDf : ∀ i, BCOn Ω (fderiv ℝ (f i)) := fun i ↦
    bcOn_fderiv_coefF hΩo hcpt hθc hθ1 hθpos hω bDθ hd₀.ne' hd_pos i
  obtain ⟨Wb, hWb0, hWb⟩ := exists_bound_family hcpt hwc
  have hd_le : ∀ k, d₀ ≤ d k := fun k ↦ hd_mono.monotone (Fin.mk_le_mk.2 (Nat.zero_le _))
  have hw1' : ∀ k, ∀ x ∈ closure Ω, 1 ≤ w k x := fun k x hx ↦ by
    have hr := Dockery.Internal.ALG8.rOf_nonneg (hω x hx).1 (hω x hx).2
    have hl : d₀ / d k ≤ 1 := (div_le_one (hd_pos k)).2 (hd_le k)
    exact Real.one_le_exp (mul_nonneg hr (by linarith))
  -- `τ₂ = 1 − d₁/d₂ > 0`
  set τ₁ : ℝ := 1 - d₀ / d i₁ with hτ₁
  have hτ₁pos : 0 < τ₁ := by
    have : d₀ < d i₁ := hd_mono (Fin.mk_lt_mk.2 (by omega))
    have : d₀ / d i₁ < 1 := (div_lt_one (hd_pos _)).2 this
    linarith
  have hτ : ∀ k : Fin (M + 1), k ≠ i₀ → τ₁ ≤ 1 - d₀ / d k := fun k hk ↦ by
    have hk1 : i₁ ≤ k := Fin.mk_le_mk.2 (by
      have : (k : ℕ) ≠ 0 := fun h ↦ hk (Fin.ext h)
      omega)
    have : d₀ / d k ≤ d₀ / d i₁ :=
      div_le_div_of_nonneg_left hd₀.le (hd_pos _) (hd_mono.monotone hk1)
    linarith
  -- constants
  set C' := max C 0 with hC'
  set Ub : ℝ := (M + 1) * (Wb * C') + 1 with hUb
  have hUb : 0 < Ub := by positivity
  set θmax : ℝ := Real.exp 0.56 * (20 / 33) with hθmax
  have hθmax : 0 < θmax := by positivity
  set c₂ : ℝ := 1 / 10000 * d₀ * τ₁ / (Ub * θmax ^ 2) with hc₂
  have hc₂pos : 0 < c₂ := by positivity
  refine ⟨min c₁ c₂, lt_min hc₁ hc₂pos, fun t ht ↦ ?_⟩
  have ht0 : (0 : ℝ) < t := lt_of_lt_of_le one_pos ht
  -- the data at time `t`
  set v : Fin (M + 1) → EuclideanSpace ℝ (Fin n) → ℝ := fun j ↦ u j t with hvdef
  have hvc : ∀ j, ContinuousOn (v j) (closure Ω) := fun j ↦
    continuousOn_slice_of_continuousOn_prod (G := u j) (hu j).1 (mem_Ici.2 ht0.le)
  have hvpos : ∀ j, ∀ x ∈ closure Ω, 0 < v j x := fun j x hx ↦ hpos j t ht0 x hx
  have hvle : ∀ j, ∀ x ∈ closure Ω, v j x ≤ C := fun j x hx ↦ (hC j t ht0.le x hx).2
  have hvD : ∀ j, ∀ x ∈ Ω, HasFDerivAt (v j) (Du j (x, t)) x := fun j x hx ↦
    (hDu j).1 (x, t) ⟨hx, ht0⟩
  have hvd : ∀ j, ∀ x ∈ Ω, HasFDerivAt (v j) (fderiv ℝ (v j) x) x := fun j x hx ↦
    (hvD j x hx).fderiv.symm ▸ hvD j x hx
  have hDvc : ∀ j, ContinuousOn (fun x ↦ Du j (x, t)) (closure Ω) := fun j ↦
    (hDuc j).comp (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin n) ↦ (x, t)).continuousOn
      fun x hx ↦ ⟨hx, ht0⟩
  have bDv : ∀ j, BCOn Ω (fderiv ℝ (v j)) := fun j ↦
    ((BCOn.of_compact hcpt (hDvc j)).mono subset_closure).congr fun x hx ↦ (hvD j x hx).fderiv
  have hYi : IntegrableOn (dissipIntegrand d₀ d θ w f v) Ω :=
    integrableOn_dissipIntegrand hΩo hΩb d₀ d hθc hθpos hθd bDθ hvc hvpos hvd bDv hwc
      (fun j x _ ↦ weightW_pos _ _ _ _ _) hwd hDw hfc hfd hDf
  refine ⟨hYi, ?_⟩
  -- Corollary 4.6.2 for `S = ∑ uⱼ(t)`
  set S : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ ∑ k, v k y with hSdef
  have hSc : ContinuousOn S (closure Ω) := continuousOn_finsetSum _ fun k _ ↦ hvc k
  have hSpos : ∀ x ∈ closure Ω, 0 < S x := fun x hx ↦
    Finset.sum_pos (fun k _ ↦ hvpos k x hx) Finset.univ_nonempty
  have hSD : ∀ x ∈ Ω, HasFDerivAt S (∑ k, Du k (x, t)) x := fun x hx ↦
    HasFDerivAt.fun_sum fun k _ ↦ hvD k x hx
  have hS1 : ContDiffOn ℝ 1 S Ω := contDiffOn_one_of_hasFDerivAt_of_isOpen hΩo hSD
    ((continuousOn_finsetSum _ fun k _ ↦ hDvc k).mono subset_closure)
  have bDS : BCOn Ω (fderiv ℝ S) :=
    (BCOn.finset_sum Finset.univ fun k _ ↦ bDv k).congr fun x hx ↦
      (HasFDerivAt.fun_sum fun k _ ↦ hvd k x hx).fderiv
  obtain ⟨BS, -, hBS⟩ := bDS.exists_nonneg
  obtain ⟨hZi, hZ2, hZ⟩ := cor362_integrated_linf hG hΩo hΩb hd₀ hθ hθpos hMr hΘ
    (η := 0.282) (by norm_num) hMΘ hS1 hSc hSpos ⟨BS, hBS⟩
  -- drop the term `d θ |W|² ≥ 0`
  have hsqI : IntegrableOn (fun x ↦ (S x - θ x) ^ 2) Ω :=
    (((BCOn.of_compact hcpt hSc).mono subset_closure).sub
      ((BCOn.of_compact hcpt hθc).mono subset_closure)).pow 2 |>.integrableOn hΩo hΩb
  have hZ' : c₁ * ∫ x in Ω, (S x - θ x) ^ 2 ≤ ∫ x in Ω, ((S x - θ x) ^ 2 + d₀ * (0.282 * θ x *
      ‖(S x)⁻¹ • ∇ S x - (θ x)⁻¹ • ∇ θ x‖ ^ 2 -
      (S x - θ x) * ⟪(θ x)⁻¹ • ∇ θ x, (S x)⁻¹ • ∇ S x - (θ x)⁻¹ • ∇ θ x⟫)) := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hc₁.le) hZ
    refine setIntegral_mono_on hsqI hZ2 hms fun x hx ↦ ?_
    exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg hd₀.le
      (hθpos x (subset_closure hx)).le) (sq_nonneg _))
  -- the gradient terms
  set gP : Fin (M + 1) → EuclideanSpace ℝ (Fin n) → ℝ := fun i x ↦
    v i x * ‖fderiv ℝ θ x‖ ^ 2 with hgP
  have hgPi : ∀ i, IntegrableOn (gP i) Ω := fun i ↦
    (((BCOn.of_compact hcpt (hvc i)).mono subset_closure).mul (bDθ.norm.pow 2)).integrableOn
      hΩo hΩb
  -- the pointwise inequality
  have hpt : ∀ x ∈ Ω, ((S x - θ x) ^ 2 + d₀ * (0.282 * θ x *
        ‖(S x)⁻¹ • ∇ S x - (θ x)⁻¹ • ∇ θ x‖ ^ 2 -
        (S x - θ x) * ⟪(θ x)⁻¹ • ∇ θ x, (S x)⁻¹ • ∇ S x - (θ x)⁻¹ • ∇ θ x⟫)) +
        c₂ * ∑ i ∈ Finset.univ.erase i₀, gP i x ≤ dissipIntegrand d₀ d θ w f v x := by
    intro x hx
    have hxc : x ∈ closure Ω := subset_closure hx
    have hθx := hθpos x hxc
    have h1 := pointwise_dissipationp (by norm_num) h41 hd_pos hd_mono (hθd x hx) hθx (hω x hxc)
      (fun k ↦ hvd k x hx) (fun k ↦ hvpos k x hxc)
    refine le_trans ?_ h1
    gcongr ?_ + ?_
    · exact le_rfl
    -- `10⁻⁴ d P |h|² ≥ c₂ ∑_{i ≠ 1} uᵢ |Dθ|²`
    set P := meanTau (lamSeq d₀ d) (mmSeq w v x) M with hPdef
    have hU : cumMass (mmSeq w v x) M = ∑ k, w k x * v k x :=
      sum_range_eq_sum_fin (fun k ↦ w k x * v k x)
    have hUpos : 0 < ∑ k, w k x * v k x :=
      Finset.sum_pos (fun k _ ↦ mul_pos (weightW_pos _ _ _ _ _) (hvpos k x hxc))
        Finset.univ_nonempty
    have hUle : ∑ k, w k x * v k x ≤ Ub := by
      have : ∑ k, w k x * v k x ≤ ∑ _k : Fin (M + 1), Wb * C' :=
        Finset.sum_le_sum fun k _ ↦ mul_le_mul (hWb k x hxc)
          ((hvle k x hxc).trans (le_max_left _ _)) (hvpos k x hxc).le hWb0
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
      push_cast at this
      linarith
    have hnum : τ₁ * ∑ i ∈ Finset.univ.erase i₀, v i x ≤
        ∑ k ∈ Finset.range (M + 1), (1 - lamSeq d₀ d k) * mmSeq w v x k := by
      have e : ∑ k ∈ Finset.range (M + 1), (1 - lamSeq d₀ d k) * mmSeq w v x k =
          ∑ k, (1 - d₀ / d k) * (w k x * v k x) := by
        rw [← sum_range_eq_sum_fin (fun k ↦ (1 - d₀ / d k) * (w k x * v k x))]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk : k < M + 1 := Finset.mem_range.1 hk
        rw [lamSeq, mmSeq, extN_of_lt _ hk, extN_of_lt _ hk, extN_of_lt _ hk]
      rw [e, Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
      have h0 : 0 ≤ (1 - d₀ / d i₀) * (w i₀ x * v i₀ x) := by
        rw [hd₀def, div_self hd₀.ne', sub_self, zero_mul]
      refine le_add_of_nonneg_of_le h0 (Finset.sum_le_sum fun k hk ↦ ?_)
      have hk0 := (Finset.mem_erase.1 hk).1
      calc τ₁ * v k x ≤ (1 - d₀ / d k) * (1 * v k x) :=
            by rw [one_mul]; exact mul_le_mul_of_nonneg_right (hτ k hk0) (hvpos k x hxc).le
        _ ≤ (1 - d₀ / d k) * (w k x * v k x) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hw1' k x hxc)
              (hvpos k x hxc).le) (by linarith [hτ k hk0])
    have hP : τ₁ * (∑ i ∈ Finset.univ.erase i₀, v i x) / Ub ≤ P := by
      rw [hPdef, meanTau, hU]
      have hn0 : 0 ≤ τ₁ * ∑ i ∈ Finset.univ.erase i₀, v i x :=
        mul_nonneg hτ₁pos.le (Finset.sum_nonneg fun i _ ↦ (hvpos i x hxc).le)
      calc τ₁ * (∑ i ∈ Finset.univ.erase i₀, v i x) / Ub
          ≤ τ₁ * (∑ i ∈ Finset.univ.erase i₀, v i x) / ∑ k, w k x * v k x :=
            div_le_div_of_nonneg_left hn0 hUpos hUle
        _ ≤ _ := div_le_div_of_nonneg_right hnum hUpos.le
    have hh : ‖fderiv ℝ θ x‖ ^ 2 / θmax ^ 2 ≤ ‖(θ x)⁻¹ • ∇ θ x‖ ^ 2 := by
      have e : ‖(θ x)⁻¹ • ∇ θ x‖ ^ 2 = ‖fderiv ℝ θ x‖ ^ 2 / θ x ^ 2 := by
        rw [norm_smul, norm_inv, Real.norm_of_nonneg hθx.le, gradient,
          LinearIsometryEquiv.norm_map]
        field_simp
      rw [e]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
        (pow_le_pow_left₀ hθx.le (hnorm x hxc).2 2)
    have hsum : ∑ i ∈ Finset.univ.erase i₀, gP i x =
        (∑ i ∈ Finset.univ.erase i₀, v i x) * ‖fderiv ℝ θ x‖ ^ 2 := by
      rw [Finset.sum_mul]
    rw [hsum]
    have hP0 : 0 ≤ P := le_trans (div_nonneg (mul_nonneg hτ₁pos.le
      (Finset.sum_nonneg fun i _ ↦ (hvpos i x hxc).le)) hUb.le) hP
    calc c₂ * ((∑ i ∈ Finset.univ.erase i₀, v i x) * ‖fderiv ℝ θ x‖ ^ 2)
        = 1 / 10000 * d₀ * (τ₁ * (∑ i ∈ Finset.univ.erase i₀, v i x) / Ub) *
            (‖fderiv ℝ θ x‖ ^ 2 / θmax ^ 2) := by
          rw [hc₂]; field_simp
      _ ≤ 1 / 10000 * d₀ * P * ‖(θ x)⁻¹ • ∇ θ x‖ ^ 2 := by
          gcongr
  -- integrate
  have hsumi : IntegrableOn (fun x ↦ ∑ i ∈ Finset.univ.erase i₀, gP i x) Ω :=
    integrable_finsetSum _ fun i _ ↦ hgPi i
  have hlow := setIntegral_mono_on (hZi.add (hsumi.const_mul c₂)) hYi hms hpt
  simp only [Pi.add_apply] at hlow
  rw [integral_add hZi (hsumi.const_mul c₂), integral_const_mul,
    integral_finsetSum _ fun i _ ↦ hgPi i] at hlow
  have hS0 : 0 ≤ ∫ x in Ω, (∑ j, u j t x - θ x) ^ 2 :=
    setIntegral_nonneg hms fun x _ ↦ sq_nonneg _
  have hP0 : 0 ≤ ∑ i ∈ Finset.univ.erase i₀, ∫ x in Ω, u i t x * ‖fderiv ℝ θ x‖ ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ setIntegral_nonneg hms fun x hx ↦
      mul_nonneg (hvpos i x (subset_closure hx)).le (sq_nonneg _)
  have hm1 : min c₁ c₂ * ∫ x in Ω, (∑ j, u j t x - θ x) ^ 2 ≤
      c₁ * ∫ x in Ω, (∑ j, u j t x - θ x) ^ 2 :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) hS0
  have hm2 : min c₁ c₂ * ∑ i ∈ Finset.univ.erase i₀,
        ∫ x in Ω, u i t x * ‖fderiv ℝ θ x‖ ^ 2 ≤
      c₂ * ∑ i ∈ Finset.univ.erase i₀, ∫ x in Ω, u i t x * ‖fderiv ℝ θ x‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) hP0
  have hlow' : c₁ * (∫ x in Ω, (∑ j, u j t x - θ x) ^ 2) +
      c₂ * ∑ i ∈ Finset.univ.erase i₀, ∫ x in Ω, u i t x * ‖fderiv ℝ θ x‖ ^ 2 ≤
      ∫ x in Ω, dissipIntegrand d₀ d θ w f v x := (add_le_add_left hZ' _).trans hlow
  rw [mul_add]
  exact (add_le_add hm1 hm2).trans hlow'

end Key

end Dockery.Internal.Linf
