/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.Frozen.Defs.ExclusionLimit
public import Dockery.Convergence.LaSalleBasics
public import Dockery.Convergence.LaSalleLimit
public import Dockery.Convergence.LaSalleAssembly

/-!
# The limit argument for strong solutions

Two steps of the proof of Proposition 3.4.1 of the joint paper, in the form needed when the
solution is only a strong solution.

* `integrableOn_Ioi_of_primitive_le`: an entropy `ℰ`, bounded below, that is on each window
  `[c, T]` the primitive of some `ℰ'_T` with `κ g ≤ −ℰ'_T` a.e. makes `g ≥ 0` integrable on
  `(c, ∞)` (compare (3.4.2); the classical `Dockery.Proof.integrableOn_Ioi_of_hasDerivAt_le`
  uses a pointwise derivative).
* `exclusionLimit_of_dissipation_linf`: from `∫_c^∞ ∫_Ω (S − θ)² < ∞` and
  `∫_c^∞ ∫_Ω uᵢ |Dθ|² < ∞` (`i ≠ 1`), the precompactness of time translates (continuous
  limits) and an interior Harnack inequality uniform in time, the convergence (S) holds. As in
  `Dockery.Proof.exclusionLimit_of_dissipation`, limits `w` of time translates satisfy
  `∑ⱼ wⱼ = θ` and `wᵢ |Dθ|² = 0` (`i ≠ 1`); the Harnack inequality, passed to the limit, gives
  `wᵢ(s, x) ≤ C wᵢ(s + 1, x₀) = 0` at a point `x₀` with `Dθ(x₀) ≠ 0`, in place of the strong
  maximum principle for an entire classical limit solution.

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, revision of 29 December 2026 (bounded measurable `m`), Proposition 3.4.1, (3.4.2).
-/

public section

namespace Dockery.Internal.Linf

open Set Filter Topology MeasureTheory

/-- **Integrability in time from an integrated dissipation inequality on windows.** If, for
every `T > c`, `ℰ` is on `[c, T]` the primitive of an integrable `ℰ'_T` with `κ g ≤ −ℰ'_T` a.e.
on `(c, T)` (`κ > 0`), `ℰ` is bounded below on `[c, ∞)`, and `g` is continuous and nonnegative
on `[c, ∞)`, then `g` is integrable on `(c, ∞)`. -/
theorem integrableOn_Ioi_of_primitive_le {ℰ g : ℝ → ℝ} {c B κ : ℝ} (hκ : 0 < κ)
    (hprim : ∀ T, c < T → ∃ ℰ' : ℝ → ℝ, IntervalIntegrable ℰ' volume c T ∧
      ℰ T = ℰ c + (∫ t in c..T, ℰ' t) ∧ ∀ᵐ t ∂(volume.restrict (Ioo c T)), κ * g t ≤ -ℰ' t)
    (hlow : ∀ t ∈ Ici c, B ≤ ℰ t) (hg_cont : ContinuousOn g (Ici c))
    (hg_nonneg : ∀ t ∈ Ici c, 0 ≤ g t) : IntegrableOn g (Ioi c) := by
  have hgi : ∀ T, IntegrableOn g (Ioc c T) := fun T ↦
    ((hg_cont.mono Icc_subset_Ici_self).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hbound : ∀ T, c ≤ T → ∫ s in c..T, g s ≤ (ℰ c - B) / κ := by
    intro T hcT
    rcases hcT.eq_or_lt with h | hcT'
    · rw [← h, intervalIntegral.integral_same]
      exact div_nonneg (by linarith [hlow c (mem_Ici.2 le_rfl)]) hκ.le
    obtain ⟨ℰ', hi, he, hle⟩ := hprim T hcT'
    have hle' : ∀ᵐ t ∂(volume.restrict (Ioc c T)), κ * g t ≤ -ℰ' t := by
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      exact hle
    have h1 : ∫ s in c..T, κ * g s ≤ ∫ s in c..T, -ℰ' s := by
      rw [intervalIntegral.integral_of_le hcT, intervalIntegral.integral_of_le hcT]
      exact setIntegral_mono_ae_restrict ((hgi T).const_mul κ) hi.1.neg hle'
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_neg] at h1
    rw [le_div_iff₀ hκ, mul_comm]
    linarith [hlow T (mem_Ici.2 hcT)]
  refine integrableOn_Ioi_of_intervalIntegral_norm_bounded ((ℰ c - B) / κ) c (b := id)
    (fun T ↦ hgi T) tendsto_id ?_
  filter_upwards [eventually_ge_atTop c] with T hcT
  dsimp only [id]
  refine le_trans (le_of_eq ?_) (hbound T hcT)
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le hcT] at hs
  exact Real.norm_of_nonneg (hg_nonneg s hs.1)

/-- Uniform convergence on `{s} × Ω̄` gives pointwise convergence. -/
theorem tendsto_of_translates {n N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u w : Fin N → ℝ → EuclideanSpace ℝ (Fin n) → ℝ} {tk : ℕ → ℝ}
    (hconv : ∀ a b : ℝ, ∀ ε > (0 : ℝ), ∀ᶠ k in atTop, ∀ i, ∀ s ∈ Icc a b, ∀ x ∈ closure Ω,
      |u i (tk k + s) x - w i s x| < ε) (i : Fin N) (s : ℝ) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ closure Ω) : Tendsto (fun k ↦ u i (tk k + s) x) atTop (𝓝 (w i s x)) := by
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  filter_upwards [hconv s s ε hε] with k hk
  rw [Real.dist_eq]
  exact hk i s ⟨le_rfl, le_rfl⟩ x hx

/-- **The limit argument for strong solutions.** Let `Ω` be open with compact closure, `u ≥ 0`
continuous and bounded on `[0, ∞) × Ω̄`, `θ` continuous on `Ω̄` with derivative extending
continuously to `Ω̄` and `Dθ(x₀) ≠ 0` at some `x₀ ∈ Ω`. Assume: every sequence of time translates
has a subsequence converging uniformly on every `[a, b] × Ω̄` to a continuous nonnegative limit;
an interior Harnack inequality `uᵢ(t, x) ≤ C uᵢ(t + 1, y)` (`t ≥ 1`, `x, y` in a compact
`K ⊆ Ω`, `C` depending on `K`); and
`t ↦ ∫_Ω (S − θ)²`, `t ↦ ∫_Ω uᵢ |Dθ|²` (`i ≠ 1`) integrable on `(c, ∞)`. Then (S) holds. -/
theorem exclusionLimit_of_dissipation_linf {n N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩo : IsOpen Ω) (hcpt : IsCompact (closure Ω)) (hN : 2 ≤ N)
    {u : Fin N → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hucont : ∀ i, ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ u i q.1 q.2)
      (Ici 0 ×ˢ closure Ω))
    (hu_nonneg : ∀ i, ∀ t ≥ (0 : ℝ), ∀ x ∈ closure Ω, 0 ≤ u i t x)
    (hu_bdd : ∃ C : ℝ, ∀ i, ∀ t ≥ (0 : ℝ), ∀ x ∈ closure Ω, u i t x ≤ C)
    {θ : EuclideanSpace ℝ (Fin n) → ℝ} (hθcont : ContinuousOn θ (closure Ω))
    {Dθ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    (hDθc : ContinuousOn Dθ (closure Ω)) (hDθeq : ∀ x ∈ Ω, fderiv ℝ θ x = Dθ x)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ Ω) (hDx₀ : fderiv ℝ θ x₀ ≠ 0)
    (hcomp : ∀ tk : ℕ → ℝ, Tendsto tk atTop atTop →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ w : Fin N → ℝ → EuclideanSpace ℝ (Fin n) → ℝ,
        (∀ i, ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ w i q.1 q.2)
          (univ ×ˢ closure Ω)) ∧
        (∀ i, ∀ s, ∀ x ∈ closure Ω, 0 ≤ w i s x) ∧
        ∀ a b : ℝ, ∀ ε > (0 : ℝ), ∀ᶠ k in atTop, ∀ i, ∀ s ∈ Icc a b, ∀ x ∈ closure Ω,
          |u i (tk (φ k) + s) x - w i s x| < ε)
    (hhar : ∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K → K ⊆ Ω →
      ∃ C : ℝ, ∀ i, ∀ t : ℝ, 1 ≤ t → ∀ x ∈ K, ∀ y ∈ K, u i t x ≤ C * u i (t + 1) y)
    {c : ℝ} (hS : IntegrableOn (fun t ↦ ∫ x in Ω, (∑ j, u j t x - θ x) ^ 2) (Ioi c))
    (hP : ∀ i : Fin N, i ≠ ⟨0, by omega⟩ →
      IntegrableOn (fun t ↦ ∫ x in Ω, u i t x * ‖fderiv ℝ θ x‖ ^ 2) (Ioi c)) :
    Dockery.ExclusionLimit Ω ⟨0, by omega⟩ u θ := by
  set i₀ : Fin N := ⟨0, by omega⟩ with hi₀
  obtain ⟨C₀, hC₀⟩ := hu_bdd
  set C : ℝ := max C₀ 0 with hC
  have hu_le : ∀ i, ∀ t ≥ (0 : ℝ), ∀ x ∈ closure Ω, u i t x ≤ C :=
    fun i t ht x hx ↦ (hC₀ i t ht x hx).trans (le_max_left _ _)
  obtain ⟨Θ₀, hΘ₀⟩ := hcpt.exists_bound_of_continuousOn hθcont
  set Θ : ℝ := max Θ₀ 0 with hΘ
  have hθ_le : ∀ x ∈ closure Ω, |θ x| ≤ Θ := fun x hx ↦ by
    have := hΘ₀ x hx; rw [Real.norm_eq_abs] at this; exact this.trans (le_max_left _ _)
  obtain ⟨G₀, hG₀⟩ := hcpt.exists_bound_of_continuousOn hDθc
  set G : ℝ := max G₀ 0 with hG
  have hDθ_le : ∀ x ∈ Ω, ‖fderiv ℝ θ x‖ ≤ G := fun x hx ↦ by
    rw [hDθeq x hx]; exact (hG₀ x (subset_closure hx)).trans (le_max_left _ _)
  have hfdθ_cont : ContinuousOn (fderiv ℝ θ) Ω :=
    (hDθc.mono subset_closure).congr fun x hx ↦ hDθeq x hx
  have hu_t : ∀ j, ∀ t ≥ (0 : ℝ), ContinuousOn (u j t) (closure Ω) := fun j t ht ↦
    (hucont j).comp (f := fun x ↦ (t, x)) (Continuous.continuousOn (by fun_prop))
      fun x hx ↦ ⟨mem_Ici.2 ht, hx⟩
  refine Dockery.Proof.exclusionLimit_of_subseq fun tk htk ↦ ?_
  obtain ⟨φ, hφ, w, hw, hw_nonneg, hconv⟩ := hcomp tk htk
  have htk' : Tendsto (fun k ↦ tk (φ k)) atTop atTop := htk.comp hφ.tendsto_atTop
  have hw_cont : ∀ j, ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ w j q.1 q.2)
      (univ ×ˢ Ω) := fun j ↦ (hw j).mono (prod_mono subset_rfl subset_closure)
  have hw_t : ∀ j s, ContinuousOn (w j s) (closure Ω) := fun j s ↦
    (hw j).comp (f := fun x ↦ (s, x)) (Continuous.continuousOn (by fun_prop))
      fun x hx ↦ ⟨mem_univ _, hx⟩
  -- Step 1: `S_w = θ` on `ℝ × Ω`
  have hθcontΩ : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ θ q.2) (univ ×ˢ Ω) :=
    (hθcont.mono subset_closure).comp continuousOn_snd fun q hq ↦ hq.2
  set K : ℝ := N * C + Θ with hK
  have hKnn : 0 ≤ K := by positivity
  have hSw : ∀ s, ∀ x ∈ Ω, (∑ j, w j s x - θ x) ^ 2 = 0 := by
    refine Dockery.Proof.eq_zero_of_integrable_of_translates hΩo (fun t _ x _ ↦ sq_nonneg _)
      (fun t ht ↦ ?_) hS ?_ htk' ?_
    · refine (ContinuousOn.integrableOn_compact hcpt ?_).mono_set subset_closure
      exact ((continuousOn_finsetSum _ fun j _ ↦ hu_t j t ht.le).sub hθcont).pow 2
    · exact ((continuousOn_finsetSum _ fun j _ ↦ hw_cont j).sub hθcontΩ).pow 2
    · intro a b ε hε
      set e : ℝ := min 1 (ε / (1 + 2 * K)) with he
      have hepos : 0 < e := lt_min one_pos (by positivity)
      filter_upwards [hconv a b (e / (N + 1)) (by positivity),
        htk'.eventually (eventually_ge_atTop (-a))] with k hk hka s hs x hx
      have ht0 : 0 ≤ tk (φ k) + s := by linarith [hs.1]
      have hBA : |(∑ j, u j (tk (φ k) + s) x - θ x) - (∑ j, w j s x - θ x)| < e := by
        rw [sub_sub_sub_cancel_right, ← Finset.sum_sub_distrib]
        refine (Finset.abs_sum_le_sum_abs _ _).trans_lt ?_
        calc ∑ j, |u j (tk (φ k) + s) x - w j s x| ≤ ∑ _j : Fin N, e / (N + 1) :=
              Finset.sum_le_sum fun j _ ↦ (hk j s hs x (subset_closure hx)).le
          _ = N * (e / (N + 1)) := by simp
          _ < e := by
              rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
              nlinarith
      have hB : |∑ j, u j (tk (φ k) + s) x - θ x| ≤ K := by
        refine (abs_sub _ _).trans (add_le_add ?_ (hθ_le x (subset_closure hx)))
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ j, |u j (tk (φ k) + s) x| ≤ ∑ _j : Fin N, C := Finset.sum_le_sum fun j _ ↦ by
              rw [abs_of_nonneg (hu_nonneg j _ ht0 x (subset_closure hx))]
              exact hu_le j _ ht0 x (subset_closure hx)
          _ = N * C := by simp
      exact Dockery.Proof.abs_sq_sub_sq_lt hKnn hB hBA
  have hSw' : ∀ s, ∀ x ∈ Ω, ∑ j, w j s x = θ x := fun s x hx ↦ by
    have := hSw s x hx
    rw [sq_eq_zero_iff, sub_eq_zero] at this
    exact this
  -- Step 2: `wᵢ |Dθ|² = 0` on `ℝ × Ω` for `i ≠ 1`
  have hwP : ∀ i, i ≠ i₀ → ∀ s, ∀ x ∈ Ω, w i s x * ‖fderiv ℝ θ x‖ ^ 2 = 0 := by
    intro i hi
    refine Dockery.Proof.eq_zero_of_integrable_of_translates hΩo
      (fun t ht x hx ↦ mul_nonneg (hu_nonneg i t ht.le x (subset_closure hx)) (sq_nonneg _))
      (fun t ht ↦ ?_) (hP i hi) ?_ htk' ?_
    · have h1 : IntegrableOn (fun x ↦ u i t x * ‖Dθ x‖ ^ 2) Ω :=
        (ContinuousOn.integrableOn_compact hcpt
          ((hu_t i t ht.le).mul (hDθc.norm.pow 2))).mono_set subset_closure
      exact h1.congr_fun (fun x hx ↦ by simp only [hDθeq x hx]) hΩo.measurableSet
    · exact (hw_cont i).mul ((hfdθ_cont.norm.pow 2).comp continuousOn_snd fun q hq ↦ hq.2)
    · intro a b ε hε
      filter_upwards [hconv a b (ε / (G ^ 2 + 1)) (by positivity)] with k hk s hs x hx
      have h1 := hk i s hs x (subset_closure hx)
      rw [← sub_mul, abs_mul, abs_of_nonneg (sq_nonneg ‖fderiv ℝ θ x‖)]
      have hG2 : ‖fderiv ℝ θ x‖ ^ 2 ≤ G ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hDθ_le x hx) 2
      have hpos : 0 < G ^ 2 + 1 := by positivity
      calc |u i (tk (φ k) + s) x - w i s x| * ‖fderiv ℝ θ x‖ ^ 2
          ≤ |u i (tk (φ k) + s) x - w i s x| * (G ^ 2 + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
        _ < ε / (G ^ 2 + 1) * (G ^ 2 + 1) := mul_lt_mul_of_pos_right h1 hpos
        _ = ε := div_mul_cancel₀ _ hpos.ne'
  -- Step 3: the Harnack inequality in the limit, `wᵢ = 0` on `ℝ × Ω` for `i ≠ 1`
  have hwi : ∀ i, i ≠ i₀ → ∀ s, ∀ x ∈ Ω, w i s x = 0 := by
    intro i hi s x hxΩ
    have hx : x ∈ closure Ω := subset_closure hxΩ
    obtain ⟨CH, hCH⟩ := hhar {x, x₀} (Set.toFinite _).isCompact
      (insert_subset_iff.2 ⟨hxΩ, singleton_subset_iff.2 hx₀⟩)
    have hz0 : w i (s + 1) x₀ = 0 := by
      have h := hwP i hi (s + 1) x₀ hx₀
      have hne : ‖fderiv ℝ θ x₀‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hDx₀)
      exact (mul_eq_zero.1 h).resolve_right hne
    have hx₀c : x₀ ∈ closure Ω := subset_closure hx₀
    have h1 := tendsto_of_translates hconv i s hx
    have h2 := (tendsto_of_translates hconv i (s + 1) hx₀c).const_mul CH
    have hle : w i s x ≤ CH * w i (s + 1) x₀ := by
      refine le_of_tendsto_of_tendsto h1 h2 ?_
      filter_upwards [htk'.eventually (eventually_ge_atTop (1 - s))] with k hk
      have := hCH i (tk (φ k) + s) (by linarith) x (mem_insert _ _) x₀
        (mem_insert_of_mem _ rfl)
      rwa [add_assoc] at this
    rw [hz0, mul_zero] at hle
    exact le_antisymm hle (hw_nonneg i s x hx)
  -- Step 4: identification of `w(0)` on `Ω̄`
  have hid : ∀ i, ∀ x ∈ closure Ω, w i 0 x = if i = i₀ then θ x else 0 := by
    intro i
    by_cases hi : i = i₀
    · subst hi
      simp only [ite_true]
      have hEq : EqOn (w i₀ 0) θ Ω := fun x hx ↦ by
        have h := hSw' 0 x hx
        rwa [Finset.sum_eq_single i₀ (fun j _ hj ↦ hwi j hj 0 x hx)
          (fun h ↦ (h (Finset.mem_univ _)).elim)] at h
      exact fun x hx ↦ hEq.of_subset_closure (hw_t i₀ 0) hθcont subset_closure subset_rfl hx
    · simp only [hi, ite_false]
      have hEq : EqOn (w i 0) 0 Ω := fun x hx ↦ hwi i hi 0 x hx
      exact fun x hx ↦ hEq.of_subset_closure (hw_t i 0) continuousOn_const subset_closure
        subset_rfl hx
  refine ⟨φ, hφ, fun ε hε ↦ ?_⟩
  filter_upwards [hconv 0 0 ε hε] with k hk i x hx
  rw [← hid i x hx]
  simpa using hk i 0 ⟨le_rfl, le_rfl⟩ x hx

end Dockery.Internal.Linf
