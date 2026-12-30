/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.Linf.ThmC.LaSalle

/-!
# The limit argument for strong solutions, with `uᵢ²`

A variant of `Dockery.Internal.Linf.exclusionLimit_of_dissipation_linf` (Theorem C) for the
proof of Theorem A(ii): the integrability in time of `∫_Ω uᵢ² |Dθ|²` (`i ≠ 1`) replaces that of
`∫_Ω uᵢ |Dθ|²`. This is the form given by the dissipation of the mixture functional, which
controls `M(0)² |∇θ|²` with `M(0) ≥ κ uᵢ/S`. The proof is the same: limits `w` of time
translates satisfy `∑ⱼ wⱼ = θ` and `wᵢ² |Dθ|² = 0` (`i ≠ 1`), and the Harnack inequality passed
to the limit gives `wᵢ = 0`.

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, revision of 29 December 2026 (bounded measurable `m`), Proposition 3.1.1, §5.7.
-/

public section

namespace Dockery.Internal.Linf

open Set Filter Topology MeasureTheory

/-- **The limit argument for strong solutions, squared form.** As
`exclusionLimit_of_dissipation_linf`, with `∫_Ω uᵢ² |Dθ|²` in place of `∫_Ω uᵢ |Dθ|²`
(`i ≠ 1`). Let `Ω` be open with compact closure, `u ≥ 0`
continuous and bounded on `[0, ∞) × Ω̄`, `θ` continuous on `Ω̄` with derivative extending
continuously to `Ω̄` and `Dθ(x₀) ≠ 0` at some `x₀ ∈ Ω`. Assume: every sequence of time translates
has a subsequence converging uniformly on every `[a, b] × Ω̄` to a continuous nonnegative limit;
an interior Harnack inequality `uᵢ(t, x) ≤ C uᵢ(t + 1, y)` (`t ≥ 1`, `x, y` in a compact
`K ⊆ Ω`, `C` depending on `K`); and
`t ↦ ∫_Ω (S − θ)²`, `t ↦ ∫_Ω uᵢ² |Dθ|²` (`i ≠ 1`) integrable on `(c, ∞)`. Then (S) holds. -/
theorem exclusionLimit_of_dissipation_sq_linf {n N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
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
      IntegrableOn (fun t ↦ ∫ x in Ω, u i t x ^ 2 * ‖fderiv ℝ θ x‖ ^ 2) (Ioi c)) :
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
  -- Step 2: `wᵢ² |Dθ|² = 0` on `ℝ × Ω` for `i ≠ 1`
  have hC0 : 0 ≤ C := le_max_right _ _
  have hwP : ∀ i, i ≠ i₀ → ∀ s, ∀ x ∈ Ω, w i s x ^ 2 * ‖fderiv ℝ θ x‖ ^ 2 = 0 := by
    intro i hi
    refine Dockery.Proof.eq_zero_of_integrable_of_translates hΩo
      (fun t ht x hx ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (fun t ht ↦ ?_) (hP i hi) ?_ htk' ?_
    · have h1 : IntegrableOn (fun x ↦ u i t x ^ 2 * ‖Dθ x‖ ^ 2) Ω :=
        (ContinuousOn.integrableOn_compact hcpt
          (((hu_t i t ht.le).pow 2).mul (hDθc.norm.pow 2))).mono_set subset_closure
      exact h1.congr_fun (fun x hx ↦ by simp only [hDθeq x hx]) hΩo.measurableSet
    · exact ((hw_cont i).pow 2).mul
        ((hfdθ_cont.norm.pow 2).comp continuousOn_snd fun q hq ↦ hq.2)
    · intro a b ε hε
      set A : ℝ := (2 * C + 1) * (G ^ 2 + 1) with hA
      have hApos : 0 < A := by positivity
      filter_upwards [hconv a b (min 1 (ε / A)) (lt_min one_pos (div_pos hε hApos)),
        htk'.eventually (eventually_ge_atTop (-a))] with k hk hka s hs x hx
      have ht0 : 0 ≤ tk (φ k) + s := by linarith [hs.1]
      set y := u i (tk (φ k) + s) x with hy
      have h1 := hk i s hs x (subset_closure hx)
      have hu0 : 0 ≤ y := hu_nonneg i _ ht0 x (subset_closure hx)
      have huC : y ≤ C := hu_le i _ ht0 x (subset_closure hx)
      have hd1 : |y - w i s x| < 1 := h1.trans_le (min_le_left _ _)
      have hdε : |y - w i s x| < ε / A := h1.trans_le (min_le_right _ _)
      have hsum : |y + w i s x| ≤ 2 * C + 1 := by
        have e : y + w i s x = 2 * y - (y - w i s x) := by ring
        rw [e]
        refine (abs_sub _ _).trans ?_
        rw [abs_of_nonneg (by linarith)]
        linarith
      have hG2 : ‖fderiv ℝ θ x‖ ^ 2 ≤ G ^ 2 + 1 := by
        have := pow_le_pow_left₀ (norm_nonneg _) (hDθ_le x hx) 2
        linarith
      rw [← sub_mul, abs_mul, abs_of_nonneg (sq_nonneg ‖fderiv ℝ θ x‖), sq_sub_sq, abs_mul]
      calc |y + w i s x| * |y - w i s x| * ‖fderiv ℝ θ x‖ ^ 2
          ≤ (2 * C + 1) * |y - w i s x| * (G ^ 2 + 1) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hsum (abs_nonneg _)) hG2 (sq_nonneg _)
              (by positivity)
        _ = A * |y - w i s x| := by rw [hA]; ring
        _ < A * (ε / A) := mul_lt_mul_of_pos_left hdε hApos
        _ = ε := mul_div_cancel₀ _ hApos.ne'
  -- Step 3: the Harnack inequality in the limit, `wᵢ = 0` on `ℝ × Ω` for `i ≠ 1`
  have hwi : ∀ i, i ≠ i₀ → ∀ s, ∀ x ∈ Ω, w i s x = 0 := by
    intro i hi s x hxΩ
    have hx : x ∈ closure Ω := subset_closure hxΩ
    obtain ⟨CH, hCH⟩ := hhar {x, x₀} (Set.toFinite _).isCompact
      (insert_subset_iff.2 ⟨hxΩ, singleton_subset_iff.2 hx₀⟩)
    have hz0 : w i (s + 1) x₀ = 0 := by
      have h := hwP i hi (s + 1) x₀ hx₀
      have hne : ‖fderiv ℝ θ x₀‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hDx₀)
      exact (pow_eq_zero_iff two_ne_zero).1 ((mul_eq_zero.1 h).resolve_right hne)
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
