/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.Linf.Facts.Positivity
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicStrongSubsolution
import ReactionDiffusionLib.LamLou.Internal.Ch02Evol.WMPSource

/-!
# Uniform upper bound for strong solutions

For a strong solution `u` of (1.1) with `|m| ≤ K` a.e. and `u₀ᵢ ≤ M₀`, each species satisfies
`uᵢ ≤ max(M₀, K)` on `Ω̄ × [0, ∞)`. Proof: `z = uᵢ − K₀`, `K₀ = max(M₀, K)`, is a strong
subsolution of `z_t − dᵢ Δz + uᵢ z ≤ 0`, because
`(m − S) uᵢ + uᵢ (uᵢ − K₀) = uᵢ (m − S + uᵢ − K₀) ≤ 0` (`uⱼ ≥ 0`, `m ≤ K₀`); the weak maximum
principle with a bounded source of ReactionDiffusionLib (`Ch02Evol.wmp_source`, Neumann condition)
gives `z ≤ 0`.

## Main declarations

* `le_of_isStrongSolution`: `uᵢ ≤ max(M₀, K)`.
* `exists_bound_of_isStrongSolution`: `0 ≤ uᵢ ≤ M` on `Ω̄ × [0, ∞)` for one `M`.

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, revision of 29 December 2026 (bounded measurable `m`), §2.1.
-/

public section

namespace Dockery.Internal.Linf

open Set Filter Topology MeasureTheory TauCeti.PDE ReactionDiffusionLib.LamLou
open ReactionDiffusionLib.LamLou.Internal

variable {n N : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)

variable {Ω : Set (EuclideanSpace ℝ (Fin n))} {m : EuclideanSpace ℝ (Fin n) → ℝ} {d : Fin N → ℝ}
  {u₀ : Fin N → EuclideanSpace ℝ (Fin n) → ℝ} {u : Fin N → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}

/-- A strong solution with zero right side, shifted by a constant, is a strong subsolution for a
new zero-order coefficient `c'` when `c u ≤ c' (u − K)` a.e. -/
theorem subsolution_sub_const {q : ℝ} {Q : Set (𝔼 × ℝ)} (hQ : IsOpen Q)
    (hQb : Bornology.IsBounded Q) {a : 𝔼 × ℝ → Matrix (Fin n) (Fin n) ℝ} {b : 𝔼 × ℝ → 𝔼}
    {c c' v : 𝔼 × ℝ → ℝ} (K : ℝ) (h : IsParabolicStrongSolution q Q a b c (fun _ ↦ 0) v)
    (hc : ∀ᵐ X ∂(volume.restrict Q), c X * v X ≤ c' X * (v X - K)) :
    IsParabolicStrongSubsolution q Q a b c' (fun _ ↦ 0) (fun X ↦ v X - K) := by
  obtain ⟨vt, vx, vxx, hW, heq⟩ := h
  have hW' := Ch01Huska.isW21pSobolev_add hW
    (Ch01KS.isW21pSobolev_const_mul (-1) (Ch02Evol.isW21pSobolev_time_affine (p := q) hQ hQb K 0 0))
  refine ⟨vt, vx, vxx, by
    simpa only [mul_zero, zero_mul, add_zero, neg_one_mul, ← sub_eq_add_neg] using hW', ?_⟩
  filter_upwards [heq, hc] with X h1 h2
  linarith

/-- **Fact 1(b): uniform upper bound.** If `|m| ≤ K` a.e. and `u₀ᵢ ≤ M₀` on `Ω̄` for every `i`, then
`uᵢ ≤ max(M₀, K)` on `Ω̄ × [0, ∞)`. -/
theorem le_of_isStrongSolution (hn : 0 < n) (hΩ : IsSmoothConnectedDomain Ω)
    (hm_meas : AEStronglyMeasurable m (volume.restrict Ω)) {K : ℝ}
    (hmK : ∀ᵐ x ∂(volume.restrict Ω), |m x| ≤ K) (hd : ∀ i, 0 < d i)
    (hu : Dockery.Linf.IsStrongSolution Ω m d u₀ u) (hu₀ : ∀ i, ∀ x ∈ closure Ω, 0 ≤ u₀ i x)
    {M₀ : ℝ} (hM₀ : ∀ i, ∀ x ∈ closure Ω, u₀ i x ≤ M₀) (i : Fin N) {t : ℝ} (ht : 0 ≤ t)
    {x : 𝔼} (hx : x ∈ closure Ω) : u i t x ≤ max M₀ K := by
  have hnn : ∀ j s, 0 ≤ s → ∀ y ∈ closure Ω, 0 ≤ u j s y := fun j s hs y hy ↦
    nonneg_of_isStrongSolution hΩ hm_meas ⟨K, hmK⟩ hd hu hu₀ j hs hy
  set K₀ := max M₀ K with hK₀
  have hΩb := hΩ.isSmoothBoundedDomain
  obtain ⟨-, hinit, ⟨q, hq, hwin⟩, hBsub, -⟩ := hu i
  rcases ht.eq_or_lt with rfl | htpos
  · rw [hinit x hx]
    exact (hM₀ i x hx).trans (le_max_left _ _)
  obtain ⟨-, Du, hDc, hDd, hBc⟩ := hBsub
  obtain ⟨Cu, hCu⟩ := (hΩb.isCompact_closure.prod isCompact_Icc).exists_bound_of_continuousOn
    (continuousOn_species hu i t)
  set Λ : ℝ := |d i| + |Cu| with hΛ
  have hco : Ch01Huska.CoeffBdOn (Ω ×ˢ Ioo 0 t) (d i) Λ
      (fun _ ↦ d i • (1 : Matrix (Fin n) (Fin n) ℝ)) (fun _ ↦ 0) (fun X ↦ -u i X.2 X.1) := by
    refine ⟨fun _ _ ξ ↦ (smul_one_quadratic (d i) ξ).ge, fun X hX ↦ ⟨fun k l ↦
      (abs_smul_one_apply_le _ k l).trans (by linarith [abs_nonneg Cu]), ?_, ?_⟩,
      fun _ _ ↦ aestronglyMeasurable_const, fun _ ↦ aestronglyMeasurable_const⟩
    · rw [norm_zero]
      positivity
    · have h1 := hCu X ⟨subset_closure hX.1, Ioo_subset_Icc_self hX.2⟩
      rw [Real.norm_eq_abs] at h1
      rw [abs_neg]
      linarith [le_abs_self Cu, abs_nonneg (d i)]
  have hck : ∀ X ∈ Ω ×ˢ Ioo 0 t, -u i X.2 X.1 ≤ 0 := fun X hX ↦
    neg_nonpos.2 (hnn i X.2 hX.2.1.le X.1 (subset_closure hX.1))
  have hsub : ∀ Q' : Set (𝔼 × ℝ), IsOpen Q' → IsCompact (closure Q') →
      closure Q' ⊆ Ω ×ˢ Ioo 0 t →
      IsParabolicStrongSubsolution ((n : ℝ) + 1) Q'
        (fun _ ↦ d i • (1 : Matrix (Fin n) (Fin n) ℝ)) (fun _ ↦ 0) (fun X ↦ -u i X.2 X.1)
        (fun _ ↦ 0) (fun X ↦ u i X.2 X.1 - K₀) := by
    intro Q' hQ' hQc hQs
    have hsol := strongSolution_of_windows (by linarith) hwin t Q' hQc hQs
    have hQsub : Q' ⊆ Ω ×ˢ Ioo 0 t := subset_closure.trans hQs
    refine subsolution_sub_const hQ' (hQc.isBounded.subset subset_closure) K₀ hsol ?_
    have hm' := ae_restrict_of_ae_restrict_of_subset hQsub (ae_restrict_prod_fst hmK (Ioo 0 t))
    filter_upwards [hm', ae_restrict_mem hQ'.measurableSet] with X hX hXQ
    have hX0 : 0 ≤ X.2 := (hQsub hXQ).2.1.le
    have hXc : X.1 ∈ closure Ω := subset_closure (hQsub hXQ).1
    have hv : 0 ≤ u i X.2 X.1 := hnn i X.2 hX0 X.1 hXc
    have hS : u i X.2 X.1 ≤ ∑ j, u j X.2 X.1 :=
      Finset.single_le_sum (fun j _ ↦ hnn j X.2 hX0 X.1 hXc) (Finset.mem_univ i)
    have hmX : m X.1 ≤ K₀ := ((le_abs_self _).trans hX).trans (le_max_right _ _)
    have h1 := mul_le_mul_of_nonneg_right
      (show m X.1 - ∑ j, u j X.2 X.1 ≤ K₀ - u i X.2 X.1 by linarith) hv
    nlinarith [h1]
  have hobl : ∀ X ∈ frontier Ω ×ˢ Ioc 0 t,
      0 < inner ℝ (-inwardUnitNormal Ω X.1) (-inwardUnitNormal Ω X.1) ∧ (0 : ℝ) ≤ 0 := by
    intro X hX
    rw [real_inner_self_eq_norm_sq, norm_neg,
      norm_inwardUnitNormal_of_isSmoothBoundedDomain hΩb hX.1]
    norm_num
  have hw := Ch02Evol.wmp_source hn hΩb (τ := 0) (T := t) (k := 0) (F := 0) (M := 0) (hd i)
    (p := fun X ↦ -inwardUnitNormal Ω X.1) (p0 := fun _ ↦ 0) (Du := Du) hco le_rfl hck
    ((continuousOn_species hu i t).sub continuousOn_const) hsub le_rfl
    (ae_of_all _ fun _ ↦ le_rfl) (hDc.mono (prod_mono (Subset.refl _) Ioc_subset_Ioi_self))
    (fun X hX ↦ (hDd X ⟨hX.1, hX.2.1⟩).sub_const K₀)
    (fun X hX ↦ by simpa using hBc X ⟨hX.1, hX.2.1⟩) hobl le_rfl
    (fun y hy ↦ by
      change u i 0 y - K₀ ≤ 0
      rw [hinit y hy, sub_nonpos]
      exact (hM₀ i y hy).trans (le_max_left _ _))
  have h2 := hw x hx t ⟨ht, le_rfl⟩
  simp only [Pi.sub_apply, zero_mul, Real.exp_zero, add_zero, mul_zero, sub_nonpos] at h2
  exact h2

/-- **Fact 1: nonnegativity and boundedness.** With continuous nonnegative initial data and
`|m| ≤ K` a.e., some `M` bounds every species: `0 ≤ uᵢ ≤ M` on `Ω̄ × [0, ∞)`. -/
theorem exists_bound_of_isStrongSolution (hn : 0 < n) (hΩ : IsSmoothConnectedDomain Ω)
    (hm_meas : AEStronglyMeasurable m (volume.restrict Ω))
    (hm_bdd : ∃ K : ℝ, ∀ᵐ x ∂(volume.restrict Ω), |m x| ≤ K) (hd : ∀ i, 0 < d i)
    (hu : Dockery.Linf.IsStrongSolution Ω m d u₀ u)
    (hu₀_cont : ∀ i, ContinuousOn (u₀ i) (closure Ω)) (hu₀ : ∀ i, ∀ x ∈ closure Ω, 0 ≤ u₀ i x) :
    ∃ M : ℝ, ∀ i, ∀ t, 0 ≤ t → ∀ x ∈ closure Ω, 0 ≤ u i t x ∧ u i t x ≤ M := by
  obtain ⟨K, hK⟩ := hm_bdd
  choose C hC using fun i ↦
    hΩ.isSmoothBoundedDomain.isCompact_closure.exists_bound_of_continuousOn (hu₀_cont i)
  refine ⟨max (∑ j, |C j|) K, fun i t ht x hx ↦
    ⟨nonneg_of_isStrongSolution hΩ hm_meas ⟨K, hK⟩ hd hu hu₀ i ht hx,
      le_of_isStrongSolution hn hΩ hm_meas hK hd hu hu₀ (fun j y hy ↦ ?_) i ht hx⟩⟩
  calc u₀ j y ≤ ‖u₀ j y‖ := Real.le_norm_self _
    _ ≤ C j := hC j y hy
    _ ≤ |C j| := le_abs_self _
    _ ≤ ∑ j, |C j| := Finset.single_le_sum (fun k _ ↦ abs_nonneg (C k)) (Finset.mem_univ j)

end Dockery.Internal.Linf
