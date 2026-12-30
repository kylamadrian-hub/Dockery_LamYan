/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.Linf.Facts.Basic
import ReactionDiffusionLib.LamLou.Huska06.Huska_L3_2_nonneg
import ReactionDiffusionLib.LamLou.Huska06.Huska_L3_2_pos

/-!
# Nonnegativity and strict positivity of strong solutions

For a strong solution `u` of (1.1) (`Dockery.Linf.IsStrongSolution`) with bounded measurable `m`
and nonnegative initial data, each species `uᵢ` solves the linear equation
`∂ₜuᵢ = dᵢ Δuᵢ + c uᵢ`, `c = m − S`, with the Neumann condition. The coefficient `c` is bounded on
`Ω × (0, T)` (after changing `m` on a null set), and a.e. strongly measurable, so the Lam–Lou
statements modelled on Húska's Lemma 3.2 apply directly:

* `nonneg_of_isStrongSolution`: `uᵢ ≥ 0` on `Ω̄ × [0, ∞)`;
* `pos_of_isStrongSolution`: if `uᵢ(·, 0) ≢ 0` then `uᵢ > 0` on `Ω̄ × (0, ∞)` (positivity up to
  the boundary).

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, revision of 29 December 2026 (bounded measurable `m`), §3.1.
* J. Húska, *Harnack inequality and exponential separation for oblique derivative problems on
  Lipschitz domains*, J. Differential Equations 226 (2006), Lemma 3.2, p. 548.
-/

public section

namespace Dockery.Internal.Linf

open Set Filter Topology MeasureTheory TauCeti.PDE ReactionDiffusionLib.LamLou

variable {n N : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)

variable {Ω : Set (EuclideanSpace ℝ (Fin n))} {m : EuclideanSpace ℝ (Fin n) → ℝ} {d : Fin N → ℝ}
  {u₀ : Fin N → EuclideanSpace ℝ (Fin n) → ℝ} {u : Fin N → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}

/-- Each species is continuous on `Ω̄ × [0, T]`, as a function of `(x, t)`. -/
theorem continuousOn_species (hu : Dockery.Linf.IsStrongSolution Ω m d u₀ u) (i : Fin N)
    (T : ℝ) : ContinuousOn (fun X : 𝔼 × ℝ ↦ u i X.2 X.1) (closure Ω ×ˢ Icc 0 T) :=
  (hu i).1.comp continuous_swap.continuousOn
    fun (X : 𝔼 × ℝ) (hX : X ∈ closure Ω ×ˢ Icc 0 T) ↦
    show X.2 ∈ Ici 0 ∧ X.1 ∈ closure Ω from ⟨hX.2.1, hX.1⟩

/-- **Húska's Lemma 3.2 for one species.** On `Ω̄ × [0, T]`: `uᵢ ≥ 0`, and `uᵢ > 0` for `t > 0`
when `uᵢ(x, 0) ≠ 0` at some `x ∈ Ω`. -/
theorem huska_species (hΩ : IsSmoothConnectedDomain Ω)
    (hm_meas : AEStronglyMeasurable m (volume.restrict Ω)) {K : ℝ}
    (hmK : ∀ᵐ x ∂(volume.restrict Ω), |m x| ≤ K) (hd : ∀ i, 0 < d i)
    (hu : Dockery.Linf.IsStrongSolution Ω m d u₀ u) (hu₀ : ∀ i, ∀ x ∈ closure Ω, 0 ≤ u₀ i x)
    (i : Fin N) (T : ℝ) :
    (∀ x ∈ closure Ω, ∀ t ∈ Icc 0 T, 0 ≤ u i t x) ∧
      ((∃ x ∈ Ω, u i 0 x ≠ 0) → ∀ x ∈ closure Ω, ∀ t ∈ Ioc 0 T, 0 < u i t x) := by
  have hΩb := hΩ.isSmoothBoundedDomain
  obtain ⟨-, hinit, ⟨q, hq, hwin⟩, hBsub, hBsup⟩ := hu i
  set S : 𝔼 × ℝ → ℝ := fun X ↦ ∑ j, u j X.2 X.1 with hS
  have hSc : ContinuousOn S (closure Ω ×ˢ Icc 0 T) :=
    continuousOn_finsetSum _ fun j _ ↦ continuousOn_species hu j T
  obtain ⟨Cs, hCs⟩ := (hΩb.isCompact_closure.prod isCompact_Icc).exists_bound_of_continuousOn hSc
  set c : 𝔼 × ℝ → ℝ := fun X ↦ truncate K m X.1 - S X with hc
  set Λ : ℝ := |d i| + |K| + |Cs| with hΛ
  have hΛ0 : 0 ≤ Λ := by positivity
  obtain ⟨ω, hω, hmod⟩ := exists_normal_modulus hΩb T
  have hcm : AEStronglyMeasurable c (volume.restrict (Ω ×ˢ Ioo 0 T)) :=
    (aestronglyMeasurable_comp_fst (aestronglyMeasurable_truncate hm_meas) _).sub
      ((hSc.mono (prod_mono subset_closure Ioo_subset_Icc_self)).aestronglyMeasurable
        (hΩb.isOpen.measurableSet.prod measurableSet_Ioo))
  have hbd : ∀ X ∈ Ω ×ˢ Ioo 0 T, (∀ k l, |(d i • (1 : Matrix (Fin n) (Fin n) ℝ)) k l| ≤ Λ) ∧
      ‖(0 : 𝔼)‖ ≤ Λ ∧ |c X| ≤ Λ := by
    intro X hX
    have hdΛ : |d i| ≤ Λ := by linarith [abs_nonneg K, abs_nonneg Cs]
    refine ⟨fun k l ↦ (abs_smul_one_apply_le _ k l).trans hdΛ, by rw [norm_zero]; exact hΛ0, ?_⟩
    have h1 := hCs X ⟨subset_closure hX.1, Ioo_subset_Icc_self hX.2⟩
    rw [Real.norm_eq_abs] at h1
    have h2 := abs_truncate_le K m X.1
    calc |c X| ≤ |truncate K m X.1| + |S X| := abs_sub _ _
      _ ≤ Λ := by linarith [le_abs_self Cs, abs_nonneg (d i)]
  have hobl : ∀ X ∈ frontier Ω ×ˢ Ioc 0 T,
      1 * ‖-inwardUnitNormal Ω X.1‖ ≤
          inner ℝ (-inwardUnitNormal Ω X.1) (-inwardUnitNormal Ω X.1) ∧
        1 ≤ ‖-inwardUnitNormal Ω X.1‖ ∧ (0 : ℝ) ≤ 0 ∧
        (0 : ℝ) ≤ Λ * inner ℝ (-inwardUnitNormal Ω X.1) (-inwardUnitNormal Ω X.1) := by
    intro X hX
    have h1 : ‖-inwardUnitNormal Ω X.1‖ = 1 := by
      rw [norm_neg, norm_inwardUnitNormal_of_isSmoothBoundedDomain hΩb hX.1]
    rw [real_inner_self_eq_norm_sq, h1]
    norm_num
    exact hΛ0
  have hwin' : ∀ τ T', 0 < τ → τ < T' → IsParabolicStrongSolution q (Ω ×ˢ Ioo τ T')
      (fun _ ↦ d i • (1 : Matrix (Fin n) (Fin n) ℝ)) (fun _ ↦ 0) c (fun _ ↦ 0)
      (fun X ↦ u i X.2 X.1) := fun τ T' hτ hτT ↦
    IsParabolicStrongSolution.congr_ae_c (hwin τ T' hτ hτT) <|
      (ae_restrict_prod_fst (hmK.mono fun x hx ↦ truncate_eq hx) _).mono fun X hX ↦ by
        simp only [hc, hS, hX]
  have hsol : ∀ Q' : Set (𝔼 × ℝ), IsOpen Q' → IsCompact (closure Q') →
      closure Q' ⊆ Ω ×ˢ Ioo 0 T →
      IsParabolicStrongSolution ((n : ℝ) + 1) Q' (fun _ ↦ d i • (1 : Matrix (Fin n) (Fin n) ℝ))
        (fun _ ↦ 0) c (fun _ ↦ 0) (fun X ↦ u i X.2 X.1) := fun Q' _ hQc hQs ↦
    strongSolution_of_windows (by linarith) hwin' T Q' hQc hQs
  have hBsub' := IsParabolicClassicalBoundarySubsolution.mono hBsub
    (Ioc_subset_Ioi_self : Ioc (0 : ℝ) T ⊆ Ioi 0)
    (Ioc_subset_Ioi_self : Ioc (0 : ℝ) T ⊆ Ioi 0)
  have hBsup' := IsParabolicClassicalBoundarySupersolution.mono hBsup
    (Ioc_subset_Ioi_self : Ioc (0 : ℝ) T ⊆ Ioi 0)
    (Ioc_subset_Ioi_self : Ioc (0 : ℝ) T ⊆ Ioi 0)
  have h0 : ∀ x ∈ Ω, 0 ≤ u i 0 x := fun x hx ↦
    (hinit x (subset_closure hx)) ▸ hu₀ i x (subset_closure hx)
  have hell : ∀ X ∈ Ω ×ˢ Ioo 0 T, ∀ ξ : 𝔼,
      d i * ‖ξ‖ ^ 2 ≤ ∑ k, ∑ l, (d i • (1 : Matrix (Fin n) (Fin n) ℝ)) k l * ξ k * ξ l :=
    fun _ _ ξ ↦ (smul_one_quadratic (d i) ξ).ge
  have hcont := continuousOn_species hu i T
  refine ⟨huska_lem_3_2_nonneg hΩ T (d i) Λ 1 (hd i) one_pos ω hω
    (fun _ ↦ d i • (1 : Matrix (Fin n) (Fin n) ℝ)) (fun _ ↦ 0)
    (fun X ↦ -inwardUnitNormal Ω X.1) c (fun _ ↦ 0) hell hbd
    (fun _ _ ↦ aestronglyMeasurable_const) (fun _ ↦ aestronglyMeasurable_const) hcm hobl hmod
    (fun X ↦ u i X.2 X.1) hcont hsol hBsub' hBsup' h0, fun hne ↦ ?_⟩
  exact huska_lem_3_2_pos hΩ T (d i) Λ 1 (hd i) one_pos ω hω
    (fun _ ↦ d i • (1 : Matrix (Fin n) (Fin n) ℝ)) (fun _ ↦ 0)
    (fun X ↦ -inwardUnitNormal Ω X.1) c (fun _ ↦ 0) hell hbd
    (fun _ _ ↦ aestronglyMeasurable_const) (fun _ ↦ aestronglyMeasurable_const) hcm hobl hmod
    (fun X ↦ u i X.2 X.1) hcont hsol hBsub' hBsup' h0 hne

/-- **Fact 1(a): nonnegativity.** A strong solution of (1.1) with bounded measurable `m` and
nonnegative initial data stays nonnegative on `Ω̄ × [0, ∞)`. -/
theorem nonneg_of_isStrongSolution (hΩ : IsSmoothConnectedDomain Ω)
    (hm_meas : AEStronglyMeasurable m (volume.restrict Ω))
    (hm_bdd : ∃ K : ℝ, ∀ᵐ x ∂(volume.restrict Ω), |m x| ≤ K) (hd : ∀ i, 0 < d i)
    (hu : Dockery.Linf.IsStrongSolution Ω m d u₀ u) (hu₀ : ∀ i, ∀ x ∈ closure Ω, 0 ≤ u₀ i x)
    (i : Fin N) {t : ℝ} (ht : 0 ≤ t) {x : 𝔼} (hx : x ∈ closure Ω) : 0 ≤ u i t x := by
  obtain ⟨K, hK⟩ := hm_bdd
  exact (huska_species hΩ hm_meas hK hd hu hu₀ i t).1 x hx t ⟨ht, le_rfl⟩

/-- **Fact 2: strict positivity up to the boundary.** If moreover `u₀ᵢ ≢ 0` on `Ω̄`, then
`uᵢ > 0` on `Ω̄ × (0, ∞)`. -/
theorem pos_of_isStrongSolution (hΩ : IsSmoothConnectedDomain Ω)
    (hm_meas : AEStronglyMeasurable m (volume.restrict Ω))
    (hm_bdd : ∃ K : ℝ, ∀ᵐ x ∂(volume.restrict Ω), |m x| ≤ K) (hd : ∀ i, 0 < d i)
    (hu : Dockery.Linf.IsStrongSolution Ω m d u₀ u) (hu₀ : ∀ i, ∀ x ∈ closure Ω, 0 ≤ u₀ i x)
    (i : Fin N) (hne : ∃ x ∈ closure Ω, u₀ i x ≠ 0) {t : ℝ} (ht : 0 < t) {x : 𝔼}
    (hx : x ∈ closure Ω) : 0 < u i t x := by
  obtain ⟨K, hK⟩ := hm_bdd
  refine (huska_species hΩ hm_meas hK hd hu hu₀ i t).2 ?_ x hx t ⟨ht, le_rfl⟩
  obtain ⟨x₀, hx₀, hne₀⟩ := hne
  rw [← (hu i).2.1 x₀ hx₀] at hne₀
  have hc0 : ContinuousOn (fun y ↦ u i 0 y) (closure Ω) :=
    (continuousOn_species hu i 0).comp
      (by fun_prop : Continuous fun y : 𝔼 ↦ (y, (0 : ℝ))).continuousOn
      fun y hy ↦ ⟨hy, left_mem_Icc.2 le_rfl⟩
  have hev : ∀ᶠ y in 𝓝[Ω] x₀, u i 0 y ≠ 0 :=
    nhdsWithin_mono _ subset_closure ((hc0 x₀ hx₀).tendsto.eventually_ne hne₀)
  have : (𝓝[Ω] x₀).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hx₀
  obtain ⟨y, hy, hyΩ⟩ := (hev.and self_mem_nhdsWithin).exists
  exact ⟨y, hyΩ, hy⟩

end Dockery.Internal.Linf
