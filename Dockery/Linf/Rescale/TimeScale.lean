/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.Linf.Rescale.WeakDerivLinearEquiv
public import Dockery.Frozen.Linf.Defs.IsStrongSolution
public import Dockery.NestedGroups.Reduction.Rescaling
import ReactionDiffusionLib.LamLou.Internal.Ch01KS.KSUnit

/-!
# Time rescaling of the strong solution class

Divide `m`, all densities and all diffusion rates by the same constant `κ > 0` and multiply time
by `κ` (joint §3.1.1): `ũᵢ(t, x) = κ⁻¹ uᵢ(κ⁻¹ t, x)`, `m̃ = κ⁻¹ m`, `d̃ᵢ = κ⁻¹ dᵢ`. If `u` is a
strong solution of (1.1) (`Dockery.Linf.IsStrongSolution`) with data `(m, d, u₀)`, then `ũ` is a
strong solution with data `(m̃, d̃, κ⁻¹ u₀)`.

The space-time change of variables is the linear automorphism `Φ(x, t) = (x, κ⁻¹ t)` of
`ℝⁿ × ℝ` (`Dockery.Internal.Linf.timeDilation`). It does not preserve Lebesgue measure; the weak
derivatives are transported by
`Dockery.Internal.Linf.hasWeakLineDerivOn_comp_continuousLinearEquiv`.

## Main statements

* `Dockery.Internal.Linf.isW21pSobolev_comp_timeDilation`: `W^{2,1}_p` under `Φ`, `D_t (u ∘ Φ) =
  κ⁻¹ (D_t u) ∘ Φ`.
* `Dockery.Internal.Linf.isParabolicStrongSolution_comp_timeDilation`: strong solutions of
  `u_t − aⁱʲ D_{ij} u − bⁱ D_i u − c u = f` under `Φ` and a constant factor.
* `Dockery.Internal.Linf.isParabolicClassicalBoundarySubsolution_comp_timeDilation`,
  `Dockery.Internal.Linf.isParabolicClassicalBoundarySupersolution_comp_timeDilation`: the
  classical boundary inequalities of Lam–Lou, Definition 1.1.1(2), under `Φ`.
* `Dockery.Internal.Linf.isStrongSolution_rescale`: the analogue of
  `Dockery.Proof.isClassicalSolution_rescale` for `Dockery.Linf.IsStrongSolution`.
* `Dockery.Internal.Linf.ae_le_mul_rescale`, `Dockery.Internal.Linf.ae_mem_Icc_rescale`,
  `Dockery.Internal.Linf.ae_nonneg_rescale`, `Dockery.Internal.Linf.initialData_rescale`:
  the remaining hypotheses of the `_linf` theorems after the rescaling.

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, revision of 29 December 2026 (bounded measurable `m`), §3.1.1.
-/

public section

noncomputable section

namespace Dockery.Internal.Linf

open Set Filter MeasureTheory TauCeti TauCeti.PDE ReactionDiffusionLib.LamLou
open ReactionDiffusionLib.ParabolicEmbedding

variable {n N : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-- Lebesgue measure on `ℝⁿ × ℝ` is an additive Haar measure (activated locally). -/
theorem volume_isAddHaarMeasure_prod_real :
    (volume : Measure (E × ℝ)).IsAddHaarMeasure :=
  inferInstanceAs ((volume : Measure E).prod (volume : Measure ℝ)).IsAddHaarMeasure

attribute [local instance] volume_isAddHaarMeasure_prod_real

/-- The time dilation `Φ(x, t) = (x, κ⁻¹ t)` of `ℝⁿ × ℝ`, for `κ ≠ 0`. -/
def timeDilation (κ : ℝ) (hκ : κ ≠ 0) : (E × ℝ) ≃L[ℝ] (E × ℝ) :=
  ContinuousLinearEquiv.equivOfInverse
    ((ContinuousLinearMap.fst ℝ E ℝ).prod (κ⁻¹ • ContinuousLinearMap.snd ℝ E ℝ))
    ((ContinuousLinearMap.fst ℝ E ℝ).prod (κ • ContinuousLinearMap.snd ℝ E ℝ))
    (fun X ↦ by simp [hκ]) (fun X ↦ by simp [hκ])

theorem timeDilation_apply {κ : ℝ} (hκ : κ ≠ 0) (X : E × ℝ) :
    timeDilation κ hκ X = (X.1, κ⁻¹ * X.2) := by
  simp [timeDilation]

theorem timeDilation_symm_apply {κ : ℝ} (hκ : κ ≠ 0) (X : E × ℝ) :
    (timeDilation κ hκ).symm X = (X.1, κ * X.2) := by
  rw [ContinuousLinearEquiv.symm_apply_eq, timeDilation_apply, inv_mul_cancel_left₀ hκ]

/-- `Φ` maps the interior of `Φ⁻¹ Q` into the interior of `Q`. -/
theorem mapsTo_interior_timeDilation {κ : ℝ} (hκ : κ ≠ 0) (Q : Set (E × ℝ)) :
    MapsTo (timeDilation κ hκ)
      ((⟨interior (timeDilation κ hκ ⁻¹' Q), isOpen_interior⟩ :
        TopologicalSpace.Opens (E × ℝ)) : Set (E × ℝ))
      ((⟨interior Q, isOpen_interior⟩ : TopologicalSpace.Opens (E × ℝ)) : Set (E × ℝ)) := by
  intro X hX
  change X ∈ interior (timeDilation κ hκ ⁻¹' Q) at hX
  have h := (timeDilation κ hκ).toHomeomorph.preimage_interior Q
  rw [ContinuousLinearEquiv.coe_toHomeomorph] at h
  rw [← h] at hX
  exact hX

/-- `Φ⁻¹ (Ω × (κ⁻¹ τ, κ⁻¹ T)) = Ω × (τ, T)` for `κ > 0`. -/
theorem preimage_timeDilation_prod_Ioo {κ : ℝ} (hκ : 0 < κ) (Ω : Set E) (τ T : ℝ) :
    timeDilation κ hκ.ne' ⁻¹' (Ω ×ˢ Ioo (κ⁻¹ * τ) (κ⁻¹ * T)) = Ω ×ˢ Ioo τ T := by
  ext X
  have hk := inv_pos.2 hκ
  simp only [mem_preimage, timeDilation_apply, mem_prod, mem_Ioo, mul_lt_mul_iff_right₀ hk]

/-- **`W^{2,1}_p` under the time dilation**: `u ∘ Φ ∈ W^{2,1}_p(Φ⁻¹ Q)`, with spatial derivatives
`(D_i u) ∘ Φ`, `(D_j D_i u) ∘ Φ` and time derivative `κ⁻¹ (D_t u) ∘ Φ`. -/
theorem isW21pSobolev_comp_timeDilation {κ : ℝ} (hκ : κ ≠ 0) {p : ℝ} {Q : Set (E × ℝ)}
    {u ut : E × ℝ → ℂ} {ux : Fin n → E × ℝ → ℂ} {uxx : Fin n → Fin n → E × ℝ → ℂ}
    (hu : IsW21pSobolev p Q u ut ux uxx) :
    IsW21pSobolev p (timeDilation κ hκ ⁻¹' Q) (fun X ↦ u (timeDilation κ hκ X))
      (fun X ↦ κ⁻¹ • ut (timeDilation κ hκ X)) (fun i X ↦ ux i (timeDilation κ hκ X))
      (fun i j X ↦ uxx i j (timeDilation κ hκ X)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hu
  have hmaps := mapsTo_interior_timeDilation hκ Q
  have hsp : ∀ i : Fin n, (timeDilation κ hκ).symm (EuclideanSpace.single i 1, 0) =
      (EuclideanSpace.single i 1, 0) := fun i ↦ by
    rw [timeDilation_symm_apply, mul_zero]
  refine ⟨memLp_comp_continuousLinearEquiv_restrict h1 _,
    fun i ↦ memLp_comp_continuousLinearEquiv_restrict (h2 i) _,
    fun i j ↦ memLp_comp_continuousLinearEquiv_restrict (h3 i j) _,
    (memLp_comp_continuousLinearEquiv_restrict h4 _).const_smul κ⁻¹, fun i ↦ ?_, fun i j ↦ ?_,
    ?_⟩
  · have h := hasWeakLineDerivOn_comp_continuousLinearEquiv (h5 i) _ hmaps
    rwa [hsp] at h
  · have h := hasWeakLineDerivOn_comp_continuousLinearEquiv (h6 i j) _ hmaps
    rwa [hsp] at h
  · have h := (hasWeakLineDerivOn_comp_continuousLinearEquiv h7 _ hmaps).smul_direction κ⁻¹
    have ht : κ⁻¹ • (timeDilation κ hκ).symm ((0 : E), (1 : ℝ)) = (0, 1) := by
      rw [timeDilation_symm_apply, Prod.smul_mk, smul_zero, smul_eq_mul, mul_one,
        inv_mul_cancel₀ hκ]
    rw [ht] at h
    exact h

/-- The real-valued form of `isW21pSobolev_comp_timeDilation`, as used by
`ReactionDiffusionLib.LamLou.IsParabolicStrongSolution`. -/
theorem isW21pSobolev_comp_timeDilation_real {κ : ℝ} (hκ : κ ≠ 0) {p : ℝ} {Q : Set (E × ℝ)}
    {u ut : E × ℝ → ℝ} {ux : Fin n → E × ℝ → ℝ} {uxx : Fin n → Fin n → E × ℝ → ℝ}
    (hu : IsW21pSobolev p Q (fun X ↦ (u X : ℂ)) (fun X ↦ (ut X : ℂ)) (fun i X ↦ (ux i X : ℂ))
      (fun i j X ↦ (uxx i j X : ℂ))) :
    IsW21pSobolev p (timeDilation κ hκ ⁻¹' Q) (fun X ↦ (u (timeDilation κ hκ X) : ℂ))
      (fun X ↦ ((κ⁻¹ * ut (timeDilation κ hκ X) : ℝ) : ℂ))
      (fun i X ↦ (ux i (timeDilation κ hκ X) : ℂ))
      (fun i j X ↦ (uxx i j (timeDilation κ hκ X) : ℂ)) := by
  have h := isW21pSobolev_comp_timeDilation hκ hu
  have he : (fun X ↦ κ⁻¹ • ((ut (timeDilation κ hκ X) : ℝ) : ℂ)) =
      fun X ↦ ((κ⁻¹ * ut (timeDilation κ hκ X) : ℝ) : ℂ) := by
    funext X
    rw [Complex.real_smul, Complex.ofReal_mul]
  rw [he] at h
  exact h

/-- **Strong solutions under the time dilation.** If `u` solves
`u_t − aⁱʲ D_{ij} u − bⁱ D_i u − c u = f` a.e. in `Q`, then `λ (u ∘ Φ)` solves the equation with
coefficients `κ⁻¹ a ∘ Φ`, `κ⁻¹ b ∘ Φ`, `κ⁻¹ c ∘ Φ` and right side `λ κ⁻¹ f ∘ Φ` a.e. in
`Φ⁻¹ Q`. -/
theorem isParabolicStrongSolution_comp_timeDilation {κ : ℝ} (hκ : κ ≠ 0) (lam : ℝ) {q : ℝ}
    {Q : Set (E × ℝ)} {a : E × ℝ → Matrix (Fin n) (Fin n) ℝ} {b : E × ℝ → E}
    {c f u : E × ℝ → ℝ} (h : IsParabolicStrongSolution q Q a b c f u) :
    IsParabolicStrongSolution q (timeDilation κ hκ ⁻¹' Q)
      (fun X ↦ κ⁻¹ • a (timeDilation κ hκ X)) (fun X ↦ κ⁻¹ • b (timeDilation κ hκ X))
      (fun X ↦ κ⁻¹ * c (timeDilation κ hκ X)) (fun X ↦ lam * (κ⁻¹ * f (timeDilation κ hκ X)))
      (fun X ↦ lam * u (timeDilation κ hκ X)) := by
  obtain ⟨ut, ux, uxx, hW, heq⟩ := h
  set Φ := timeDilation κ hκ
  refine ⟨fun X ↦ lam * (κ⁻¹ * ut (Φ X)), fun i X ↦ lam * ux i (Φ X),
    fun i j X ↦ lam * uxx i j (Φ X),
    Internal.Ch01KS.isW21pSobolev_const_mul lam (isW21pSobolev_comp_timeDilation_real hκ hW), ?_⟩
  filter_upwards [ae_comp_continuousLinearEquiv_restrict heq Φ] with X hX
  have h1 : ∑ i, ∑ j, (κ⁻¹ • a (Φ X)) i j * (lam * uxx i j (Φ X)) =
      lam * κ⁻¹ * ∑ i, ∑ j, a (Φ X) i j * uxx i j (Φ X) := by
    simp only [Finset.mul_sum, Matrix.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have h2 : ∑ i, (κ⁻¹ • b (Φ X)) i * (lam * ux i (Φ X)) =
      lam * κ⁻¹ * ∑ i, b (Φ X) i * ux i (Φ X) := by
    simp only [Finset.mul_sum, PiLp.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h1, h2]
  linear_combination lam * κ⁻¹ * hX

/-- The classical boundary inequality `B u ≤ g` of Lam–Lou, Definition 1.1.1(2), under the time
dilation `(x, t) ↦ (x, κ⁻¹ t)` and multiplication by `λ ≥ 0`. -/
theorem isParabolicClassicalBoundarySubsolution_comp_timeDilation {κ lam : ℝ} (hlam : 0 ≤ lam)
    {Ω : Set E} {I J I' J' : Set ℝ} (hI : ∀ t ∈ I', κ⁻¹ * t ∈ I) (hJ : ∀ t ∈ J', κ⁻¹ * t ∈ J)
    {p : E × ℝ → E} {p0 g u : E × ℝ → ℝ}
    (h : IsParabolicClassicalBoundarySubsolution Ω I J p p0 g u) :
    IsParabolicClassicalBoundarySubsolution Ω I' J' (fun X ↦ p (X.1, κ⁻¹ * X.2))
      (fun X ↦ p0 (X.1, κ⁻¹ * X.2)) (fun X ↦ lam * g (X.1, κ⁻¹ * X.2))
      (fun X ↦ lam * u (X.1, κ⁻¹ * X.2)) := by
  obtain ⟨hc, Du, hDc, hD, hB⟩ := h
  have hψ : Continuous fun X : E × ℝ ↦ (X.1, κ⁻¹ * X.2) := by fun_prop
  have hmaps : MapsTo (fun X : E × ℝ ↦ (X.1, κ⁻¹ * X.2)) (closure Ω ×ˢ I') (closure Ω ×ˢ I) :=
    fun X hX ↦ ⟨hX.1, hI _ hX.2⟩
  refine ⟨continuousOn_const.mul (hc.comp hψ.continuousOn hmaps),
    fun X ↦ lam • Du (X.1, κ⁻¹ * X.2), (hDc.comp hψ.continuousOn hmaps).const_smul lam,
    fun X hX ↦ (hD (X.1, κ⁻¹ * X.2) ⟨hX.1, hI _ hX.2⟩).const_mul lam, fun X hX ↦ ?_⟩
  have hb := mul_le_mul_of_nonneg_left (hB (X.1, κ⁻¹ * X.2) ⟨hX.1, hJ _ hX.2⟩) hlam
  rw [smul_apply, smul_eq_mul]
  linarith

/-- The classical boundary inequality `B u ≥ g` of Lam–Lou, Definition 1.1.1(2), under the time
dilation `(x, t) ↦ (x, κ⁻¹ t)` and multiplication by `λ ≥ 0`. -/
theorem isParabolicClassicalBoundarySupersolution_comp_timeDilation {κ lam : ℝ} (hlam : 0 ≤ lam)
    {Ω : Set E} {I J I' J' : Set ℝ} (hI : ∀ t ∈ I', κ⁻¹ * t ∈ I) (hJ : ∀ t ∈ J', κ⁻¹ * t ∈ J)
    {p : E × ℝ → E} {p0 g u : E × ℝ → ℝ}
    (h : IsParabolicClassicalBoundarySupersolution Ω I J p p0 g u) :
    IsParabolicClassicalBoundarySupersolution Ω I' J' (fun X ↦ p (X.1, κ⁻¹ * X.2))
      (fun X ↦ p0 (X.1, κ⁻¹ * X.2)) (fun X ↦ lam * g (X.1, κ⁻¹ * X.2))
      (fun X ↦ lam * u (X.1, κ⁻¹ * X.2)) := by
  obtain ⟨hc, Du, hDc, hD, hB⟩ := h
  have hψ : Continuous fun X : E × ℝ ↦ (X.1, κ⁻¹ * X.2) := by fun_prop
  have hmaps : MapsTo (fun X : E × ℝ ↦ (X.1, κ⁻¹ * X.2)) (closure Ω ×ˢ I') (closure Ω ×ˢ I) :=
    fun X hX ↦ ⟨hX.1, hI _ hX.2⟩
  refine ⟨continuousOn_const.mul (hc.comp hψ.continuousOn hmaps),
    fun X ↦ lam • Du (X.1, κ⁻¹ * X.2), (hDc.comp hψ.continuousOn hmaps).const_smul lam,
    fun X hX ↦ (hD (X.1, κ⁻¹ * X.2) ⟨hX.1, hI _ hX.2⟩).const_mul lam, fun X hX ↦ ?_⟩
  have hb := mul_le_mul_of_nonneg_left (hB (X.1, κ⁻¹ * X.2) ⟨hX.1, hJ _ hX.2⟩) hlam
  rw [smul_apply, smul_eq_mul]
  linarith

/-- **Rescaling of a strong solution of (1.1).** For `κ > 0`, `ũᵢ(t, x) = κ⁻¹ uᵢ(κ⁻¹ t, x)` is a
strong solution with data `(κ⁻¹ m, κ⁻¹ d, κ⁻¹ u₀)` (the analogue of
`Dockery.Proof.isClassicalSolution_rescale`; no hypothesis on `Ω`). -/
theorem isStrongSolution_rescale {κ : ℝ} (hκ : 0 < κ) {Ω : Set E} {m : E → ℝ} {d : Fin N → ℝ}
    {u₀ : Fin N → E → ℝ} {u : Fin N → ℝ → E → ℝ}
    (hu : Dockery.Linf.IsStrongSolution Ω m d u₀ u) :
    Dockery.Linf.IsStrongSolution Ω (fun x ↦ κ⁻¹ * m x) (fun i ↦ κ⁻¹ * d i)
      (fun i x ↦ κ⁻¹ * u₀ i x) (fun i ↦ Dockery.Proof.rescaleFn κ (u i)) := by
  intro i
  obtain ⟨hc, h0, ⟨q, hq, hS⟩, hsub, hsup⟩ := hu i
  have hk := inv_pos.2 hκ
  have hI := Dockery.Proof.mem_Ioi_rescale hκ
  refine ⟨continuousOn_const.mul
      (Dockery.Proof.continuousOn_comp_rescale (G := u i) (Dockery.Proof.mem_Ici_rescale hκ) hc),
    fun x hx ↦ by simp [Dockery.Proof.rescaleFn_apply, h0 x hx], ⟨q, hq, fun τ T hτ hτT ↦ ?_⟩,
    ?_, ?_⟩
  · have h := isParabolicStrongSolution_comp_timeDilation hκ.ne' κ⁻¹
      (hS (κ⁻¹ * τ) (κ⁻¹ * T) (mul_pos hk hτ) (mul_lt_mul_of_pos_left hτT hk))
    rw [preimage_timeDilation_prod_Ioo hκ] at h
    convert h using 1
    · funext X
      rw [smul_smul]
    · funext X
      simp
    · funext X
      simp only [timeDilation_apply, Dockery.Proof.rescaleFn_apply]
      rw [mul_sub, Finset.mul_sum]
    · funext X
      simp
    · funext X
      simp [timeDilation_apply, Dockery.Proof.rescaleFn_apply]
  · have h := isParabolicClassicalBoundarySubsolution_comp_timeDilation hk.le hI hI hsub
    simpa only [mul_zero, Dockery.Proof.rescaleFn_apply] using h
  · have h := isParabolicClassicalBoundarySupersolution_comp_timeDilation hk.le hI hI hsup
    simpa only [mul_zero, Dockery.Proof.rescaleFn_apply] using h

/-- The bound `m ≤ M θ` a.e. is invariant under `(m, θ) ↦ (κ⁻¹ m, κ⁻¹ θ)`. -/
theorem ae_le_mul_rescale {κ : ℝ} (hκ : 0 < κ) {Ω : Set E} {m θ : E → ℝ} {M : ℝ}
    (hM : ∀ᵐ x ∂(volume.restrict Ω), m x ≤ M * θ x) :
    ∀ᵐ x ∂(volume.restrict Ω), κ⁻¹ * m x ≤ M * (κ⁻¹ * θ x) := by
  filter_upwards [hM] with x hx
  have := mul_le_mul_of_nonneg_left hx (inv_pos.2 hκ).le
  linarith

/-- The bounds `a ≤ m ≤ b` a.e. become `κ⁻¹ a ≤ κ⁻¹ m ≤ κ⁻¹ b`. -/
theorem ae_mem_Icc_rescale {κ : ℝ} (hκ : 0 < κ) {Ω : Set E} {m : E → ℝ} {a b : ℝ}
    (hm : ∀ᵐ x ∂(volume.restrict Ω), a ≤ m x ∧ m x ≤ b) :
    ∀ᵐ x ∂(volume.restrict Ω), κ⁻¹ * a ≤ κ⁻¹ * m x ∧ κ⁻¹ * m x ≤ κ⁻¹ * b := by
  filter_upwards [hm] with x hx
  exact ⟨mul_le_mul_of_nonneg_left hx.1 (inv_pos.2 hκ).le,
    mul_le_mul_of_nonneg_left hx.2 (inv_pos.2 hκ).le⟩

/-- `m ≥ 0` a.e. is invariant under `m ↦ κ⁻¹ m`. -/
theorem ae_nonneg_rescale {κ : ℝ} (hκ : 0 < κ) {Ω : Set E} {m : E → ℝ}
    (hm : ∀ᵐ x ∂(volume.restrict Ω), 0 ≤ m x) :
    ∀ᵐ x ∂(volume.restrict Ω), 0 ≤ κ⁻¹ * m x := by
  filter_upwards [hm] with x hx
  exact mul_nonneg (inv_pos.2 hκ).le hx

/-- The hypotheses on `d`, `u₀` and `θ` of the `_linf` theorems are invariant under the
rescaling by `κ > 0`. -/
theorem initialData_rescale {κ : ℝ} (hκ : 0 < κ) {Ω : Set E} {d : Fin N → ℝ}
    {u₀ : Fin N → E → ℝ} {θ : E → ℝ} (hd_pos : ∀ i, 0 < d i) (hd_mono : StrictMono d)
    (hu₀_cont : ∀ i, ContinuousOn (u₀ i) (closure Ω))
    (hu₀_nonneg : ∀ i, ∀ x ∈ closure Ω, 0 ≤ u₀ i x) (hu₀_ne : ∀ i, ∃ x ∈ closure Ω, u₀ i x ≠ 0)
    (hθ_pos : ∀ x ∈ closure Ω, 0 < θ x) {Θ : ℝ}
    (hΘ : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, θ x ≤ Real.exp Θ * θ y) :
    (∀ i, 0 < κ⁻¹ * d i) ∧ StrictMono (fun i ↦ κ⁻¹ * d i) ∧
      (∀ i, ContinuousOn (fun x ↦ κ⁻¹ * u₀ i x) (closure Ω)) ∧
      (∀ i, ∀ x ∈ closure Ω, 0 ≤ κ⁻¹ * u₀ i x) ∧
      (∀ i, ∃ x ∈ closure Ω, κ⁻¹ * u₀ i x ≠ 0) ∧
      (∀ x ∈ closure Ω, 0 < κ⁻¹ * θ x) ∧
      (∀ x ∈ closure Ω, ∀ y ∈ closure Ω, κ⁻¹ * θ x ≤ Real.exp Θ * (κ⁻¹ * θ y)) := by
  have hk := inv_pos.2 hκ
  refine ⟨fun i ↦ mul_pos hk (hd_pos i), fun a b hab ↦ mul_lt_mul_of_pos_left (hd_mono hab) hk,
    fun i ↦ continuousOn_const.mul (hu₀_cont i),
    fun i x hx ↦ mul_nonneg hk.le (hu₀_nonneg i x hx), fun i ↦ ?_,
    fun x hx ↦ mul_pos hk (hθ_pos x hx), fun x hx y hy ↦ ?_⟩
  · obtain ⟨x, hx, hx0⟩ := hu₀_ne i
    exact ⟨x, hx, mul_ne_zero hk.ne' hx0⟩
  · have := mul_le_mul_of_nonneg_left (hΘ x hx y hy) hk.le
    linarith

end Dockery.Internal.Linf
