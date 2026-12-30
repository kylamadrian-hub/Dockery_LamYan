/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Distribution.TestFunction.LinearEquiv
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Dilation

/-!
# Weak line derivatives under linear changes of variables

Let `μ` be an additive Haar measure on a finite-dimensional real normed space `E` and `e` a
continuous linear automorphism of `E` (not necessarily measure preserving). If `u'` is a weak
derivative of `u` in the direction `v` on an open set `Ω`, and `e` maps the open set `V` into `Ω`,
then `u' ∘ e` is a weak derivative of `u ∘ e` in the direction `e⁻¹ v` on `V`. The Jacobian factor
`|det e|⁻¹` of the substitution `y = e x` appears on both sides of the integration-by-parts
identity and cancels. Also: weak line derivatives are unchanged when the measure is multiplied by
a finite constant, and `Lᵖ` membership and almost-everywhere statements on `e⁻¹ s` follow from
those on `s`.

## Main statements

* `Dockery.Internal.Linf.integral_comp_continuousLinearEquiv`
* `Dockery.Internal.Linf.hasWeakLineDerivOn_comp_continuousLinearEquiv`
* `Dockery.Internal.Linf.hasWeakLineDerivOn_smul_measure`
* `Dockery.Internal.Linf.memLp_comp_continuousLinearEquiv_restrict`
* `Dockery.Internal.Linf.ae_comp_continuousLinearEquiv_restrict`

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., §5.2 (weak derivatives).
-/

public section

namespace Dockery.Internal.Linf

open MeasureTheory TopologicalSpace Set TauCeti
open scoped Distributions ENNReal

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [MeasurableSpace E]

/-- Weak line derivatives are unchanged when the measure is multiplied by a finite constant. -/
theorem hasWeakLineDerivOn_smul_measure {μ : Measure E} {Ω : Opens E} {u u' : E → F} {v : E}
    (h : HasWeakLineDerivOn μ Ω u u' v) {c : ℝ≥0∞} (hc : c ≠ ∞) :
    HasWeakLineDerivOn (c • μ) Ω u u' v := by
  obtain ⟨hF, hu, hu', hφ⟩ := hasWeakLineDerivOn_iff_testFunction.1 h
  refine hasWeakLineDerivOn_iff_testFunction.2
    ⟨hF, hu.smul_measure hc, hu'.smul_measure hc, fun φ ↦ ?_⟩
  rw [integral_smul_measure, integral_smul_measure, hφ φ, smul_neg]

variable [BorelSpace E] [FiniteDimensional ℝ E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- **Linear change of variables in a Bochner integral**: `∫ g(e x) dμ = |det e|⁻¹ ∫ g dμ`. -/
theorem integral_comp_continuousLinearEquiv (e : E ≃L[ℝ] E) (g : E → F) :
    ∫ x, g (e x) ∂μ = |LinearMap.det (e : E →ₗ[ℝ] E)|⁻¹ • ∫ y, g y ∂μ := by
  have hmap : μ.map e = ENNReal.ofReal |(LinearMap.det (e : E →ₗ[ℝ] E))⁻¹| • μ :=
    Measure.map_linearMap_addHaar_eq_smul_addHaar μ (LinearEquiv.isUnit_det' _).ne_zero
  have hcov := integral_map_equiv (μ := μ) e.toHomeomorph.toMeasurableEquiv g
  simp only [Homeomorph.toMeasurableEquiv_coe, ContinuousLinearEquiv.coe_toHomeomorph] at hcov
  rw [← hcov, hmap, integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _), abs_inv]

variable {μ}

/-- **Weak line derivatives under a linear change of variables.** If `u'` is the weak derivative
of `u` in the direction `v` on `Ω` and `e` maps `V` into `Ω`, then `u' ∘ e` is the weak derivative
of `u ∘ e` in the direction `e⁻¹ v` on `V`. No measure preservation is needed. -/
theorem hasWeakLineDerivOn_comp_continuousLinearEquiv {Ω V : Opens E} {u u' : E → F} {v : E}
    (h : HasWeakLineDerivOn μ Ω u u' v) (e : E ≃L[ℝ] E) (hVΩ : MapsTo e V Ω) :
    HasWeakLineDerivOn μ V (fun x ↦ u (e x)) (fun x ↦ u' (e x)) (e.symm v) := by
  obtain ⟨hF, hu, hu', hφ⟩ := hasWeakLineDerivOn_iff_testFunction.1 h
  refine hasWeakLineDerivOn_iff_testFunction.2 ⟨hF,
    hu.comp_continuousLinearEquiv_of_mapsTo e hVΩ,
    hu'.comp_continuousLinearEquiv_of_mapsTo e hVΩ, fun φ ↦ ?_⟩
  set ψ : 𝓓(Ω, ℝ) := e.transportTestFunction hVΩ φ with hψ
  have hφψ : ∀ x, (φ : E → ℝ) x = (ψ : E → ℝ) (e x) := fun x ↦ by
    simp [hψ, ContinuousLinearEquiv.transportTestFunction_apply]
  have hline : ∀ x, lineDeriv ℝ (φ : E → ℝ) x (e.symm v) = lineDeriv ℝ (ψ : E → ℝ) (e x) v := by
    intro x
    simp only [lineDeriv]
    congr 1
    funext t
    rw [hφψ, map_add, map_smul, ContinuousLinearEquiv.apply_symm_apply]
  have h1 := integral_comp_continuousLinearEquiv μ e fun y ↦ lineDeriv ℝ (ψ : E → ℝ) y v • u y
  have h2 := integral_comp_continuousLinearEquiv μ e fun y ↦ (ψ : E → ℝ) y • u' y
  simp only [← hline, ← hφψ] at h1 h2
  rw [h1, h2, hφ ψ, smul_neg]

omit [NormedSpace ℝ F] in
/-- `Lᵖ` membership on `e⁻¹ s` of `f ∘ e`, from `Lᵖ` membership of `f` on `s`. -/
theorem memLp_comp_continuousLinearEquiv_restrict {f : E → F} {p : ℝ≥0∞} {s : Set E}
    (hf : MemLp f p (μ.restrict s)) (e : E ≃L[ℝ] E) :
    MemLp (fun x ↦ f (e x)) p (μ.restrict (e ⁻¹' s)) := by
  have := Measure.eLpNorm_comp_continuousLinearEquiv_restrict_preimage μ f e p (s := s)
  simp only [Function.comp_def] at this
  rw [memLp_iff, this]
  exact ENNReal.mul_lt_top
    (ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg ENNReal.ofReal_ne_top) hf

/-- An almost-everywhere statement on `s` transfers to `e⁻¹ s` along `e`. -/
theorem ae_comp_continuousLinearEquiv_restrict {P : E → Prop} {s : Set E}
    (h : ∀ᵐ y ∂(μ.restrict s), P y) (e : E ≃L[ℝ] E) :
    ∀ᵐ x ∂(μ.restrict (e ⁻¹' s)), P (e x) := by
  have hdet : (e : E →L[ℝ] E).det ≠ 0 := (LinearEquiv.isUnit_det' e.toLinearEquiv).ne_zero
  exact ((Measure.ContinuousLinearMap.quasiMeasurePreserving μ (e : E →L[ℝ] E) hdet).restrict
    (mapsTo_preimage e s)).ae h

end Dockery.Internal.Linf
