/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.Linf.Hyp.SteadyState
public import Dockery.Linf.Facts.Basic

/-!
# Invariance of the `_linf` hypotheses under a change of `m` on a null set

`m ∈ L^∞(Ω)` is an equivalence class: the strong solution class
`Dockery.Linf.IsStrongSolution` and the hypothesis (H5) on `θ` depend on `m` only through its
values a.e. in `Ω`. With the truncation `Dockery.Internal.Linf.truncate`, this lets later proofs
replace `m` by a representative bounded at every point.

## Main statements

* `Dockery.Internal.Linf.isStrongSolution_congr_ae`
* `Dockery.Internal.Linf.isSteadyLinf_truncate`, `Dockery.Internal.Linf.isStrongSolution_truncate`

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, revision of 29 December 2026 (bounded measurable `m`), §1, (H2).
-/

public section

namespace Dockery.Internal.Linf

open Set Filter MeasureTheory ReactionDiffusionLib.LamLou

variable {n N : ℕ}

/-- The strong solution class depends on `m` only through its class modulo null sets in `Ω`. -/
theorem isStrongSolution_congr_ae {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {m m' : EuclideanSpace ℝ (Fin n) → ℝ} (hmm : m =ᵐ[volume.restrict Ω] m') {d : Fin N → ℝ}
    {u₀ : Fin N → EuclideanSpace ℝ (Fin n) → ℝ} {u : Fin N → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : Dockery.Linf.IsStrongSolution Ω m d u₀ u) :
    Dockery.Linf.IsStrongSolution Ω m' d u₀ u := by
  intro i
  obtain ⟨hc, h0, ⟨q, hq, hS⟩, hsub, hsup⟩ := hu i
  refine ⟨hc, h0, ⟨q, hq, fun τ T hτ hτT ↦
    IsParabolicStrongSolution.congr_ae_c (hS τ T hτ hτT) ?_⟩, hsub, hsup⟩
  filter_upwards [ae_restrict_prod_fst hmm (Ioo τ T)] with X hX
  rw [hX]

/-- If `|m| ≤ K` a.e. in `Ω`, then (H5) holds with `m` replaced by its truncation at `|K|`. -/
theorem isSteadyLinf_truncate {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {m θ : EuclideanSpace ℝ (Fin n) → ℝ} {d K : ℝ} (hK : ∀ᵐ x ∂(volume.restrict Ω), |m x| ≤ K)
    (hθ : IsSteadyLinf Ω m d θ) : IsSteadyLinf Ω (truncate K m) d θ :=
  hθ.congr_ae (hK.mono fun _ hx ↦ (truncate_eq hx).symm)

/-- If `|m| ≤ K` a.e. in `Ω`, then a strong solution for `m` is one for the truncation of `m`
at `|K|`. -/
theorem isStrongSolution_truncate {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {m : EuclideanSpace ℝ (Fin n) → ℝ} {K : ℝ} (hK : ∀ᵐ x ∂(volume.restrict Ω), |m x| ≤ K)
    {d : Fin N → ℝ} {u₀ : Fin N → EuclideanSpace ℝ (Fin n) → ℝ}
    {u : Fin N → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : Dockery.Linf.IsStrongSolution Ω m d u₀ u) :
    Dockery.Linf.IsStrongSolution Ω (truncate K m) d u₀ u :=
  isStrongSolution_congr_ae (hK.mono fun _ hx ↦ (truncate_eq hx).symm) hu

end Dockery.Internal.Linf
