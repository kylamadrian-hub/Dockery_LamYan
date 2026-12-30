/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic
public import PaperLib.Analysis.ParabolicEllipticSchauder.DefiningBoundary
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicStrongSolution
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicClassicalBoundarySubsolution
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicClassicalBoundarySupersolution

/-!
# Frozen declaration `Dockery.Linf.IsStrongSolution`

Frozen 2026-12-29, after approval by K.-Y. Lam and an independent statement audit. Do not edit;
a defect needs an author ruling and a versioned successor.

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, revision of 29 December 2026 (bounded measurable `m`), §1, standing assumptions (H).
-/

@[expose] public section

namespace Dockery.Linf

open Set TauCeti.PDE ReactionDiffusionLib.LamLou

/-- **Strong solution of (1.1) on `[0, ∞)` with initial data `u₀`** (joint paper, §1, after (H5):
"(1.1) has a unique global strong solution, with `uᵢ ∈ W^{2,1}_p(Ω × (τ, T))` for all `p < ∞`
and `0 < τ < T`"). For every species `i`:
* `uᵢ` is continuous on `[0, ∞) × Ω̄` and `uᵢ(0, ·) = u₀ᵢ` on `Ω̄`;
* for some `q > n + 2` and all `0 < τ < T`, `uᵢ ∈ W^{2,1}_q(Ω × (τ, T))` is a strong solution of
  `∂_tuᵢ = dᵢ Δuᵢ + (m − S) uᵢ`, `S = ∑ⱼ uⱼ` (`LamLou.IsParabolicStrongSolution` with `a = dᵢ I`,
  `b = 0`, `c = m − S`, `f = 0`; the equation holds a.e.);
* `∂_ν uᵢ = 0` on `∂Ω × (0, ∞)` in the classical sense: the spatial gradient extends continuously
  to `Ω̄ × (0, ∞)` and `Duᵢ · ν = 0` at every boundary point (`ν = -inwardUnitNormal Ω`), written as
  the two classical boundary inequalities `B uᵢ ≤ 0` and `B uᵢ ≥ 0` of Lam–Lou, Definition 1.1.1(2).
Space-time points of the Lam–Lou classes are `(x, t)`; here `u i t x`. -/
def IsStrongSolution {n N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (m : EuclideanSpace ℝ (Fin n) → ℝ) (d : Fin N → ℝ)
    (u₀ : Fin N → EuclideanSpace ℝ (Fin n) → ℝ)
    (u : Fin N → ℝ → EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∀ i, ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ u i q.1 q.2)
      (Ici 0 ×ˢ closure Ω) ∧
    (∀ x ∈ closure Ω, u i 0 x = u₀ i x) ∧
    (∃ q : ℝ, (n : ℝ) + 2 < q ∧ ∀ τ T : ℝ, 0 < τ → τ < T →
      IsParabolicStrongSolution q (Ω ×ˢ Ioo τ T)
        (fun _ ↦ d i • (1 : Matrix (Fin n) (Fin n) ℝ)) (fun _ ↦ 0)
        (fun X ↦ m X.1 - ∑ j, u j X.2 X.1) (fun _ ↦ 0) (fun X ↦ u i X.2 X.1)) ∧
    IsParabolicClassicalBoundarySubsolution Ω (Ioi 0) (Ioi 0)
      (fun X ↦ -inwardUnitNormal Ω X.1) (fun _ ↦ 0) (fun _ ↦ 0) (fun X ↦ u i X.2 X.1) ∧
    IsParabolicClassicalBoundarySupersolution Ω (Ioi 0) (Ioi 0)
      (fun X ↦ -inwardUnitNormal Ω X.1) (fun _ ↦ 0) (fun _ ↦ 0) (fun X ↦ u i X.2 X.1)

end Dockery.Linf
