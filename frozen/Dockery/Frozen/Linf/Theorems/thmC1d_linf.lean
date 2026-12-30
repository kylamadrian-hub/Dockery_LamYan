/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.MeasureTheory.Function.AEEqFun
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueStrongSolution
public import Dockery.Frozen.Defs.ExclusionLimit
public import Dockery.Frozen.Linf.Defs.IsStrongSolution
import Dockery.Linf.ThmC.Final

/-!
# Frozen declaration `Dockery.Linf.thmC1d_linf`

Theorem C (one space dimension) of the joint paper (A. Yan and K.-Y. Lam),
for bounded measurable `m` and strong solutions.
Frozen 2026-12-29, after approval by K.-Y. Lam and an independent statement audit. Do not edit;
a defect needs an author ruling and a versioned successor.

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, revision of 29 December 2026 (bounded measurable `m`), §1.1.
-/

@[expose] public section

namespace Dockery.Linf

open Set Filter Topology MeasureTheory TauCeti.PDE ReactionDiffusionLib.LamLou

/-- **Theorem C** (joint paper, §1.1; one space dimension). "Assume (H) with `Ω ⊂ ℝ` a bounded
open interval and `m ≥ 0`, and let `θ = θ_{d₁}` be the steady state (1.2) of the slowest species.
Then (S) holds provided `log(max θ / min θ) ≤ 0.56`. No bound on `sup(m/θ)` is needed."
Interval form (author ruling 2026-12-29): `Ω = (a, b) ⊂ ℝ`, as a subset of
`EuclideanSpace ℝ (Fin 1)`, with `a < b`. `m ≥ 0` a.e.; `log(max θ / min θ) ≤ 0.56` as
`θ(x) ≤ e^{0.56} θ(y)` for `x, y ∈ Ω̄`.
`θ = θ_{d₁}` (H5) is a hypothesis: a positive strong solution of (1.2) in
`∩_{1<p<∞} W^{2,p}(Ω)` with continuous `θ`, `θ'` on `Ω̄` and `θ' = 0` at both endpoints
(`LamLou.IsObliqueStrongSolution`, `a = d₁`, `b = 0`, `c = m − θ`, `p = ν`, `p₀ = 0`, `f = 0`).
(H2) as `m` a.e. strongly measurable, essentially bounded, not a.e. constant. (S): `u₁ → θ`,
`uᵢ → 0` (`i ≥ 2`) uniformly on `Ω̄`. -/
theorem thmC1d_linf {Ω : Set (EuclideanSpace ℝ (Fin 1))} {a b : ℝ} (hab : a < b)
    (hΩ : Ω = {x | a < x 0 ∧ x 0 < b}) {m : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hm_meas : AEStronglyMeasurable m (volume.restrict Ω))
    (hm_bdd : ∃ K : ℝ, ∀ᵐ x ∂(volume.restrict Ω), |m x| ≤ K)
    (hm_nc : ¬ ∃ c : ℝ, m =ᵐ[volume.restrict Ω] fun _ ↦ c)
    {N : ℕ} (hN : 2 ≤ N) {d : Fin N → ℝ} (hd_pos : ∀ i, 0 < d i) (hd_mono : StrictMono d)
    {u₀ : Fin N → EuclideanSpace ℝ (Fin 1) → ℝ} (hu₀_cont : ∀ i, ContinuousOn (u₀ i) (closure Ω))
    (hu₀_nonneg : ∀ i, ∀ x ∈ closure Ω, 0 ≤ u₀ i x) (hu₀_ne : ∀ i, ∃ x ∈ closure Ω, u₀ i x ≠ 0)
    {u : Fin N → ℝ → EuclideanSpace ℝ (Fin 1) → ℝ} (hu : IsStrongSolution Ω m d u₀ u)
    {θ : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hθ : IsObliqueStrongSolution Ω (fun _ ↦ d ⟨0, by omega⟩ • (1 : Matrix (Fin 1) (Fin 1) ℝ))
      (fun _ ↦ 0) (fun x ↦ m x - θ x) (fun x ↦ -inwardUnitNormal Ω x) (fun _ ↦ 0) θ (fun _ ↦ 0))
    (hθ_pos : ∀ x ∈ closure Ω, 0 < θ x)
    (hm_nonneg : ∀ᵐ x ∂(volume.restrict Ω), 0 ≤ m x)
    (hC : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, θ x ≤ Real.exp 0.56 * θ y) :
    ExclusionLimit Ω ⟨0, by omega⟩ u θ := by
  exact Dockery.Proof.Linf.thmC1d_linf_final hab hΩ hm_meas hm_bdd hm_nc hN hd_pos hd_mono
    hu₀_cont hu₀_nonneg hu₀_ne hu hθ hθ_pos hm_nonneg hC

end Dockery.Linf
