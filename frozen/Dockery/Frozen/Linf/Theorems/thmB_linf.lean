/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.MeasureTheory.Function.AEEqFun
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain
public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueStrongSolution
public import Dockery.Frozen.Defs.ExclusionLimit
public import Dockery.Frozen.Linf.Defs.IsStrongSolution
import Dockery.Linf.ThmB.Final

/-!
# Frozen declaration `Dockery.Linf.thmB_linf`

Theorem B, condition (1.3) of the joint paper (A. Yan and K.-Y. Lam),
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

/-- **Theorem B** (joint paper, §1.1; sign-changing `m`). "Assume (H), let `θ = θ_{d₁}` be the
steady state (1.2) of the slowest species, and put `Θ = log(max θ / min θ)` and `M = sup(m/θ)`.
Then (S) holds provided `Θ ≤ 0.56` and `(M − 1)Θ < 1.128` (1.3). Here `m` may change sign."
`M`, `Θ` as upper bounds: `m(x) ≤ M θ(x)` for a.e. `x ∈ Ω` (`M ≥ ess sup m/θ`) and
`θ(x) ≤ e^Θ θ(y)` for `x, y ∈ Ω̄`.
`θ = θ_{d₁}` (H5) is a hypothesis: a positive strong solution of (1.2) in
`∩_{1<p<∞} W^{2,p}(Ω)` with continuous `θ`, `∇θ` on `Ω̄` and `∂_ν θ = 0` at every point of `∂Ω`
(`LamLou.IsObliqueStrongSolution`, `a = d₁ I`, `b = 0`, `c = m − θ`, `p = ν`, `p₀ = 0`, `f = 0`).
(H1) as `IsSmoothConnectedDomain` (smooth instead of `C^{2+α}`); (H2) as `m` a.e. strongly
measurable, essentially bounded, not a.e. constant. (S): `u₁ → θ`, `uᵢ → 0` (`i ≥ 2`) uniformly on
`Ω̄`. -/
theorem thmB_linf {n : ℕ} (hn : 0 < n) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothConnectedDomain Ω) {m : EuclideanSpace ℝ (Fin n) → ℝ}
    (hm_meas : AEStronglyMeasurable m (volume.restrict Ω))
    (hm_bdd : ∃ K : ℝ, ∀ᵐ x ∂(volume.restrict Ω), |m x| ≤ K)
    (hm_nc : ¬ ∃ c : ℝ, m =ᵐ[volume.restrict Ω] fun _ ↦ c)
    {N : ℕ} (hN : 2 ≤ N) {d : Fin N → ℝ} (hd_pos : ∀ i, 0 < d i) (hd_mono : StrictMono d)
    {u₀ : Fin N → EuclideanSpace ℝ (Fin n) → ℝ} (hu₀_cont : ∀ i, ContinuousOn (u₀ i) (closure Ω))
    (hu₀_nonneg : ∀ i, ∀ x ∈ closure Ω, 0 ≤ u₀ i x) (hu₀_ne : ∀ i, ∃ x ∈ closure Ω, u₀ i x ≠ 0)
    {u : Fin N → ℝ → EuclideanSpace ℝ (Fin n) → ℝ} (hu : IsStrongSolution Ω m d u₀ u)
    {θ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hθ : IsObliqueStrongSolution Ω (fun _ ↦ d ⟨0, by omega⟩ • (1 : Matrix (Fin n) (Fin n) ℝ))
      (fun _ ↦ 0) (fun x ↦ m x - θ x) (fun x ↦ -inwardUnitNormal Ω x) (fun _ ↦ 0) θ (fun _ ↦ 0))
    (hθ_pos : ∀ x ∈ closure Ω, 0 < θ x)
    {M Θ : ℝ} (hM : ∀ᵐ x ∂(volume.restrict Ω), m x ≤ M * θ x)
    (hΘ : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, θ x ≤ Real.exp Θ * θ y)
    (h13a : Θ ≤ 0.56) (h13b : (M - 1) * Θ < 1.128) :
    ExclusionLimit Ω ⟨0, by omega⟩ u θ := by
  exact Dockery.Proof.Linf.thmB_linf_final hn hΩ hm_meas hm_bdd hm_nc hN hd_pos hd_mono
    hu₀_cont hu₀_nonneg hu₀_ne hu hθ hθ_pos hM hΘ h13a h13b

end Dockery.Linf
