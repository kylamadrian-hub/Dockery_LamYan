/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.Frozen.Linf.Defs.IsStrongSolution
public import Dockery.Linf.Hyp.SteadyState
public import Dockery.NestedGroups.Entropy.Derivative
public import Dockery.DensityEstimate.IntegratedBasics

/-!
# The three analytic statements used by the proof of Theorem C for strong solutions

The proof of the `_linf` Theorem C (`Dockery.Linf.thmC1d_linf`) follows the classical proof
(`Dockery.Proof.thmC1d_final`). Three of its analytic steps are isolated here as propositions;
`Dockery.Internal.Linf.thmC1d_linf_rel` proves the theorem from them.

* `LinfCompactness` (fact 3): time translates of a strong solution are precompact in
  `C([a, b] × Ω̄)`; the limits are continuous and nonnegative. Same statement as the draft
  `exists_subseq_tendsto_linf` (`Dockery/Linf/Compact/Holder.lean.txt`).
* `LinfEnergyIdentity`: on every window `[a, b] ⊆ (0, ∞)` the entropy
  `ℰ(t) = ∫_Ω (S − ∑ᵢ fᵢ log Uᵢ)` is the primitive of an integrable `ℰ'`, and for a.e.
  `t ∈ (a, b)`, `−ℰ'(t)` is the integral of the
  dissipation integrand obtained after the integrations by parts of (3.2.1)
  (`dissipIntegrand`; compare `Dockery.Internal.Wire3.neg_integral_entropyRate_eq_all`).
* `LinfHarnack`: an interior Harnack inequality with a constant uniform in time,
  `uᵢ(t, x) ≤ C uᵢ(t + 1, y)` for `t ≥ 1`, `x, y` in a compact `K ⊆ Ω`. It replaces the strong
  maximum principle for the entire limit solution (input SMP of the classical proof): the limits
  of time translates given by `LinfCompactness` are only continuous.

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, revision of 29 December 2026 (bounded measurable `m`), §1, (H); §3.2, (3.2.1);
  §3.5, proof of Theorem C.
-/

@[expose] public section

namespace Dockery.Internal.Linf

open Set Filter Topology MeasureTheory TauCeti.PDE ReactionDiffusionLib.LamLou
open scoped Gradient

/-- **The dissipation integrand** of (3.2.1) after the integrations by parts, at a fixed time
with densities `v`: `(S − θ)² − d₀ D(S/θ − 1)(∇θ) − ∑ᵢ ∑_{j ≤ i} dⱼ D(fᵢwⱼ/Uᵢ)(∇vⱼ)`,
`S = ∑ₖ vₖ`, `Uᵢ = ∑_{j ≤ i} wⱼvⱼ`. It involves first derivatives of `v` only. -/
noncomputable def dissipIntegrand {n N : ℕ} (d₀ : ℝ) (d : Fin N → ℝ)
    (θ : EuclideanSpace ℝ (Fin n) → ℝ) (w f v : Fin N → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (∑ k, v k x - θ x) ^ 2 - d₀ * fderiv ℝ (fun y ↦ (∑ k, v k y) / θ y - 1) x (∇ θ x) -
    ∑ i, ∑ j ∈ Finset.Iic i, d j *
      fderiv ℝ (fun y ↦ f i y * w j y / Dockery.Proof.cumMassFn w v i y) x (∇ (v j) x)

/-- **Fact 3: precompactness of time translates.** For a strong solution of (1.1) with bounded
measurable `m` and nonnegative continuous initial data on a smooth bounded connected domain, and
times `t_k → ∞`, a subsequence of `uᵢ(t_k + ·)` converges uniformly on every `[a, b] × Ω̄` to a
function that is continuous and nonnegative on `ℝ × Ω̄`. -/
def LinfCompactness : Prop :=
  ∀ {n N : ℕ}, 0 < n → ∀ {Ω : Set (EuclideanSpace ℝ (Fin n))}, IsSmoothConnectedDomain Ω →
    ∀ {m : EuclideanSpace ℝ (Fin n) → ℝ}, AEStronglyMeasurable m (volume.restrict Ω) →
    (∃ K : ℝ, ∀ᵐ x ∂(volume.restrict Ω), |m x| ≤ K) →
    ∀ {d : Fin N → ℝ}, (∀ i, 0 < d i) →
    ∀ {u₀ : Fin N → EuclideanSpace ℝ (Fin n) → ℝ}, (∀ i, ContinuousOn (u₀ i) (closure Ω)) →
    (∀ i, ∀ x ∈ closure Ω, 0 ≤ u₀ i x) →
    ∀ {u : Fin N → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}, Dockery.Linf.IsStrongSolution Ω m d u₀ u →
    ∀ tk : ℕ → ℝ, Tendsto tk atTop atTop →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ w : Fin N → ℝ → EuclideanSpace ℝ (Fin n) → ℝ,
      (∀ i, ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ w i q.1 q.2)
        (univ ×ˢ closure Ω)) ∧
      (∀ i, ∀ s, ∀ x ∈ closure Ω, 0 ≤ w i s x) ∧
      ∀ a b : ℝ, ∀ ε > (0 : ℝ), ∀ᶠ k in atTop, ∀ i, ∀ s ∈ Icc a b, ∀ x ∈ closure Ω,
        |u i (tk (φ k) + s) x - w i s x| < ε

/-- **The entropy identity for strong solutions, a.e. in time.** For a strong solution of (1.1)
with bounded measurable `m` and nonnegative, nonzero continuous initial data, a positive
solution `θ` of (1.2) with diffusion rate `d₀ > 0` (hypothesis (H5)), weights `wⱼ > 0` and
coefficients `fᵢ` that are `C¹` in `Ω`, continuous on `Ω̄`, with bounded derivatives, and
`∑ᵢ fᵢ = θ`: on every window `[a, b]`, `0 < a < b`, the entropy `ℰ(t) = ∫_Ω (S − ∑ᵢ fᵢ log Uᵢ)`
is the primitive of an integrable `ℰ'`, and `−ℰ'(t) = ∫_Ω dissipIntegrand` for a.e.
`t ∈ (a, b)`. -/
def LinfEnergyIdentity : Prop :=
  ∀ {n N : ℕ}, 0 < n → ∀ {Ω : Set (EuclideanSpace ℝ (Fin n))}, IsSmoothConnectedDomain Ω →
    ∀ {m : EuclideanSpace ℝ (Fin n) → ℝ}, AEStronglyMeasurable m (volume.restrict Ω) →
    (∃ K : ℝ, ∀ᵐ x ∂(volume.restrict Ω), |m x| ≤ K) →
    ∀ {d : Fin N → ℝ}, (∀ i, 0 < d i) →
    ∀ {u₀ : Fin N → EuclideanSpace ℝ (Fin n) → ℝ}, (∀ i, ContinuousOn (u₀ i) (closure Ω)) →
    (∀ i, ∀ x ∈ closure Ω, 0 ≤ u₀ i x) → (∀ i, ∃ x ∈ closure Ω, u₀ i x ≠ 0) →
    ∀ {u : Fin N → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}, Dockery.Linf.IsStrongSolution Ω m d u₀ u →
    ∀ {d₀ : ℝ}, 0 < d₀ → ∀ {θ : EuclideanSpace ℝ (Fin n) → ℝ}, IsSteadyLinf Ω m d₀ θ →
    (∀ x ∈ closure Ω, 0 < θ x) →
    ∀ {w f : Fin N → EuclideanSpace ℝ (Fin n) → ℝ}, (∀ j, ContDiffOn ℝ 1 (w j) Ω) →
    (∀ j, ContinuousOn (w j) (closure Ω)) → (∀ j, ∀ x ∈ closure Ω, 0 < w j x) →
    (∀ j, Dockery.Internal.KEY.BCOn Ω (fderiv ℝ (w j))) → (∀ i, ContDiffOn ℝ 1 (f i) Ω) →
    (∀ i, ContinuousOn (f i) (closure Ω)) → (∀ i, Dockery.Internal.KEY.BCOn Ω (fderiv ℝ (f i))) →
    (∀ x ∈ Ω, ∑ i, f i x = θ x) →
    ∀ a b : ℝ, 0 < a → a < b → ∃ ℰ' : ℝ → ℝ, IntervalIntegrable ℰ' volume a b ∧
      (∀ t ∈ Icc a b, Dockery.Proof.cumEntropy Ω w f u t =
        Dockery.Proof.cumEntropy Ω w f u a + ∫ r in a..t, ℰ' r) ∧
      ∀ᵐ t ∂(volume.restrict (Ioo a b)),
        -ℰ' t = ∫ x in Ω, dissipIntegrand d₀ d θ w f (fun j ↦ u j t) x

/-- **An interior Harnack inequality with a constant uniform in time.** For a strong solution of
(1.1) with bounded measurable `m` and nonnegative continuous initial data on a smooth bounded
connected domain, and a compact `K ⊆ Ω`, there is `C` with `uᵢ(t, x) ≤ C uᵢ(t + 1, y)` for all
`i`, `t ≥ 1` and `x, y ∈ K`. (Each `uᵢ ≥ 0` solves the linear equation `∂ₜv = dᵢΔv + c v` with
`c = m − S` bounded uniformly in time by fact 1; compare `Ch01Huska.harnack_meas` of
ReactionDiffusionLib, whose constant depends only on the bounds of the coefficients.) -/
def LinfHarnack : Prop :=
  ∀ {n N : ℕ}, 0 < n → ∀ {Ω : Set (EuclideanSpace ℝ (Fin n))}, IsSmoothConnectedDomain Ω →
    ∀ {m : EuclideanSpace ℝ (Fin n) → ℝ}, AEStronglyMeasurable m (volume.restrict Ω) →
    (∃ K : ℝ, ∀ᵐ x ∂(volume.restrict Ω), |m x| ≤ K) →
    ∀ {d : Fin N → ℝ}, (∀ i, 0 < d i) →
    ∀ {u₀ : Fin N → EuclideanSpace ℝ (Fin n) → ℝ}, (∀ i, ContinuousOn (u₀ i) (closure Ω)) →
    (∀ i, ∀ x ∈ closure Ω, 0 ≤ u₀ i x) →
    ∀ {u : Fin N → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}, Dockery.Linf.IsStrongSolution Ω m d u₀ u →
    ∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K → K ⊆ Ω →
    ∃ C : ℝ, ∀ i, ∀ t : ℝ, 1 ≤ t → ∀ x ∈ K, ∀ y ∈ K, u i t x ≤ C * u i (t + 1) y

end Dockery.Internal.Linf
