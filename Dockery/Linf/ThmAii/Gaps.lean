/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.Frozen.Linf.Defs.IsStrongSolution
public import Dockery.Linf.Hyp.SteadyState
public import Dockery.Mixture.Entropy.Functional
public import Dockery.Mixture.Dissipation.Integrand
public import Dockery.Mixture.RateQ

/-!
# The entropy identity of the mixture functional, a.e. in time

The proof of the `_linf` Theorem A(ii) (`Dockery.Linf.thmA_ii_linf`) follows the classical proof
(`Dockery.Proof.thmA_ii_final`, §4 of the joint paper). The analytic step that differs for
strong solutions is isolated here, in the form of `Dockery.Internal.Linf.LinfEnergyIdentity`
(Theorems B and C): on every window `[a, b] ⊆ (0, ∞)` the mixture functional
`ℋ = ℋ_μ + ℋ_Ψ` of (4.2.2) is the primitive of an integrable `ℋ'`, and for a.e. `t ∈ (a, b)`,
`−ℋ'(t)` is the integral of the integrand obtained after the integrations by parts of Lemma 4.3.1
(`mixIntegrand`; it involves first derivatives only; compare
`Dockery.Internal.MIX.neg_deriv_entropy_eqQ`).

## Main definitions

* `Dockery.Internal.Linf.mixEntropy`, `Dockery.Internal.Linf.mixIntegrand`.
* `Dockery.Internal.Linf.LinfMixtureEnergyIdentity`.

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, revision of 29 December 2026 (bounded measurable `m`), §4.2, (4.2.2); §4.3,
  Lemma 4.3.1.
-/

@[expose] public section

namespace Dockery.Internal.Linf

open Set Filter Topology MeasureTheory TauCeti.PDE ReactionDiffusionLib.LamLou
open scoped Gradient RealInnerProductSpace

/-- **The mixture functional** `ℋ = ℋ_μ + ℋ_Ψ` of (4.2.2):
`ℋ(t) = ∫_Ω c₀m₊θ(ρ − 1 − log ρ) + ∫_Ω θ² Ψ(θ/m₊, u/θ)`, `ρ = ∑ᵢ uᵢ/θ`. -/
noncomputable def mixEntropy {n N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (θ : EuclideanSpace ℝ (Fin n) → ℝ) (c₀ mp : ℝ) (k : Fin N → ℝ)
    (u : Fin N → ℝ → EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ) : ℝ :=
  Dockery.Proof.entropyMu Ω θ c₀ mp u t + Dockery.Proof.entropyPsi Ω θ mp k u t

/-- **The dissipation integrand of the mixture functional** after the integrations by parts of
Lemma 4.3.1, at a fixed time with densities `v`:
`c₀m₊θ²(ρ − 1)² + d₀(∑ᵢ (1 + kᵢ) ∇(θGᵢ)·∇vᵢ − c₀m₊ ∇(ρ − 1)·∇θ)`, `ρ = ∑ᵢ vᵢ/θ`,
`θGᵢ = c₀m₊(1 − 1/ρ) + θΨᵢ` (`Dockery.Proof.gTil`). It involves first derivatives of `v`
only. -/
noncomputable def mixIntegrand {n N : ℕ} (c₀ mp d₀ : ℝ) (k : Fin N → ℝ)
    (θ : EuclideanSpace ℝ (Fin n) → ℝ) (v : Fin N → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  c₀ * mp * (θ x ^ 2 * (Dockery.Proof.rhoMap θ v x - 1) ^ 2) +
    d₀ * (∑ i, (1 + k i) * ⟪∇ (Dockery.Proof.gTil (c₀ * mp) mp k θ v i) x, ∇ (v i) x⟫ -
      c₀ * mp * ⟪∇ (fun y ↦ Dockery.Proof.rhoMap θ v y - 1) x, ∇ θ x⟫)

/-- **The entropy identity of the mixture functional for strong solutions, a.e. in time.** For a
strong solution of (1.1) with bounded measurable `m` and nonnegative, nonzero continuous initial
data, a positive solution `θ` of (1.2) with diffusion rate `d₀ > 0` (hypothesis (H5)), rates `k`
as in §4 (`RateDataQ`) with `dᵢ = d₀(1 + kᵢ)`, `m₊ > 0` with `θ/m₊ ∈ [1/2, 1]` on `Ω̄`, and any
`c₀`: on every window `[a, b]`, `0 < a < b`, the functional `ℋ` is the primitive of an integrable
`ℋ'`, and `−ℋ'(t) = ∫_Ω mixIntegrand` for a.e. `t ∈ (a, b)`. -/
def LinfMixtureEnergyIdentity : Prop :=
  ∀ {n N : ℕ}, 0 < n → ∀ {Ω : Set (EuclideanSpace ℝ (Fin n))}, IsSmoothConnectedDomain Ω →
    ∀ {m : EuclideanSpace ℝ (Fin n) → ℝ}, AEStronglyMeasurable m (volume.restrict Ω) →
    (∃ K : ℝ, ∀ᵐ x ∂(volume.restrict Ω), |m x| ≤ K) →
    ∀ {d : Fin N → ℝ}, (∀ i, 0 < d i) →
    ∀ {u₀ : Fin N → EuclideanSpace ℝ (Fin n) → ℝ}, (∀ i, ContinuousOn (u₀ i) (closure Ω)) →
    (∀ i, ∀ x ∈ closure Ω, 0 ≤ u₀ i x) → (∀ i, ∃ x ∈ closure Ω, u₀ i x ≠ 0) →
    ∀ {u : Fin N → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}, Dockery.Linf.IsStrongSolution Ω m d u₀ u →
    ∀ {d₀ : ℝ}, 0 < d₀ → ∀ {θ : EuclideanSpace ℝ (Fin n) → ℝ}, IsSteadyLinf Ω m d₀ θ →
    (∀ x ∈ closure Ω, 0 < θ x) →
    ∀ {k : Fin N → ℝ} {κ : ℝ} {i₀ : Fin N}, Dockery.Internal.MIX.RateDataQ k κ i₀ →
    (∀ i, d i = d₀ * (1 + k i)) →
    ∀ {mp : ℝ}, 0 < mp → (∀ x ∈ closure Ω, 1 / 2 ≤ θ x / mp ∧ θ x / mp ≤ 1) → ∀ c₀ : ℝ,
    ∀ a b : ℝ, 0 < a → a < b → ∃ ℋ' : ℝ → ℝ, IntervalIntegrable ℋ' volume a b ∧
      (∀ t ∈ Icc a b, mixEntropy Ω θ c₀ mp k u t =
        mixEntropy Ω θ c₀ mp k u a + ∫ r in a..t, ℋ' r) ∧
      ∀ᵐ t ∂(volume.restrict (Ioo a b)),
        -ℋ' t = ∫ x in Ω, mixIntegrand c₀ mp d₀ k θ (fun j ↦ u j t) x

end Dockery.Internal.Linf
