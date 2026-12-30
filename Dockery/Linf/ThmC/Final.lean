/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.Linf.ThmC.Theorem
public import Dockery.Linf.Compact.Translates
public import Dockery.Linf.Slice.EnergyIdentity
public import Dockery.Linf.Harnack.Interior
public import Dockery.Certificates.Interval.Eta282.Certificate
public import Dockery.NestedGroups.Composition.ConcreteEta

/-!
# Proof of Theorem C for strong solutions

`Dockery.Proof.Linf.thmC1d_linf_final` has exactly the type of the frozen
`Dockery.Linf.thmC1d_linf`. It applies `Dockery.Internal.Linf.thmC1d_linf_rel` to the three
analytic statements of `Dockery.Linf.ThmC.Steps`, all proved:
* `Dockery.Internal.Linf.linfCompactness_holds` (fact 3, compactness of time translates);
* `Dockery.Internal.Linf.linfEnergyIdentity` (the entropy identity a.e. in time);
* `Dockery.Internal.Linf.harnack_linf` (a Harnack inequality with a constant uniform in time).
Lemma 4.3.3 with reserve `η = 0.282` is the certified `Dockery.Proof.inputP9_eta282_holds`.
-/

public section

namespace Dockery.Proof.Linf

open Set Filter Topology MeasureTheory TauCeti.PDE ReactionDiffusionLib.LamLou

/-- **Theorem C (one space dimension) for strong solutions** (joint paper, §1.1): exactly the
binders of the frozen `Dockery.Linf.thmC1d_linf`. -/
theorem thmC1d_linf_final {Ω : Set (EuclideanSpace ℝ (Fin 1))} {a b : ℝ} (hab : a < b)
    (hΩ : Ω = {x | a < x 0 ∧ x 0 < b}) {m : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hm_meas : AEStronglyMeasurable m (volume.restrict Ω))
    (hm_bdd : ∃ K : ℝ, ∀ᵐ x ∂(volume.restrict Ω), |m x| ≤ K)
    (hm_nc : ¬ ∃ c : ℝ, m =ᵐ[volume.restrict Ω] fun _ ↦ c)
    {N : ℕ} (hN : 2 ≤ N) {d : Fin N → ℝ} (hd_pos : ∀ i, 0 < d i) (hd_mono : StrictMono d)
    {u₀ : Fin N → EuclideanSpace ℝ (Fin 1) → ℝ} (hu₀_cont : ∀ i, ContinuousOn (u₀ i) (closure Ω))
    (hu₀_nonneg : ∀ i, ∀ x ∈ closure Ω, 0 ≤ u₀ i x) (hu₀_ne : ∀ i, ∃ x ∈ closure Ω, u₀ i x ≠ 0)
    {u : Fin N → ℝ → EuclideanSpace ℝ (Fin 1) → ℝ} (hu : Dockery.Linf.IsStrongSolution Ω m d u₀ u)
    {θ : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hθ : IsObliqueStrongSolution Ω (fun _ ↦ d ⟨0, by omega⟩ • (1 : Matrix (Fin 1) (Fin 1) ℝ))
      (fun _ ↦ 0) (fun x ↦ m x - θ x) (fun x ↦ -inwardUnitNormal Ω x) (fun _ ↦ 0) θ (fun _ ↦ 0))
    (hθ_pos : ∀ x ∈ closure Ω, 0 < θ x)
    (hm_nonneg : ∀ᵐ x ∂(volume.restrict Ω), 0 ≤ m x)
    (hC : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, θ x ≤ Real.exp 0.56 * θ y) :
    Dockery.ExclusionLimit Ω ⟨0, by omega⟩ u θ :=
  Dockery.Internal.Linf.thmC1d_linf_rel Dockery.Internal.Linf.linfCompactness_holds
    Dockery.Internal.Linf.linfEnergyIdentity Dockery.Internal.Linf.harnack_linf
    (Dockery.Internal.Port3.lemma41p_eta282_iff.2 inputP9_eta282_holds) hab hΩ hm_meas hm_bdd
    hm_nc hN hd_pos hd_mono hu₀_cont hu₀_nonneg hu₀_ne hu hθ hθ_pos hm_nonneg hC

end Dockery.Proof.Linf
