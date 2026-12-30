/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.Linf.ThmB.Theorem
public import Dockery.Linf.Harnack.Interior
public import Dockery.Linf.Compact.Translates
public import Dockery.Linf.Slice.EnergyIdentity
public import Dockery.Certificates.Interval.Eta282.Certificate
public import Dockery.NestedGroups.Composition.ConcreteEta

/-!
# Proofs of Theorems B and A(i) for strong solutions

`Dockery.Proof.Linf.thmB_linf_final` and `Dockery.Proof.Linf.thmA_i_linf_final` have exactly the
types of the frozen `Dockery.Linf.thmB_linf` and `Dockery.Linf.thmA_i_linf`. They apply
`Dockery.Internal.Linf.thmB_linf_rel` and `Dockery.Internal.Linf.thmA_i_linf_rel` to
`Dockery.Internal.Linf.linfCompactness_holds` (fact 3), `Dockery.Internal.Linf.linfEnergyIdentity`
(the entropy identity a.e. in time), `Dockery.Internal.Linf.harnack_linf`, and the certified
Lemma 4.3.3 with reserve `η = 0.282` (`Dockery.Proof.inputP9_eta282_holds`).
-/

public section

namespace Dockery.Proof.Linf

open Set Filter Topology MeasureTheory TauCeti.PDE ReactionDiffusionLib.LamLou

/-- **Theorem B for strong solutions**: exactly the binders of the frozen
`Dockery.Linf.thmB_linf`. -/
theorem thmB_linf_final {n : ℕ} (hn : 0 < n) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothConnectedDomain Ω) {m : EuclideanSpace ℝ (Fin n) → ℝ}
    (hm_meas : AEStronglyMeasurable m (volume.restrict Ω))
    (hm_bdd : ∃ K : ℝ, ∀ᵐ x ∂(volume.restrict Ω), |m x| ≤ K)
    (hm_nc : ¬ ∃ c : ℝ, m =ᵐ[volume.restrict Ω] fun _ ↦ c)
    {N : ℕ} (hN : 2 ≤ N) {d : Fin N → ℝ} (hd_pos : ∀ i, 0 < d i) (hd_mono : StrictMono d)
    {u₀ : Fin N → EuclideanSpace ℝ (Fin n) → ℝ} (hu₀_cont : ∀ i, ContinuousOn (u₀ i) (closure Ω))
    (hu₀_nonneg : ∀ i, ∀ x ∈ closure Ω, 0 ≤ u₀ i x) (hu₀_ne : ∀ i, ∃ x ∈ closure Ω, u₀ i x ≠ 0)
    {u : Fin N → ℝ → EuclideanSpace ℝ (Fin n) → ℝ} (hu : Dockery.Linf.IsStrongSolution Ω m d u₀ u)
    {θ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hθ : IsObliqueStrongSolution Ω (fun _ ↦ d ⟨0, by omega⟩ • (1 : Matrix (Fin n) (Fin n) ℝ))
      (fun _ ↦ 0) (fun x ↦ m x - θ x) (fun x ↦ -inwardUnitNormal Ω x) (fun _ ↦ 0) θ (fun _ ↦ 0))
    (hθ_pos : ∀ x ∈ closure Ω, 0 < θ x)
    {M Θ : ℝ} (hM : ∀ᵐ x ∂(volume.restrict Ω), m x ≤ M * θ x)
    (hΘ : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, θ x ≤ Real.exp Θ * θ y)
    (h13a : Θ ≤ 0.56) (h13b : (M - 1) * Θ < 1.128) :
    Dockery.ExclusionLimit Ω ⟨0, by omega⟩ u θ :=
  Dockery.Internal.Linf.thmB_linf_rel Dockery.Internal.Linf.linfCompactness_holds
    Dockery.Internal.Linf.linfEnergyIdentity Dockery.Internal.Linf.harnack_linf
    (Dockery.Internal.Port3.lemma41p_eta282_iff.2 inputP9_eta282_holds) hn hΩ hm_meas hm_bdd
    hm_nc hN hd_pos hd_mono hu₀_cont hu₀_nonneg hu₀_ne hu hθ hθ_pos hM hΘ h13a h13b

/-- **Theorem A(i) for strong solutions**: exactly the binders of the frozen
`Dockery.Linf.thmA_i_linf`. -/
theorem thmA_i_linf_final {n : ℕ} (hn : 0 < n) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothConnectedDomain Ω) {m : EuclideanSpace ℝ (Fin n) → ℝ}
    (hm_meas : AEStronglyMeasurable m (volume.restrict Ω))
    (hm_bdd : ∃ K : ℝ, ∀ᵐ x ∂(volume.restrict Ω), |m x| ≤ K)
    (hm_nc : ¬ ∃ c : ℝ, m =ᵐ[volume.restrict Ω] fun _ ↦ c)
    {N : ℕ} (hN : 2 ≤ N) {d : Fin N → ℝ} (hd_pos : ∀ i, 0 < d i) (hd_mono : StrictMono d)
    {u₀ : Fin N → EuclideanSpace ℝ (Fin n) → ℝ} (hu₀_cont : ∀ i, ContinuousOn (u₀ i) (closure Ω))
    (hu₀_nonneg : ∀ i, ∀ x ∈ closure Ω, 0 ≤ u₀ i x) (hu₀_ne : ∀ i, ∃ x ∈ closure Ω, u₀ i x ≠ 0)
    {u : Fin N → ℝ → EuclideanSpace ℝ (Fin n) → ℝ} (hu : Dockery.Linf.IsStrongSolution Ω m d u₀ u)
    {θ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hθ : IsObliqueStrongSolution Ω (fun _ ↦ d ⟨0, by omega⟩ • (1 : Matrix (Fin n) (Fin n) ℝ))
      (fun _ ↦ 0) (fun x ↦ m x - θ x) (fun x ↦ -inwardUnitNormal Ω x) (fun _ ↦ 0) θ (fun _ ↦ 0))
    (hθ_pos : ∀ x ∈ closure Ω, 0 < θ x)
    {a b : ℝ} (ha : 0 < a) (hm_ab : ∀ᵐ x ∂(volume.restrict Ω), a ≤ m x ∧ m x ≤ b)
    (hCm : 4 * b ≤ 7 * a) :
    Dockery.ExclusionLimit Ω ⟨0, by omega⟩ u θ :=
  Dockery.Internal.Linf.thmA_i_linf_rel Dockery.Internal.Linf.linfCompactness_holds
    Dockery.Internal.Linf.linfEnergyIdentity Dockery.Internal.Linf.harnack_linf
    (Dockery.Internal.Port3.lemma41p_eta282_iff.2 inputP9_eta282_holds) hn hΩ hm_meas hm_bdd
    hm_nc hN hd_pos hd_mono hu₀_cont hu₀_nonneg hu₀_ne hu hθ hθ_pos ha hm_ab hCm

end Dockery.Proof.Linf
