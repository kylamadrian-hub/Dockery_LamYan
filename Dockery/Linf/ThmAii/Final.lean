/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.Linf.ThmAii.Theorem
public import Dockery.Linf.ThmAii.EnergyIdentity
public import Dockery.Linf.Compact.Translates

/-!
# Proof of Theorem A(ii) for strong solutions

`Dockery.Proof.Linf.thmA_ii_linf_final` has exactly the type of the frozen
`Dockery.Linf.thmA_ii_linf`. It applies `Dockery.Internal.Linf.thmA_ii_linf_rel` to
`Dockery.Internal.Linf.linfCompactness_holds` (fact 3) and
`Dockery.Internal.Linf.linfMixtureEnergyIdentity` (the entropy identity of the mixture functional
a.e. in time).
-/

public section

namespace Dockery.Proof.Linf

open Set Filter Topology MeasureTheory TauCeti.PDE ReactionDiffusionLib.LamLou

/-- **Theorem A(ii) for strong solutions**: exactly the binders of the frozen
`Dockery.Linf.thmA_ii_linf`. -/
theorem thmA_ii_linf_final {n : ℕ} (hn : 0 < n) {Ω : Set (EuclideanSpace ℝ (Fin n))}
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
    (hCm : b ≤ 2 * a) (hd209 : d ⟨N - 1, by omega⟩ ≤ 20.9 * d ⟨0, by omega⟩) :
    Dockery.ExclusionLimit Ω ⟨0, by omega⟩ u θ :=
  Dockery.Internal.Linf.thmA_ii_linf_rel Dockery.Internal.Linf.linfCompactness_holds
    Dockery.Internal.Linf.linfMixtureEnergyIdentity hn hΩ hm_meas hm_bdd hm_nc hN hd_pos hd_mono
    hu₀_cont hu₀_nonneg hu₀_ne hu hθ hθ_pos ha hm_ab hCm hd209

end Dockery.Proof.Linf
