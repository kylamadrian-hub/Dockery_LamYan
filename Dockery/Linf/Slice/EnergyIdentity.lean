/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.Linf.ThmC.Steps
import Dockery.Linf.Slice.Identity
import Dockery.Linf.Slice.Strong
import Dockery.Linf.Energy.Solution
import Dockery.Linf.Facts.Positivity

/-!
# The entropy identity for strong solutions, a.e. in time

This file proves `Dockery.Internal.Linf.LinfEnergyIdentity` (the statement isolated in
`Dockery/Linf/ThmC/Steps.lean`): on every window `[a, b] ⊆ (0, ∞)` the entropy
`ℰ(t) = ∫_Ω (S − ∑ᵢ fᵢ log Uᵢ)` of a strong solution is the primitive of
`ℰ'(t) = ∫_Ω entropyRate(u(t), ∂ₜu(t))`, and `−ℰ'(t) = ∫_Ω dissipIntegrand` for a.e. `t ∈ (a, b)`.

The primitive is `Dockery.Internal.Linf.exists_cumEntropy_eq_add_integral` (positivity from
fact 2). For a.e. `t`, the spatial slices of the solution are in `W^{2,2}(Ω)` with the classical
gradient (`Dockery.Internal.Linf.ae_hasW2pWeakDerivs_slice`), the slices of `∂ₜu` are integrable
and the equation holds a.e. in `Ω` (Fubini); the fixed-time identity
`Dockery.Internal.Linf.neg_integral_entropyRate_eq_linf` then applies.

## Main statements

* `Dockery.Internal.Linf.linfEnergyIdentity : LinfEnergyIdentity`.

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, revision of 29 December 2026 (bounded measurable `m`), §4.2, (4.10).
-/

public section

namespace Dockery.Internal.Linf

open Set Filter Topology MeasureTheory TauCeti.PDE ReactionDiffusionLib.GilbargTrudinger
open Dockery.Proof

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)

/-- The operator `∑ᵢₖ (d I)ᵢₖ Aᵢₖ` is `d ∑ᵢ Aᵢᵢ`. -/
theorem sum_smul_one_mul (d : ℝ) (A : Fin n → Fin n → ℝ) :
    ∑ i, ∑ k, (d • (1 : Matrix (Fin n) (Fin n) ℝ)) i k * A i k = d * ∑ i, A i i := by
  simp [Matrix.one_apply, Finset.mul_sum]

/-- A property a.e. on a cylinder holds, for a.e. time, a.e. on the spatial slice. -/
theorem ae_ae_of_ae_cylinder {Ω : Set 𝔼} {I : Set ℝ} {p : 𝔼 × ℝ → Prop}
    (h : ∀ᵐ X ∂(volume.restrict (Ω ×ˢ I)), p X) :
    ∀ᵐ r ∂(volume.restrict I), ∀ᵐ x ∂(volume.restrict Ω), p (x, r) := by
  rw [volume_restrict_prod] at h
  have h' := (Measure.measurePreserving_swap (μ := volume.restrict I)
    (ν := volume.restrict Ω)).quasiMeasurePreserving.ae h
  exact Measure.ae_ae_of_ae_prod h'

/-- **The entropy identity for strong solutions, a.e. in time** (`LinfEnergyIdentity`). -/
theorem linfEnergyIdentity : LinfEnergyIdentity := by
  intro n N hn Ω hΩ m hm_meas hm_bdd d hd u₀ hu₀c hu₀ hne u hu d₀ hd₀ θ hθ hθpos w f hw1 hwc
    hwpos hDw hf1 hfc hDf hfsum a b ha hab
  obtain ⟨hΩs, -⟩ := isSmoothConnectedDomain_iff.1 hΩ
  have hΩo : IsOpen Ω := hΩs.isOpen
  have hΩb : Bornology.IsBounded Ω := hΩs.isBounded
  have hfin : IsFiniteMeasure (volume.restrict (Ω ×ˢ Ioo a b)) := by
    rw [volume_restrict_prod]
    have : IsFiniteMeasure (volume.restrict Ω) :=
      isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
    infer_instance
  have hG : GreenC1 Ω := greenC1_of_isSmoothConnectedDomain hΩ
  have hpos : ∀ j, ∀ t > (0 : ℝ), ∀ x ∈ closure Ω, 0 < u j t x := fun j t ht x hx ↦
    pos_of_isStrongSolution hΩ hm_meas hm_bdd hd hu hu₀ j (hne j) ht hx
  obtain ⟨ut, hW, hRi, hEq⟩ := exists_cumEntropy_eq_add_integral hΩo hΩb hu hpos hwc
    (fun j x hx ↦ hwpos j x hx) hfc ha hab
  refine ⟨fun r ↦ ∫ x in Ω, entropyRate w f (fun j ↦ u j r) (fun j x ↦ ut j (x, r)) x,
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).2 hRi, hEq, ?_⟩
  choose q ux uxx hq hWj heqj using hW
  choose Du hDuc hDud hDub using exists_gradient_of_isStrongSolution hu
  have hUc : ∀ j, ContinuousOn (fun X : EuclideanSpace ℝ (Fin n) × ℝ ↦ u j X.2 X.1)
      (closure Ω ×ˢ Ioi 0) :=
    fun j ↦ (hu j).2.2.2.1.1
  have hq2 : ∀ j, 2 ≤ q j := fun j ↦ by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith [hq j]
  have hq1 : ∀ j, (1 : ENNReal) ≤ ENNReal.ofReal (q j) := fun j ↦ by
    rw [ENNReal.one_le_ofReal]; linarith [hq2 j]
  -- slices in `W^{2,2}`
  have hS : ∀ j, ∀ᵐ r ∂(volume.restrict (Ioo a b)), HasW2pWeakDerivs Ω 2 (u j r)
      (fun i x ↦ Du j (x, r) (EuclideanSpace.single i 1)) (fun i k x ↦ uxx j i k (x, r)) :=
    fun j ↦ ae_hasW2pWeakDerivs_slice hΩo hΩb ha (hq2 j) (hWj j) (hUc j) (hDuc j) (hDud j)
  -- slices of `∂ₜu`
  have hutI : ∀ j, IntegrableOn (ut j) (Ω ×ˢ Ioo a b) := fun j ↦ by
    have h : Integrable (fun x ↦ ut j x) (volume.restrict (Ω ×ˢ Ioo a b)) := by
      simpa using ((hWj j).2.2.2.1.integrable (hq1 j)).re
    exact h
  have hutS : ∀ j, ∀ᵐ r ∂(volume.restrict (Ioo a b)),
      IntegrableOn (fun x ↦ ut j (x, r)) Ω := fun j ↦ ae_integrableOn_slice (hutI j)
  -- the equation on slices
  have heqS : ∀ j, ∀ᵐ r ∂(volume.restrict (Ioo a b)), ∀ᵐ x ∂(volume.restrict Ω),
      ut j (x, r) = d j * ∑ i, uxx j i i (x, r) + (m x - ∑ k, u k r x) * u j r x := by
    intro j
    filter_upwards [ae_ae_of_ae_cylinder (heqj j)] with r hr
    filter_upwards [hr] with x hx
    rw [sum_smul_one_mul] at hx
    simp only [PiLp.zero_apply, zero_mul, Finset.sum_const_zero, sub_zero] at hx
    linarith
  filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_all_iff.2 hS, ae_all_iff.2 hutS,
    ae_all_iff.2 heqS] with r hr hSr hutr heqr
  have hr0 : 0 < r := ha.trans hr.1
  have hmaps : MapsTo (fun x : EuclideanSpace ℝ (Fin n) ↦ (x, r)) (closure Ω)
      (closure Ω ×ˢ Ioi 0) :=
    fun x hx ↦ ⟨hx, hr0⟩
  have key := neg_integral_entropyRate_eq_linf hG hΩo hΩb hθ hθpos (d := d)
    (v := fun j ↦ u j r) (vt := fun j x ↦ ut j (x, r)) (Dv := fun j x ↦ Du j (x, r))
    (D2v := fun j i k x ↦ uxx j i k (x, r))
    (fun j ↦ (hUc j).comp (continuous_id.prodMk continuous_const).continuousOn hmaps)
    (fun j x hx ↦ hpos j r hr0 x hx)
    (fun j ↦ (hDuc j).comp (continuous_id.prodMk continuous_const).continuousOn hmaps)
    (fun j x hx ↦ hDud j (x, r) ⟨hx, hr0⟩) (fun j x hx ↦ hDub j (x, r) ⟨hx, hr0⟩) hSr hutr
    heqr hw1 hwc hwpos hDw hf1 hfc hDf hfsum
  exact key

end Dockery.Internal.Linf
