/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.Linf.ThmAii.Gaps
import Dockery.Linf.ThmAii.MixSlice
import Dockery.Linf.ThmAii.MixPrimitive
import Dockery.Linf.Slice.EnergyIdentity
import Dockery.Linf.Slice.Strong
import Dockery.Linf.Energy.Solution
import Dockery.Linf.Facts.Positivity

/-!
# The entropy identity of the mixture functional for strong solutions, a.e. in time

This file proves `Dockery.Internal.Linf.LinfMixtureEnergyIdentity` (the statement isolated in
`Dockery/Linf/ThmAii/Gaps.lean`): on every window `[a, b] ⊆ (0, ∞)` the mixture functional
`ℋ = ℋ_μ + ℋ_Ψ` of (4.2.2) along a strong solution is the primitive of
`ℋ'(t) = ∫_Ω ∑ᵢ gᵢ(θ, u(t)) ∂ₜuᵢ(t)`, and `−ℋ'(t) = ∫_Ω mixIntegrand` for a.e. `t ∈ (a, b)`.

The primitive comes from the chain rule `Dockery.Internal.Linf.integral_comp_eq_add_integral`
for the density `Dockery.Internal.Linf.mixDens` (Lipschitz on the box of values of the solution
on the window, positivity from fact 2). For a.e. `t`, the spatial slices of the solution are in
`W^{2,2}(Ω)` with the classical gradient (`Dockery.Internal.Linf.ae_hasW2pWeakDerivs_slice`), the
slices of `∂ₜu` are integrable and the equation holds a.e. in `Ω` (Fubini); the fixed-time
identity `Dockery.Internal.Linf.neg_integral_gTil_mul_eq_linf` then applies.

## Main statements

* `Dockery.Internal.Linf.linfMixtureEnergyIdentity : LinfMixtureEnergyIdentity`.

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, revision of 29 December 2026 (bounded measurable `m`), §4.2, (4.2.2); §4.3,
  Lemma 4.3.1.
-/

public section

namespace Dockery.Internal.Linf

open Set Filter Topology MeasureTheory TauCeti.PDE ReactionDiffusionLib.GilbargTrudinger
open Dockery.Proof

/-- **The entropy identity of the mixture functional for strong solutions, a.e. in time**
(`LinfMixtureEnergyIdentity`). -/
theorem linfMixtureEnergyIdentity : LinfMixtureEnergyIdentity := by
  intro n N hn Ω hΩ m hm_meas hm_bdd d hd u₀ hu₀c hu₀ hne u hu d₀ hd₀ θ hθ hθpos k κ i₀ hk hdk
    mp hmp hβ c₀ a b ha hab
  obtain ⟨hΩs, -⟩ := isSmoothConnectedDomain_iff.1 hΩ
  have hΩo : IsOpen Ω := hΩs.isOpen
  have hΩb : Bornology.IsBounded Ω := hΩs.isBounded
  have hG : GreenC1 Ω := greenC1_of_isSmoothConnectedDomain hΩ
  have hθc : ContinuousOn θ (closure Ω) := hθ.1
  have hpos : ∀ j, ∀ t > (0 : ℝ), ∀ x ∈ closure Ω, 0 < u j t x := fun j t ht x hx ↦
    pos_of_isStrongSolution hΩ hm_meas hm_bdd hd hu hu₀ j (hne j) ht hx
  obtain ⟨ut, hut⟩ := exists_timeDeriv_of_isStrongSolution hΩo hΩb hu ha hab
  have hJ : Icc a b ⊆ Ioi 0 := fun t ht ↦ ha.trans_le ht.1
  have hcont : ∀ j, ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ u j q.1 q.2)
      (Ioi 0 ×ˢ closure Ω) :=
    fun j ↦ (hu j).1.mono (prod_mono Ioi_subset_Ici_self subset_rfl)
  have hpos' : ∀ j, ∀ t ∈ Icc a b, ∀ x ∈ closure Ω, 0 < u j t x := fun j t ht x hx ↦
    hpos j t (hJ ht) x hx
  obtain ⟨δ, C, hδ, hbox⟩ := exists_box_of_pos hΩb hJ hcont hpos'
  have hK : ∀ t ∈ Icc a b, ∀ x ∈ Ω, (fun j ↦ u j t x) ∈ univ.pi fun _ : Fin N ↦ Icc δ C :=
    fun t ht x hx ↦ mem_univ_pi.2 fun j ↦ hbox j t ht x (subset_closure hx)
  have hslc : ∀ t ∈ Icc a b, ∀ j, ContinuousOn (u j t) (closure Ω) := fun t ht j ↦
    continuousOn_slice_of_continuousOn_prod (hcont j) (hJ ht)
  -- the density along the solution, and its time derivative
  have hi : ∀ t ∈ Icc a b,
      IntegrableOn (fun x ↦ mixDens c₀ mp k (θ x) (fun j ↦ u j t x)) Ω := fun t ht ↦
    integrableOn_of_continuousOn_closure hΩb (continuousOn_mixDens (w := fun j ↦ u j t) hk c₀
      hmp hθc hθpos (hslc t ht) fun j x hx ↦ hpos' j t ht x hx)
  have hcoef : ∀ i, ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦
      mixCoef c₀ mp k (θ q.2) (fun j ↦ u j q.1 q.2) i) (Icc a b ×ˢ closure Ω) := fun i ↦
    continuousOn_mixCoef (θ := fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ θ q.2)
      (w := fun j q ↦ u j q.1 q.2) hk c₀ hmp
      (hθc.comp continuousOn_snd fun q hq ↦ (mem_prod.1 hq).2)
      (fun q hq ↦ hθpos q.2 (mem_prod.1 hq).2)
      (fun j ↦ (hcont j).mono (prod_mono hJ subset_rfl))
      (fun j q hq ↦ hpos' j q.1 (mem_prod.1 hq).1 q.2 (mem_prod.1 hq).2) i
  have hD : IntegrableOn (fun X : EuclideanSpace ℝ (Fin n) × ℝ ↦
      mixDens' c₀ mp k (θ X.1) (fun j ↦ u j X.2 X.1) (fun j ↦ ut j X)) (Ω ×ˢ Ioo a b) := by
    have hint := integrable_finsetSum Finset.univ fun i _ ↦ integrableOn_coeff_mul hΩo hΩb
      (c := fun t x ↦ mixCoef c₀ mp k (θ x) (fun j ↦ u j t x) i) (hcoef i) (hut i).1
    refine IntegrableOn.congr_fun hint (fun X _ ↦ ?_) (hΩo.prod isOpen_Ioo).measurableSet
    simp only [mixDens'_apply]
  have hEq := integral_comp_eq_add_integral (Φ := fun x y ↦ mixDens c₀ mp k (θ x) y)
    (Φ' := fun x y ↦ mixDens' c₀ mp k (θ x) y) hΩo hΩb isOpen_Ioi hJ hcont
    (fun j ↦ (hut j).1) (fun j ↦ (hut j).2.1) hK
    (fun x hx y hy ↦ hasFDerivAt_mixDens hk c₀ hmp (hθpos x (subset_closure hx)) fun j ↦
      hδ.trans_le ((show ∀ j, y j ∈ Icc δ C from mem_univ_pi.1 hy) j).1)
    (fun x hx ↦ exists_lipschitzOnWith_mixDens hk c₀ hmp (hθpos x (subset_closure hx)) hδ)
    hi hD
  have hmix : ∀ t ∈ Icc a b, mixEntropy Ω θ c₀ mp k u t =
      ∫ x in Ω, mixDens c₀ mp k (θ x) (fun j ↦ u j t x) := fun t ht ↦
    mixEntropy_eq_integral_mixDens hΩb hθc hθpos hk c₀ hmp (hslc t ht)
      fun j x hx ↦ hpos' j t ht x hx
  refine ⟨fun r ↦ ∫ x in Ω, mixDens' c₀ mp k (θ x) (fun j ↦ u j r x) (fun j ↦ ut j (x, r)),
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).2
      (integrableOn_integral_fderiv (Φ' := fun x y ↦ mixDens' c₀ mp k (θ x) y) hD),
    fun t ht ↦ ?_, ?_⟩
  · rw [hmix t ht, hmix a ⟨le_rfl, hab.le⟩]
    exact hEq t ht
  -- the fixed-time identity for a.e. time
  choose q ux uxx hq hWj heqj using fun j ↦ (hut j).2.2
  choose Du hDuc hDud hDub using exists_gradient_of_isStrongSolution hu
  have hUc : ∀ j, ContinuousOn (fun X : EuclideanSpace ℝ (Fin n) × ℝ ↦ u j X.2 X.1)
      (closure Ω ×ˢ Ioi 0) :=
    fun j ↦ (hu j).2.2.2.1.1
  have hq2 : ∀ j, 2 ≤ q j := fun j ↦ by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith [hq j]
  have hS : ∀ j, ∀ᵐ r ∂(volume.restrict (Ioo a b)), HasW2pWeakDerivs Ω 2 (u j r)
      (fun i x ↦ Du j (x, r) (EuclideanSpace.single i 1)) (fun i k x ↦ uxx j i k (x, r)) :=
    fun j ↦ ae_hasW2pWeakDerivs_slice hΩo hΩb ha (hq2 j) (hWj j) (hUc j) (hDuc j) (hDud j)
  have hutS : ∀ j, ∀ᵐ r ∂(volume.restrict (Ioo a b)),
      IntegrableOn (fun x ↦ ut j (x, r)) Ω := fun j ↦ ae_integrableOn_slice (hut j).1
  have heqS : ∀ j, ∀ᵐ r ∂(volume.restrict (Ioo a b)), ∀ᵐ x ∂(volume.restrict Ω),
      ut j (x, r) = d j * ∑ i, uxx j i i (x, r) + (m x - ∑ l, u l r x) * u j r x := by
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
  have key := neg_integral_gTil_mul_eq_linf hG hΩo hΩb hθ hθpos hk hmp c₀ hdk
    (v := fun j ↦ u j r) (vt := fun j x ↦ ut j (x, r)) (Dv := fun j x ↦ Du j (x, r))
    (D2v := fun j i k x ↦ uxx j i k (x, r))
    (fun j ↦ (hUc j).comp (continuous_id.prodMk continuous_const).continuousOn hmaps)
    (fun j x hx ↦ hpos j r hr0 x hx)
    (fun j ↦ (hDuc j).comp (continuous_id.prodMk continuous_const).continuousOn hmaps)
    (fun j x hx ↦ hDud j (x, r) ⟨hx, hr0⟩) (fun j x hx ↦ hDub j (x, r) ⟨hx, hr0⟩) hSr hutr
    heqr
  beta_reduce
  rw [← key]
  congr 1
  refine setIntegral_congr_fun hΩo.measurableSet fun x _ ↦ ?_
  rw [mixDens'_apply]
  exact Finset.sum_congr rfl fun i _ ↦
    congrArg (· * ut i (x, r)) (mixCoef_eq_gTil c₀ mp k θ (fun j ↦ u j r) x i)

end Dockery.Internal.Linf
