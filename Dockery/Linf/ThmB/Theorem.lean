/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.Linf.ThmB.Dissipation
public import Dockery.Linf.ThmC.Theorem
public import Dockery.NestedGroups.Assembly.TheoremAi

/-!
# Theorems B and A(i) for strong solutions, relative to the analytic statements of Theorem C

`thmB_linf_rel` has exactly the binders of the frozen `Dockery.Linf.thmB_linf`, plus the three
propositions of `Dockery.Linf.ThmC.Steps` (fact 3 `LinfCompactness`, the entropy identity a.e. in
time `LinfEnergyIdentity`, the Harnack inequality `LinfHarnack`, proved as
`Dockery.Internal.Linf.harnack_linf`) and the computer step of Lemma 4.3.3 with reserve
`η = 0.282` (`lemma41p 0.282`, certified by `Dockery.Proof.inputP9_eta282_holds`).
`thmA_i_linf_rel` has exactly the binders of the frozen `Dockery.Linf.thmA_i_linf`, plus the same
propositions. No proposition specific to Theorem B is needed: the density estimate
(Corollary 4.6.2) is proved for bounded measurable `m` (`cor362_integrated_linf`).

Proof of the paper ("Proof of Theorem B"): "Under (1.3), Corollary 4.6.2 with `η = 0.282` gives
the hypothesis of Proposition 4.4.1, so (S) holds." In Lean, as `Dockery.Proof.thmB_final` and
`Dockery.Internal.Linf.thmC1d_linf_rel`: rescaling to `min θ = 20/33` (`thmB_linf_rel`), then
`thmB_normalized_linf`: the dissipation inequality at every time `t ≥ 1`
(`dissipation_key_B_linf`), the entropy identity a.e. in time, integrability in time of
`∫_Ω (S − θ)²` and `∫_Ω uᵢ |Dθ|²` (`integrableOn_Ioi_of_primitive_le`), and the limit argument
(`exclusionLimit_of_dissipation_linf`).

Theorem A(i) ("Proof of Theorem A(i)"): if `a ≤ m ≤ b` a.e. with `0 < a`, `4b ≤ 7a`, then
`a ≤ θ ≤ b` on `Ω̄` (`mem_Icc_of_ae_mem_Icc_linf`), so `Θ = 0.56 > log(7/4)` and `M = 2` satisfy
(1.3).

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, revision of 29 December 2026 (bounded measurable `m`), §1.1 Theorems A(i) and B,
  §4.4 (Proposition 4.4.1), §4.6 (Corollary 4.6.2).
-/

public section

namespace Dockery.Internal.Linf

open Set Filter Topology MeasureTheory TauCeti.PDE ReactionDiffusionLib.LamLou
open Dockery.Internal.Port3 Dockery.Proof Dockery.Internal.KEY

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)

/-- **Theorem B for strong solutions, normalized profile** (`20/33 ≤ θ ≤ e^{0.56}·20/33` on
`Ω̄`), relative to fact 3, the entropy identity, the Harnack inequality and Lemma 4.3.3. -/
theorem thmB_normalized_linf (hcomp : LinfCompactness) (henergy : LinfEnergyIdentity)
    (hharnack : LinfHarnack) (h41 : lemma41p 0.282) (hn : 0 < n) {Ω : Set 𝔼}
    (hΩs : IsSmoothConnectedDomain Ω) {m : 𝔼 → ℝ}
    (hm_meas : AEStronglyMeasurable m (volume.restrict Ω))
    (hm_bdd : ∃ K : ℝ, ∀ᵐ x ∂(volume.restrict Ω), |m x| ≤ K)
    (hm_nc : ¬ ∃ c : ℝ, m =ᵐ[volume.restrict Ω] fun _ ↦ c)
    {N : ℕ} (hN : 2 ≤ N) {d : Fin N → ℝ} (hd_pos : ∀ i, 0 < d i) (hd_mono : StrictMono d)
    {u₀ : Fin N → 𝔼 → ℝ} (hu₀_cont : ∀ i, ContinuousOn (u₀ i) (closure Ω))
    (hu₀_nonneg : ∀ i, ∀ x ∈ closure Ω, 0 ≤ u₀ i x) (hu₀_ne : ∀ i, ∃ x ∈ closure Ω, u₀ i x ≠ 0)
    {u : Fin N → ℝ → 𝔼 → ℝ} (hu : Dockery.Linf.IsStrongSolution Ω m d u₀ u)
    {θ : 𝔼 → ℝ} (hθ : IsSteadyLinf Ω m (d ⟨0, by omega⟩) θ)
    (hθpos : ∀ x ∈ closure Ω, 0 < θ x)
    {M Θ : ℝ} (hM : ∀ᵐ x ∂(volume.restrict Ω), m x ≤ M * θ x)
    (hΘ : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, θ x ≤ Real.exp Θ * θ y)
    (h13b : (M - 1) * Θ < 1.128)
    (hnorm : ∀ x ∈ closure Ω, 20 / 33 ≤ θ x ∧ θ x ≤ Real.exp 0.56 * (20 / 33)) :
    Dockery.ExclusionLimit Ω ⟨0, by omega⟩ u θ := by
  have hN0 : 0 < N := by omega
  set i₀ : Fin N := ⟨0, hN0⟩ with hi₀
  set d₀ := d i₀ with hd₀def
  have hd₀ : 0 < d₀ := hd_pos _
  have hΩo : IsOpen Ω := hΩs.isOpen
  have hΩb : Bornology.IsBounded Ω := hΩs.isBounded
  have hcpt : IsCompact (closure Ω) := hΩb.isCompact_closure
  have hθc : ContinuousOn θ (closure Ω) := hθ.1
  obtain ⟨bDθ, -⟩ := hθ.bcOn_fderiv hΩo hcpt
  obtain ⟨-, -, -, -, hθ1, -⟩ := hθ.data hΩo
  obtain ⟨Dθ, hDθc, hDθF, -⟩ := hθ.exists_fderiv_ext hΩo
  have hDθeq : ∀ x ∈ Ω, fderiv ℝ θ x = Dθ x := fun x hx ↦ (hDθF x hx).fderiv
  have hω : ∀ x ∈ closure Ω, 0 ≤ omegaOf θ x ∧ omegaOf θ x ≤ 14 / 25 := fun x hx ↦
    omegaOf_mem (hnorm x hx)
  -- the weights and coefficients of the entropy
  set w := weightW d₀ d θ with hwdef
  set f := coefF d₀ d θ with hfdef
  have hwc : ∀ j, ContinuousOn (w j) (closure Ω) := fun j ↦
    continuousOn_weightW hθc hθpos hω _ d j
  have hw_pos : ∀ j, ∀ x ∈ closure Ω, 0 < w j x := fun j x _ ↦ weightW_pos _ d θ j x
  have hw1 : ∀ j, ContDiffOn ℝ 1 (w j) Ω := fun j ↦
    contDiffOn_weightW hθ1 (fun x hx ↦ hθpos x (subset_closure hx))
      (fun x hx ↦ (hω x (subset_closure hx)).2) d₀ d j
  have hf1 : ∀ i, ContDiffOn ℝ 1 (f i) Ω := fun i ↦
    contDiffOn_coefF hθ1 (fun x hx ↦ hθpos x (subset_closure hx))
      (fun x hx ↦ (hω x (subset_closure hx)).2) hd₀.ne' hd_pos i
  have hfc : ∀ i, ContinuousOn (f i) (closure Ω) := fun i ↦
    continuousOn_coefF hθc hθpos hω hN0 hd_pos i
  have hDw : ∀ j, Dockery.Internal.KEY.BCOn Ω (fderiv ℝ (w j)) := fun j ↦
    Dockery.Internal.KEY.bcOn_fderiv_weightW hΩo hcpt hθc hθ1 hθpos hω bDθ d₀ d j
  have hDf : ∀ i, Dockery.Internal.KEY.BCOn Ω (fderiv ℝ (f i)) := fun i ↦
    Dockery.Internal.KEY.bcOn_fderiv_coefF hΩo hcpt hθc hθ1 hθpos hω bDθ hd₀.ne' hd_pos i
  have hfsum : ∀ x ∈ Ω, ∑ i, f i x = θ x := fun x _ ↦
    Dockery.Internal.KEY.sum_coefF hN0 d₀ d θ x
  -- the entropy identity a.e. in time, and the dissipation inequality at every time `t ≥ 1`
  have hwin := henergy hn hΩs hm_meas hm_bdd hd_pos hu₀_cont hu₀_nonneg
    hu₀_ne hu hd₀ hθ hθpos hw1 hwc hw_pos hDw hf1 hfc hDf hfsum
  obtain ⟨κ, hκ, hkey⟩ := dissipation_key_B_linf h41 hn hΩs hm_meas hm_bdd hN hd_pos hd_mono
    hu₀_cont hu₀_nonneg hu₀_ne hu hθ hθpos hM hΘ h13b hnorm
  -- facts 1 and 2
  obtain ⟨C, hC⟩ := exists_bound_of_isStrongSolution hn hΩs hm_meas hm_bdd hd_pos hu
    hu₀_cont hu₀_nonneg
  have hnn : ∀ i, ∀ t ≥ (0 : ℝ), ∀ x ∈ closure Ω, 0 ≤ u i t x := fun i t ht x hx ↦
    (hC i t ht x hx).1
  have hpos : ∀ j, ∀ t > (0 : ℝ), ∀ x ∈ closure Ω, 0 < u j t x := fun j t ht x hx ↦
    pos_of_isStrongSolution hΩs hm_meas hm_bdd hd_pos hu hu₀_nonneg j (hu₀_ne j) ht hx
  -- the entropy is bounded below on `[1, ∞)`
  obtain ⟨Fb, -, hFb⟩ := exists_bound_family hcpt hfc
  obtain ⟨Wb, hWb0, hWb⟩ := exists_bound_family hcpt hwc
  set C' := max C 0 with hC'
  set K : ℝ := N * (Wb * C') with hK
  have hlow : ∀ t ∈ Ici (1 : ℝ),
      -(N * Fb * |Real.log K| * volume.real Ω) ≤ cumEntropy Ω w f u t := by
    intro t ht
    have ht0 : (0 : ℝ) < t := lt_of_lt_of_le one_pos ht
    have hut0 : ∀ j, ContinuousOn (u j t) (closure Ω) := fun j ↦
      continuousOn_slice_of_continuousOn_prod (G := u j) (hu j).1 (mem_Ici.2 ht0.le)
    have hUpos : ∀ i, ∀ x ∈ closure Ω, 0 < cumMassFn w (fun j ↦ u j t) i x := fun i x hx ↦
      cumMassFn_pos (fun j ↦ hw_pos j x hx) (fun j ↦ hpos j t ht0 x hx) i
    have hint : IntegrableOn (entropyDensity w f (fun j ↦ u j t)) Ω := by
      refine integrableOn_of_continuousOn_closure hΩb ?_
      unfold entropyDensity
      refine (continuousOn_finsetSum _ fun j _ ↦ hut0 j).sub
        (continuousOn_finsetSum _ fun i _ ↦ (hfc i).mul ?_)
      refine ContinuousOn.log ?_ fun x hx ↦ (hUpos i x hx).ne'
      unfold cumMassFn
      exact continuousOn_finsetSum _ fun j _ ↦ (hwc j).mul (hut0 j)
    refine cumEntropy_ge hΩo hint hΩb.measure_lt_top
      (fun j x hx ↦ hnn j t ht0.le x (subset_closure hx))
      (fun i x hx ↦ ⟨(coefF_pos hN0 hd_pos hd_mono (hθpos x (subset_closure hx))
        (hω x (subset_closure hx)) i).le, hFb i x (subset_closure hx)⟩)
      (fun i x hx ↦ ⟨hUpos i x (subset_closure hx), ?_⟩)
    have hxc : x ∈ closure Ω := subset_closure hx
    unfold cumMassFn
    calc ∑ j ∈ Finset.Iic i, w j x * u j t x ≤ ∑ _j ∈ Finset.Iic i, Wb * C' :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul (hWb j x hxc)
            ((hC j t ht0.le x hxc).2.trans (le_max_left _ _)) (hnn j t ht0.le x hxc) hWb0
      _ ≤ ∑ _j : Fin N, Wb * C' :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun _ _ _ ↦ mul_nonneg hWb0 (le_max_right _ _)
      _ = K := by simp [hK]
  -- the two time functions
  have hucont : ∀ j, ContinuousOn (fun q : ℝ × 𝔼 ↦ u j q.1 q.2) (Ioi 0 ×ˢ closure Ω) :=
    fun j ↦ (hu j).1.mono (prod_mono Ioi_subset_Ici_self subset_rfl)
  have hθq : ContinuousOn (fun q : ℝ × 𝔼 ↦ θ q.2) (Ioi 0 ×ˢ closure Ω) :=
    hθc.comp continuous_snd.continuousOn fun _ hq ↦ (mem_prod.1 hq).2
  have hDθq : ContinuousOn (fun q : ℝ × 𝔼 ↦ ‖Dθ q.2‖ ^ 2) (Ioi 0 ×ˢ closure Ω) :=
    ((hDθc.comp continuous_snd.continuousOn fun _ hq ↦ (mem_prod.1 hq).2).norm).pow 2
  set gS : ℝ → ℝ := fun t ↦ ∫ x in Ω, (∑ j, u j t x - θ x) ^ 2 with hgS
  set gP : Fin N → ℝ → ℝ := fun i t ↦ ∫ x in Ω, u i t x * ‖fderiv ℝ θ x‖ ^ 2 with hgP
  have hcI : Ici (1 : ℝ) ⊆ Ioi 0 := fun t ht ↦ lt_of_lt_of_le one_pos ht
  have hgS_cont : ContinuousOn gS (Ici 1) :=
    (continuousOn_setIntegral_of_continuousOn_prod hΩo hΩb isOpen_Ioi
      (G := fun t x ↦ (∑ j, u j t x - θ x) ^ 2)
      (((continuousOn_finsetSum _ fun j _ ↦ hucont j).sub hθq).pow 2)).mono hcI
  have hgP_cont : ∀ i, ContinuousOn (gP i) (Ici 1) := fun i ↦ by
    have : gP i = fun t ↦ ∫ x in Ω, u i t x * ‖Dθ x‖ ^ 2 := funext fun t ↦
      setIntegral_congr_fun hΩo.measurableSet fun x hx ↦ by simp only [hDθeq x hx]
    rw [this]
    exact (continuousOn_setIntegral_of_continuousOn_prod hΩo hΩb isOpen_Ioi
      (G := fun t x ↦ u i t x * ‖Dθ x‖ ^ 2) ((hucont i).mul hDθq)).mono hcI
  have hgS_nonneg : ∀ t ∈ Ici (1 : ℝ), 0 ≤ gS t := fun t _ ↦
    setIntegral_nonneg hΩo.measurableSet fun x _ ↦ sq_nonneg _
  have hgP_nonneg : ∀ i, ∀ t ∈ Ici (1 : ℝ), 0 ≤ gP i t := fun i t ht ↦
    setIntegral_nonneg hΩo.measurableSet fun x hx ↦
      mul_nonneg (hnn i t (zero_le_one.trans ht) x (subset_closure hx)) (sq_nonneg _)
  -- on each window `[1, T]`: the entropy identity and the dissipation inequality, a.e.
  have hwinT : ∀ T, 1 < T → ∃ ℰ' : ℝ → ℝ, IntervalIntegrable ℰ' volume 1 T ∧
      cumEntropy Ω w f u T = cumEntropy Ω w f u 1 + (∫ t in (1 : ℝ)..T, ℰ' t) ∧
      ∀ᵐ t ∂(volume.restrict (Ioo 1 T)),
        κ * (gS t + ∑ i ∈ Finset.univ.erase i₀, gP i t) ≤ -ℰ' t := by
    intro T hT
    obtain ⟨ℰ', hi, he, hae⟩ := hwin 1 T one_pos hT
    refine ⟨ℰ', hi, he T ⟨hT.le, le_rfl⟩, ?_⟩
    filter_upwards [hae, ae_restrict_mem measurableSet_Ioo] with t ht ht1
    rw [ht]
    exact (hkey t (le_of_lt ht1.1)).2
  have hS : IntegrableOn gS (Ioi 1) := by
    refine integrableOn_Ioi_of_primitive_le hκ (fun T hT ↦ ?_) hlow hgS_cont hgS_nonneg
    obtain ⟨ℰ', hi, he, hle⟩ := hwinT T hT
    refine ⟨ℰ', hi, he, ?_⟩
    filter_upwards [hle, ae_restrict_mem measurableSet_Ioo] with t ht ht1
    have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ.erase i₀) ↦
      hgP_nonneg i t (mem_Ici.2 (le_of_lt ht1.1))
    nlinarith
  have hP : ∀ i : Fin N, i ≠ i₀ → IntegrableOn (gP i) (Ioi 1) := fun i hi ↦ by
    refine integrableOn_Ioi_of_primitive_le hκ (fun T hT ↦ ?_) hlow (hgP_cont i)
      (hgP_nonneg i)
    obtain ⟨ℰ', hi', he, hle⟩ := hwinT T hT
    refine ⟨ℰ', hi', he, ?_⟩
    filter_upwards [hle, ae_restrict_mem measurableSet_Ioo] with t ht ht1
    have hmem : i ∈ Finset.univ.erase i₀ := Finset.mem_erase.2 ⟨hi, Finset.mem_univ _⟩
    have := Finset.single_le_sum (fun j _ ↦ hgP_nonneg j t (mem_Ici.2 (le_of_lt ht1.1))) hmem
    nlinarith [hgS_nonneg t (mem_Ici.2 (le_of_lt ht1.1))]
  -- the limit argument
  obtain ⟨x₀, hx₀, hDx₀⟩ := exists_fderiv_ne_zero_linf hΩo hΩs.isConnected.isPreconnected hθ
    hθpos hm_nc
  exact exclusionLimit_of_dissipation_linf hΩo hcpt hN (fun i ↦ (hu i).1) hnn
    ⟨C, fun i t ht x hx ↦ (hC i t ht x hx).2⟩ hθc hDθc hDθeq hx₀ hDx₀
    (hcomp hn hΩs hm_meas hm_bdd hd_pos hu₀_cont hu₀_nonneg hu)
    (hharnack hn hΩs hm_meas hm_bdd hd_pos hu₀_cont hu₀_nonneg hu) hS hP


/-- **Theorem B for strong solutions** (joint paper, §1.1, condition (1.3)), relative to fact 3
(`LinfCompactness`), the entropy identity a.e. in time (`LinfEnergyIdentity`), a Harnack
inequality uniform in time (`LinfHarnack`) and Lemma 4.3.3 with reserve `η = 0.282`: exactly the
binders of the frozen `Dockery.Linf.thmB_linf`. Rescaling by `κ = (33/20) min θ`
(`isStrongSolution_rescale`, `IsSteadyLinf.rescale`, `ae_le_mul_rescale`) reduces to
`thmB_normalized_linf`. -/
theorem thmB_linf_rel (hcomp : LinfCompactness) (henergy : LinfEnergyIdentity)
    (hharnack : LinfHarnack) (h41 : lemma41p 0.282)
    (hn : 0 < n) {Ω : Set (EuclideanSpace ℝ (Fin n))}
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
    Dockery.ExclusionLimit Ω ⟨0, by omega⟩ u θ := by
  have hcpt : IsCompact (closure Ω) := hΩ.isBounded.isCompact_closure
  have hne : (closure Ω).Nonempty := hΩ.nonempty.closure
  obtain ⟨x₀, hx₀, hmin⟩ := hcpt.exists_isMinOn hne hθ.1
  have hθ₀ : 0 < θ x₀ := hθ_pos x₀ hx₀
  have h24a : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, θ x ≤ Real.exp 0.56 * θ y := fun x hx y hy ↦
    (hΘ x hx y hy).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 h13a)
      (hθ_pos y hy).le)
  set κ : ℝ := θ x₀ * (33 / 20) with hκdef
  have hκ : 0 < κ := by positivity
  have hκi : 0 < κ⁻¹ := inv_pos.2 hκ
  have hκθ : κ⁻¹ * θ x₀ = 20 / 33 := by
    rw [hκdef]; field_simp
  obtain ⟨hm_meas', hm_bdd', hm_nc'⟩ := hm_rescale hκ hm_meas hm_bdd hm_nc
  obtain ⟨hd_pos', hd_mono', hu₀_cont', hu₀_nonneg', hu₀_ne', hθ_pos', hΘ'⟩ :=
    initialData_rescale hκ hd_pos hd_mono hu₀_cont hu₀_nonneg hu₀_ne hθ_pos hΘ
  refine exclusionLimit_of_rescale hκ (thmB_normalized_linf hcomp henergy hharnack h41 hn hΩ
    hm_meas' hm_bdd' hm_nc' hN hd_pos' hd_mono' hu₀_cont' hu₀_nonneg' hu₀_ne'
    (isStrongSolution_rescale hκ hu) (IsSteadyLinf.rescale κ hθ) hθ_pos'
    (ae_le_mul_rescale hκ hM) hΘ' h13b fun x hx ↦ ?_)
  have h1 : κ⁻¹ * θ x₀ ≤ κ⁻¹ * θ x := mul_le_mul_of_nonneg_left (hmin hx) hκi.le
  have h2 := mul_le_mul_of_nonneg_left (h24a x hx x₀ hx₀) hκi.le
  constructor
  · linarith
  · rw [← hκθ]; linarith

/-- **Theorem A(i) for strong solutions** (joint paper, §1.1), relative to the same statements
as `thmB_linf_rel`: exactly the binders of the frozen `Dockery.Linf.thmA_i_linf`. From
`a ≤ m ≤ b` a.e., `a ≤ θ ≤ b` on `Ω̄` (`mem_Icc_of_ae_mem_Icc_linf`); with `4b ≤ 7a` and
`7/4 < e^{0.56}`, Theorem B applies with `M = 2` and `Θ = 0.56`. -/
theorem thmA_i_linf_rel (hcomp : LinfCompactness) (henergy : LinfEnergyIdentity)
    (hharnack : LinfHarnack) (h41 : lemma41p 0.282)
    (hn : 0 < n) {Ω : Set (EuclideanSpace ℝ (Fin n))}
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
    Dockery.ExclusionLimit Ω ⟨0, by omega⟩ u θ := by
  have hθab := mem_Icc_of_ae_mem_Icc_linf (greenC1_of_isSmoothConnectedDomain hΩ) hΩ.isOpen
    hΩ.isBounded hθ (hd_pos _) hθ_pos hm_ab
  have he := seven_fourths_lt_exp_056
  refine thmB_linf_rel hcomp henergy hharnack h41 hn hΩ hm_meas hm_bdd hm_nc hN hd_pos hd_mono
    hu₀_cont hu₀_nonneg hu₀_ne hu hθ hθ_pos (M := 2) (Θ := 0.56) ?_ (fun x hx y hy ↦ ?_)
    le_rfl (by norm_num)
  · filter_upwards [hm_ab, ae_restrict_mem hΩ.isOpen.measurableSet] with x hx hxΩ
    have := (hθab x (subset_closure hxΩ)).1
    linarith [hx.2]
  · have h1 := (hθab x hx).2
    have h2 := (hθab y hy).1
    have h3 : 7 / 4 * θ y ≤ Real.exp 0.56 * θ y :=
      mul_le_mul_of_nonneg_right he.le (hθ_pos y hy).le
    linarith

end Dockery.Internal.Linf
