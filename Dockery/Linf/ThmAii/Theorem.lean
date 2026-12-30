/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.Linf.ThmAii.Dissipation
public import Dockery.Linf.ThmAii.LaSalle
public import Dockery.Linf.ThmB.Theorem
public import Dockery.Linf.Harnack.Interior
public import Dockery.Work.MIX.ThmAii

/-!
# Theorem A(ii) for strong solutions, relative to fact 3 and the mixture entropy identity

`thmA_ii_linf_rel` has exactly the binders of the frozen `Dockery.Linf.thmA_ii_linf`, plus two
propositions: fact 3 (`LinfCompactness`, shared with Theorems B and C) and the entropy identity of
the mixture functional a.e. in time (`LinfMixtureEnergyIdentity`). The Harnack inequality is
`Dockery.Internal.Linf.harnack_linf`; the Bernstein certificate of Lemma 4.6.1 enters through
`Dockery.Internal.MIX.corrHyp_pCB` and the regularity of `Ψ` through
`Dockery.Internal.EIN.inputE1_holds`, both unchanged.

Proof (as `Dockery.Proof.thmA_ii_final`, §4.7): with `m₊ = b`, `a ≤ θ ≤ b` on `Ω̄`
(`mem_Icc_of_ae_mem_Icc_linf`) and `b ≤ 2a` give `β = θ/m₊ ∈ [1/2, 1]` and `m/θ ≤ 1/β` a.e.; the
rates `kᵢ = dᵢ/d₁ − 1 ∈ [0, 19.9]` (`d_N ≤ 20.9 d₁`). At every time `t ≥ 1` the dissipation is
bounded below by `κ(∫_Ω (S − θ)² + ∑_{i ≠ 1} ∫_Ω uᵢ² |∇θ|²)` (`dissipation_mix_fixed_linf`);
with the entropy identity on windows and `ℋ ≥ 0`, both terms are integrable in time
(`integrableOn_Ioi_of_primitive_le`), and the limit argument
(`exclusionLimit_of_dissipation_sq_linf`) gives (S).

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, revision of 29 December 2026 (bounded measurable `m`), §1.1 Theorem A(ii), §4.7.
-/

public section

namespace Dockery.Internal.Linf

open Set Filter Topology MeasureTheory TauCeti.PDE ReactionDiffusionLib.LamLou
open Dockery.Proof Dockery.Internal.MIX

set_option maxHeartbeats 800000 in
-- A long assembly in one declaration (as `Dockery.Proof.thmA_ii_final`).
/-- **Theorem A(ii) for strong solutions** (joint paper, §1.1), relative to fact 3
(`LinfCompactness`) and the entropy identity of the mixture functional a.e. in time
(`LinfMixtureEnergyIdentity`): exactly the binders of the frozen `Dockery.Linf.thmA_ii_linf`. -/
theorem thmA_ii_linf_rel (hcomp : LinfCompactness) (hmix : LinfMixtureEnergyIdentity)
    {n : ℕ} (hn : 0 < n) {Ω : Set (EuclideanSpace ℝ (Fin n))}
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
    Dockery.ExclusionLimit Ω ⟨0, by omega⟩ u θ := by
  classical
  have hN0 : 0 < N := by omega
  set i₀ : Fin N := ⟨0, hN0⟩ with hi₀
  have hθs : IsSteadyLinf Ω m (d i₀) θ := hθ
  have hΩo : IsOpen Ω := hΩ.isOpen
  have hΩb : Bornology.IsBounded Ω := hΩ.isBounded
  have hcpt : IsCompact (closure Ω) := hΩb.isCompact_closure
  have hθc : ContinuousOn θ (closure Ω) := hθs.1
  -- `a ≤ θ ≤ b`, `m₊ = b`
  have hθab := mem_Icc_of_ae_mem_Icc_linf (greenC1_of_isSmoothConnectedDomain hΩ) hΩo hΩb hθs
    (hd_pos _) hθ_pos hm_ab
  obtain ⟨y₀, hy₀⟩ := hΩ.nonempty
  have hab : a ≤ b := (hθab y₀ (subset_closure hy₀)).1.trans (hθab y₀ (subset_closure hy₀)).2
  have hb : 0 < b := ha.trans_le hab
  have hβ : ∀ x ∈ closure Ω, 1 / 2 ≤ θ x / b ∧ θ x / b ≤ 1 := fun x hx ↦ by
    have h1 := hθab x hx
    constructor
    · rw [le_div_iff₀ hb]; linarith [h1.1]
    · rw [div_le_one hb]; exact h1.2
  have hr : ∀ᵐ x ∂(volume.restrict Ω), m x / θ x ≤ 1 / (θ x / b) := by
    filter_upwards [hm_ab, ae_restrict_mem hΩo.measurableSet] with x hx hxΩ
    have hθx := hθ_pos x (subset_closure hxΩ)
    rw [one_div_div]
    exact div_le_div_of_nonneg_right hx.2 hθx.le
  -- the rates
  set k : Fin N → ℝ := rateK hN0 d with hkdef
  set i₁ : Fin N := ⟨1, by omega⟩ with hi₁
  have hi₁₀ : i₁ ≠ i₀ := by simp [hi₁, hi₀, Fin.ext_iff]
  have hk : RateDataQ k (k i₁) i₀ :=
    { zero := rateK_zero hN0 (hd_pos _)
      pos := fun i hi ↦ rateK_pos hN0 (hd_pos _) hd_mono hi
      le := rateK_le_q hN0 (hd_pos _) hd_mono hd209
      kappa_pos := rateK_pos hN0 (hd_pos _) hd_mono hi₁₀
      kappa_le := fun i hi ↦ by
        have h1 : i₁ ≤ i := by
          rw [Fin.le_def]
          have : i.val ≠ 0 := fun h ↦ hi (Fin.ext h)
          simp only [hi₁]; omega
        have := hd_mono.monotone h1
        simp only [hkdef, rateK]
        have := div_le_div_of_nonneg_right this (hd_pos i₀).le
        linarith
      two := ⟨i₁, hi₁₀⟩ }
  have hdd : ∀ i, d i = d i₀ * (1 + k i) := fun i ↦ by
    have h0 := (hd_pos ⟨0, hN0⟩).ne'
    change d i = d ⟨0, hN0⟩ * (1 + (d i / d ⟨0, hN0⟩ - 1))
    field_simp
    ring
  -- facts 1 and 2
  obtain ⟨C, hC⟩ := exists_bound_of_isStrongSolution hn hΩ hm_meas hm_bdd hd_pos hu
    hu₀_cont hu₀_nonneg
  have hnn : ∀ i, ∀ t ≥ (0 : ℝ), ∀ x ∈ closure Ω, 0 ≤ u i t x := fun i t ht x hx ↦
    (hC i t ht x hx).1
  have hpos : ∀ j, ∀ t > (0 : ℝ), ∀ x ∈ closure Ω, 0 < u j t x := fun j t ht x hx ↦
    pos_of_isStrongSolution hΩ hm_meas hm_bdd hd_pos hu hu₀_nonneg j (hu₀_ne j) ht hx
  set C' := max C 0 with hC'
  -- the dissipation at every time `t ≥ 1`
  obtain ⟨κ, hκ, hfix⟩ := dissipation_mix_fixed_linf Dockery.Internal.EIN.inputE1_holds
    corrHyp_pCB hk hΩ (hd_pos i₀) hθs hθ_pos hb hβ hr (Cw := C') (le_max_right _ _)
  choose Du hDuc hDu using fun j ↦ ((hu j).2.2.2.1).2
  have hkey : ∀ t ≥ (1 : ℝ), κ * ((∫ x in Ω, (∑ j, u j t x - θ x) ^ 2) +
      ∑ i ∈ Finset.univ.erase i₀, ∫ x in Ω, u i t x ^ 2 * ‖fderiv ℝ θ x‖ ^ 2) ≤
      ∫ x in Ω, mixIntegrand Internal.ALG6.cZero b (d i₀) k θ (fun j ↦ u j t) x := by
    intro t ht
    have ht0 : (0 : ℝ) < t := lt_of_lt_of_le one_pos ht
    have hvD : ∀ j, ∀ x ∈ Ω, HasFDerivAt (u j t) (Du j (x, t)) x := fun j x hx ↦
      (hDu j).1 (x, t) ⟨hx, ht0⟩
    have hc : ∀ j, ContinuousOn (fun x ↦ Du j (x, t)) (closure Ω) := fun j ↦
      (hDuc j).comp
        (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin n) ↦ (x, t)).continuousOn
        fun x hx ↦ ⟨hx, ht0⟩
    refine (hfix (fun j ↦ u j t)
      (fun j ↦ contDiffOn_one_of_hasFDerivAt_of_isOpen hΩo (hvD j) ((hc j).mono subset_closure))
      (fun j ↦ continuousOn_slice_of_continuousOn_prod (G := u j) (hu j).1 (mem_Ici.2 ht0.le))
      (fun j x hx ↦ hpos j t ht0 x hx) (fun j ↦ ?_)
      (fun j x hx ↦ (hC j t ht0.le x hx).2.trans (le_max_left _ _))).2
    obtain ⟨B, hB⟩ := hcpt.exists_bound_of_continuousOn (hc j)
    exact ⟨B, fun x hx ↦ by rw [(hvD j x hx).fderiv]; exact hB x (subset_closure hx)⟩
  -- the entropy identity on windows
  have hwin := hmix hn hΩ hm_meas hm_bdd hd_pos hu₀_cont hu₀_nonneg hu₀_ne hu (hd_pos i₀) hθs
    hθ_pos hk hdd hb hβ Internal.ALG6.cZero
  -- `ℋ ≥ 0` on `[1, ∞)`
  have hlow : ∀ t ∈ Ici (1 : ℝ), 0 ≤ mixEntropy Ω θ Internal.ALG6.cZero b k u t := by
    intro t ht
    have ht0 : (0 : ℝ) < t := lt_of_lt_of_le one_pos ht
    have hNe : Nonempty (Fin N) := ⟨i₀⟩
    refine add_nonneg (entropyMu_nonneg hΩo (fun x hx ↦ hθ_pos x (subset_closure hx))
      (by rw [Internal.ALG6.cZero]; norm_num) hb.le fun x hx ↦ ?_)
      (entropyPsi_nonneg hΩo (fun x hx ↦ hθ_pos x (subset_closure hx)) hb hk.nonneg
        fun i x hx ↦ hnn i t ht0.le x (subset_closure hx))
    exact Finset.sum_pos (fun i _ ↦ div_pos (hpos i t ht0 x (subset_closure hx))
      (hθ_pos x (subset_closure hx))) Finset.univ_nonempty
  -- the two time functions
  obtain ⟨Dθ, hDθc, hDθF, -⟩ := hθs.exists_fderiv_ext hΩo
  have hDθeq : ∀ x ∈ Ω, fderiv ℝ θ x = Dθ x := fun x hx ↦ (hDθF x hx).fderiv
  have hucont : ∀ j, ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ u j q.1 q.2)
      (Ioi 0 ×ˢ closure Ω) :=
    fun j ↦ (hu j).1.mono (Set.prod_mono Ioi_subset_Ici_self subset_rfl)
  have hθq : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ θ q.2) (Ioi 0 ×ˢ closure Ω) :=
    hθc.comp continuous_snd.continuousOn fun _ hq ↦ (mem_prod.1 hq).2
  have hDθq : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ ‖Dθ q.2‖ ^ 2)
      (Ioi 0 ×ˢ closure Ω) :=
    ((hDθc.comp continuous_snd.continuousOn fun _ hq ↦ (mem_prod.1 hq).2).norm).pow 2
  set gS : ℝ → ℝ := fun t ↦ ∫ x in Ω, (∑ j, u j t x - θ x) ^ 2 with hgS
  set gP : Fin N → ℝ → ℝ := fun i t ↦ ∫ x in Ω, u i t x ^ 2 * ‖fderiv ℝ θ x‖ ^ 2 with hgP
  have hcI : Ici (1 : ℝ) ⊆ Ioi 0 := fun t ht ↦ lt_of_lt_of_le one_pos ht
  have hgS_cont : ContinuousOn gS (Ici 1) :=
    (continuousOn_setIntegral_of_continuousOn_prod hΩo hΩb isOpen_Ioi
      (G := fun t x ↦ (∑ j, u j t x - θ x) ^ 2)
      (((continuousOn_finsetSum _ fun j _ ↦ hucont j).sub hθq).pow 2)).mono hcI
  have hgP_cont : ∀ i, ContinuousOn (gP i) (Ici 1) := fun i ↦ by
    have : gP i = fun t ↦ ∫ x in Ω, u i t x ^ 2 * ‖Dθ x‖ ^ 2 := funext fun t ↦
      setIntegral_congr_fun hΩo.measurableSet fun x hx ↦ by simp only [hDθeq x hx]
    rw [this]
    exact (continuousOn_setIntegral_of_continuousOn_prod hΩo hΩb isOpen_Ioi
      (G := fun t x ↦ u i t x ^ 2 * ‖Dθ x‖ ^ 2) (((hucont i).pow 2).mul hDθq)).mono hcI
  have hgS_nonneg : ∀ t ∈ Ici (1 : ℝ), 0 ≤ gS t := fun t _ ↦
    setIntegral_nonneg hΩo.measurableSet fun x _ ↦ sq_nonneg _
  have hgP_nonneg : ∀ i, ∀ t ∈ Ici (1 : ℝ), 0 ≤ gP i t := fun i t _ ↦
    setIntegral_nonneg hΩo.measurableSet fun x _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
  -- on each window `[1, T]`: the entropy identity and the dissipation inequality, a.e.
  have hwinT : ∀ T, 1 < T → ∃ ℋ' : ℝ → ℝ, IntervalIntegrable ℋ' volume 1 T ∧
      mixEntropy Ω θ Internal.ALG6.cZero b k u T =
        mixEntropy Ω θ Internal.ALG6.cZero b k u 1 + (∫ t in (1 : ℝ)..T, ℋ' t) ∧
      ∀ᵐ t ∂(volume.restrict (Ioo 1 T)),
        κ * (gS t + ∑ i ∈ Finset.univ.erase i₀, gP i t) ≤ -ℋ' t := by
    intro T hT
    obtain ⟨ℋ', hi, he, hae⟩ := hwin 1 T one_pos hT
    refine ⟨ℋ', hi, he T ⟨hT.le, le_rfl⟩, ?_⟩
    filter_upwards [hae, ae_restrict_mem measurableSet_Ioo] with t ht ht1
    rw [ht]
    exact hkey t (le_of_lt ht1.1)
  have hS : IntegrableOn gS (Ioi 1) := by
    refine integrableOn_Ioi_of_primitive_le hκ (fun T hT ↦ ?_) hlow hgS_cont hgS_nonneg
    obtain ⟨ℋ', hi, he, hle⟩ := hwinT T hT
    refine ⟨ℋ', hi, he, ?_⟩
    filter_upwards [hle, ae_restrict_mem measurableSet_Ioo] with t ht ht1
    have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ.erase i₀) ↦
      hgP_nonneg i t (mem_Ici.2 (le_of_lt ht1.1))
    nlinarith
  have hP : ∀ i : Fin N, i ≠ i₀ → IntegrableOn (gP i) (Ioi 1) := fun i hi ↦ by
    refine integrableOn_Ioi_of_primitive_le hκ (fun T hT ↦ ?_) hlow (hgP_cont i)
      (hgP_nonneg i)
    obtain ⟨ℋ', hi', he, hle⟩ := hwinT T hT
    refine ⟨ℋ', hi', he, ?_⟩
    filter_upwards [hle, ae_restrict_mem measurableSet_Ioo] with t ht ht1
    have hmem : i ∈ Finset.univ.erase i₀ := Finset.mem_erase.2 ⟨hi, Finset.mem_univ _⟩
    have := Finset.single_le_sum (fun j _ ↦ hgP_nonneg j t (mem_Ici.2 (le_of_lt ht1.1))) hmem
    nlinarith [hgS_nonneg t (mem_Ici.2 (le_of_lt ht1.1))]
  -- the limit argument
  obtain ⟨x₀, hx₀, hDx₀⟩ := exists_fderiv_ne_zero_linf hΩo hΩ.isConnected.isPreconnected hθs
    hθ_pos hm_nc
  exact exclusionLimit_of_dissipation_sq_linf hΩo hcpt hN (fun i ↦ (hu i).1) hnn
    ⟨C, fun i t ht x hx ↦ (hC i t ht x hx).2⟩ hθc hDθc hDθeq hx₀ hDx₀
    (hcomp hn hΩ hm_meas hm_bdd hd_pos hu₀_cont hu₀_nonneg hu)
    (harnack_linf hn hΩ hm_meas hm_bdd hd_pos hu₀_cont hu₀_nonneg hu) hS hP

end Dockery.Internal.Linf
