/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.Linf.ThmAii.Gaps
public import Dockery.Linf.ThmAii.Density
public import Dockery.Linf.ThmAii.Pointwise
public import Dockery.Mixture.Dissipation.DissipationQ

/-!
# The dissipation of the mixture functional at a fixed time, for bounded measurable `m`

Port of the lower bound (4.7.2) (`Dockery.Internal.MIX.dissipation_lower_boundQ`: Lemma 4.3.1
with Lemmas 4.4.1 and 4.5.1) to a positive strong steady state `θ` with bounded measurable `m`,
starting from the integrand after the integrations by parts (`mixIntegrand`, so that only first
derivatives of the densities `w` are used): the density step is
`Dockery.Internal.Linf.densityEstimate_mix_linf`, the pointwise algebra (Appendix C) and the
`σ`-integral (Lemma 4.5.1) are reused unchanged.

The convergence argument for strong solutions (`exclusionLimit_of_dissipation_sq_linf`) needs a
gradient-free dissipated quantity, since the limits of time translates are only continuous. The
dissipation controls `M(0)² |∇θ|²` pointwise (`tiltMean_smul_sq_le_qLow`): with
`B = δ_g M(0) + M(0)h`, `h = ∇θ/θ`, the bound (4.7.2) controls `|B + (L/f)W|²`, `|W|²` (from the
density step) and `∫₀^∞ |δ_g M(s)|² ds`, and the last one controls `|δ_g M(0)|²`
(`varVec_zero_sq_le_integral`). Since `M(0) ≥ κ uᵢ/S` for `i ≠ 1`, the result
(`dissipation_mix_fixed_linf`) is

`κ' (∫_Ω (S − θ)² + ∑_{i ≠ 1} ∫_Ω uᵢ² |∇θ|²) ≤ ∫_Ω mixIntegrand`.

## Main statements

* `Dockery.Internal.Linf.dissipation_mix_fixed_linf`.

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, revision of 29 December 2026 (bounded measurable `m`), §4.3–§4.5, §4.7,
  Lemma 4.7.1, (4.7.2).
-/

public section

namespace Dockery.Internal.Linf

open Set Finset Filter Topology MeasureTheory TauCeti.PDE InnerProductSpace
  ReactionDiffusionLib.LamLou
open scoped NNReal Gradient RealInnerProductSpace
open Dockery.Proof Dockery.Internal.ALG2 Dockery.Internal.ALG7 Dockery.Internal.MIX

variable {n N : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-- Integrability of `∇f · ∇g` on a bounded open set for `C¹` functions with bounded
derivatives. -/
private theorem integrableOn_inner_gradient_mixAii {Ω : Set E} (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) {f g : E → ℝ} (hf : ContDiffOn ℝ 1 f Ω)
    (hg : ContDiffOn ℝ 1 g Ω) (hfB : ∃ B, ∀ x ∈ Ω, ‖fderiv ℝ f x‖ ≤ B)
    (hgB : ∃ B, ∀ x ∈ Ω, ‖fderiv ℝ g x‖ ≤ B) :
    IntegrableOn (fun x ↦ ⟪∇ f x, ∇ g x⟫) Ω := by
  obtain ⟨B₁, hB₁⟩ := hfB
  obtain ⟨B₂, hB₂⟩ := hgB
  have hfc : ContinuousOn (fun x ↦ ∇ f x) Ω :=
    (toDual ℝ E).symm.continuous.comp_continuousOn (hf.continuousOn_fderiv_of_isOpen hΩo le_rfl)
  have hgc : ContinuousOn (fun x ↦ ∇ g x) Ω :=
    (toDual ℝ E).symm.continuous.comp_continuousOn (hg.continuousOn_fderiv_of_isOpen hΩo le_rfl)
  refine ⟨(hfc.inner hgc).aestronglyMeasurable hΩo.measurableSet,
    HasFiniteIntegral.restrict_of_bounded (C := B₁ * B₂) hΩb.measure_lt_top ?_⟩
  refine (ae_restrict_iff' hΩo.measurableSet).2 (Eventually.of_forall fun x hx ↦ ?_)
  rw [Real.norm_eq_abs]
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [TauCeti.norm_gradient_eq_norm_fderiv, TauCeti.norm_gradient_eq_norm_fderiv]
  exact mul_le_mul (hB₁ x hx) (hB₂ x hx) (norm_nonneg _)
    ((norm_nonneg _).trans (hB₁ x hx))

/-- The last step of the pointwise bound: from `d θ² q ≤ P − c₀m₊ℬ` and
`L ≤ (1 + A)(θ²q + R + W)`, `L ≤ (1 + A)((P − c₀m₊ℬ)/d + (R + W))`. -/
private theorem D_bound_mixAii {d A Lx Px Bx qx Rx Wx θx : ℝ} (hd : 0 < d) (hA : 0 ≤ A)
    (hpt : d * (θx ^ 2 * qx) ≤ Px - Bx) (key : Lx ≤ (1 + A) * (θx ^ 2 * qx + Rx + Wx)) :
    Lx ≤ (1 + A) * ((Px - Bx) / d + (Rx + Wx)) := by
  refine key.trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
  have : θx ^ 2 * qx ≤ (Px - Bx) / d := by rw [le_div_iff₀ hd]; linarith
  linarith

set_option maxHeartbeats 1000000 in
-- The proof is the classical `dissipation_lower_boundQ` plus the gradient-free bound.
/-- **The dissipation of the mixture functional at a fixed time** (bounded measurable `m`;
(4.7.2) with the gradient-free consequence used by the convergence argument). Let `θ` be a
positive strong steady state with diffusion rate `d > 0`, `β = θ/m₊ ∈ [1/2, 1]` on `Ω̄`,
`m/θ ≤ 1/β` a.e., rates `k` as in §4, and `C ≥ 0`. There is `κ' > 0` such that for all positive
densities `w ∈ C¹(Ω) ∩ C(Ω̄)` with bounded derivatives and `w ≤ C`, `mixIntegrand` is
integrable and `κ'(∫_Ω (S − θ)² + ∑_{i ≠ i₀} ∫_Ω wᵢ² |∇θ|²) ≤ ∫_Ω mixIntegrand`. -/
theorem dissipation_mix_fixed_linf (hE1 : Dockery.InputE1) {p p' : ℝ → ℝ → ℝ}
    (hp : CorrHyp p p') {k : Fin N → ℝ} {κ : ℝ} {i₀ : Fin N} (hk : RateDataQ k κ i₀)
    {Ω : Set E} (hΩs : IsSmoothConnectedDomain Ω) {m : E → ℝ} {d : ℝ} (hd : 0 < d) {θ : E → ℝ}
    (hθ : IsSteadyLinf Ω m d θ) (hθpos : ∀ x ∈ closure Ω, 0 < θ x) {mp : ℝ} (hmp : 0 < mp)
    (hβ : ∀ x ∈ closure Ω, 1 / 2 ≤ θ x / mp ∧ θ x / mp ≤ 1)
    (hr : ∀ᵐ x ∂(volume.restrict Ω), m x / θ x ≤ 1 / (θ x / mp)) {Cw : ℝ} (hCw : 0 ≤ Cw) :
    ∃ κ' > 0, ∀ w : Fin N → E → ℝ, (∀ i, ContDiffOn ℝ 1 (w i) Ω) →
      (∀ i, ContinuousOn (w i) (closure Ω)) → (∀ i, ∀ x ∈ closure Ω, 0 < w i x) →
      (∀ i, ∃ B, ∀ x ∈ Ω, ‖fderiv ℝ (w i) x‖ ≤ B) → (∀ i, ∀ x ∈ closure Ω, w i x ≤ Cw) →
      IntegrableOn (mixIntegrand Internal.ALG6.cZero mp d k θ w) Ω ∧
      κ' * ((∫ x in Ω, (∑ j, w j x - θ x) ^ 2) +
        ∑ i ∈ Finset.univ.erase i₀, ∫ x in Ω, w i x ^ 2 * ‖fderiv ℝ θ x‖ ^ 2) ≤
      ∫ x in Ω, mixIntegrand Internal.ALG6.cZero mp d k θ w x := by
  classical
  set c₀ : ℝ := Internal.ALG6.cZero with hc₀def
  have hc₀ : 0 < c₀ := by rw [hc₀def, Internal.ALG6.cZero]; norm_num
  have hNe : Nonempty (Fin N) := ⟨i₀⟩
  have hΩo : IsOpen Ω := hΩs.isOpen
  have hΩb : Bornology.IsBounded Ω := hΩs.isBounded
  have hcpt : IsCompact (closure Ω) := hΩb.isCompact_closure
  have hms : MeasurableSet Ω := hΩo.measurableSet
  have hθc : ContinuousOn θ (closure Ω) := hθ.1
  obtain ⟨-, -, -, -, hθC1, -⟩ := hθ.data hΩo
  have hθB := hθ.exists_bound_fderiv hΩo hΩb
  obtain ⟨Dθ, hDθc, hDθF, -⟩ := hθ.exists_fderiv_ext hΩo
  have hθ0 : ∀ x ∈ closure Ω, θ x ≠ 0 := fun x hx ↦ (hθpos x hx).ne'
  obtain ⟨C₂, hC₂0, hC₂⟩ :=
    @tiltMean_smul_sq_le_qLow N (EuclideanSpace ℝ (Fin n)) _ _ _ k κ i₀ hk
  have hκ := hk.kappa_pos
  set κ₀ : ℝ := min (c₀ * mp * cOneSix) d with hκ₀
  have hκ₀pos : 0 < κ₀ := lt_min (by have := cOneSix_pos; positivity) hd
  set A₀ : ℝ := (N * Cw * mp / κ) ^ 2 * C₂ * (4 / mp ^ 2 + 2 / (d * mp)) with hA₀
  have hA₀0 : 0 ≤ A₀ := by positivity
  refine ⟨κ₀ / (1 + N * A₀), by positivity, fun w hw1 hwc hwpos hwD hwC ↦ ?_⟩
  -- the slice data
  have hSD : SliceData Ω θ w :=
    { θ_cd := hθC1
      θ_c := hθc
      θ_pos := hθpos
      θ_D := hθB
      w_cd := hw1
      w_c := hwc
      w_pos := hwpos
      w_D := hwD }
  set S : E → ℝ := fun x ↦ ∑ j, w j x with hSdef
  have hSc : ContinuousOn S (closure Ω) := continuousOn_finsetSum _ fun j _ ↦ hwc j
  have hSpos : ∀ x ∈ closure Ω, 0 < S x := fun x hx ↦
    sum_pos (fun j _ ↦ hwpos j x hx) Finset.univ_nonempty
  have hS1 : ContDiffOn ℝ 1 S Ω := ContDiffOn.sum fun j _ ↦ hw1 j
  have hDS : ∃ B, ∀ x ∈ Ω, ‖fderiv ℝ S x‖ ≤ B := by
    obtain ⟨B, hB⟩ := hSD.pMap_D hΩo
    have hΦ : ContDiffOn ℝ 1 (fun z : ℝ × (Fin N → ℝ) ↦ ∑ j, z.2 j) (posDom N) :=
      ContDiffOn.sum fun j _ ↦ (by fun_prop : ContDiff ℝ 1
        (fun z : ℝ × (Fin N → ℝ) ↦ z.2 j)).contDiffOn
    exact (regular_comp hΩo hcpt isOpen_posDom hΦ hSD.pMap_cd hSD.pMap_c hSD.pMap_mapsTo
      hB).2.2
  -- integrability of the integrand
  have hG := fun i ↦ regular_gTilQ hSD hΩo hcpt hE1 hk hmp (c₀ * mp) i
  have hRr := hSD.regular_rho hΩo hcpt
  have hRc : ContinuousOn (fun y ↦ rhoMap θ w y - 1) (closure Ω) := hRr.2.1
  have hθR2 : IntegrableOn (fun x ↦ θ x ^ 2 * (rhoMap θ w x - 1) ^ 2) Ω :=
    integrableOn_of_continuousOn_closure hΩb ((hθc.pow 2).mul (hRc.pow 2))
  have hII : ∀ i, IntegrableOn (fun x ↦ ⟪∇ (gTil (c₀ * mp) mp k θ w i) x, ∇ (w i) x⟫) Ω :=
    fun i ↦ integrableOn_inner_gradient_mixAii hΩo hΩb (hG i).1 (hw1 i) (hG i).2.2 (hwD i)
  have hRI : IntegrableOn (fun x ↦ ⟪∇ (fun y ↦ rhoMap θ w y - 1) x, ∇ θ x⟫) Ω :=
    integrableOn_inner_gradient_mixAii hΩo hΩb hRr.1 hθC1 hRr.2.2 hθB
  have hPI1 : IntegrableOn (fun x ↦ ∑ i, (1 + k i) *
      ⟪∇ (gTil (c₀ * mp) mp k θ w i) x, ∇ (w i) x⟫) Ω :=
    integrable_finsetSum _ fun i _ ↦ (hII i).const_mul _
  have hPI : IntegrableOn (mixIntegrand c₀ mp d k θ w) Ω :=
    (hθR2.const_mul _).add ((hPI1.sub (hRI.const_mul _)).const_mul _)
  refine ⟨hPI, ?_⟩
  -- the mean `n = M(0)` as a function of `x`
  set nf : E → ℝ := fun x ↦ Internal.ALG2.tiltMean Finset.univ k (fun i ↦ w i x / θ x) 0 with hnf
  have hvpos : ∀ x ∈ closure Ω, ∀ i, 0 < w i x / θ x := fun x hx i ↦
    div_pos (hwpos i x hx) (hθpos x hx)
  have hnc : ContinuousOn nf Ω := by
    have hvc : ∀ i, ContinuousOn (fun x ↦ w i x / θ x) (closure Ω) := fun i ↦
      (hwc i).div hθc hθ0
    refine (ContinuousOn.div (continuousOn_finsetSum _ fun i _ ↦
      ((continuousOn_const.mul (hvc i)).mul continuousOn_const))
      (continuousOn_finsetSum _ fun i _ ↦ continuousOn_const.mul (hvc i))
      fun x hx ↦ ?_).mono subset_closure
    exact ((hk.tiltData (hvpos x hx)).tiltU_pos 0).ne'
  have hnb : ∀ x ∈ Ω, 0 ≤ nf x ∧ nf x ≤ qMix := fun x hx ↦
    ((hk.tiltData (hvpos x (subset_closure hx))).bounds 0).1
  obtain ⟨hbcI, hYI, hdens0⟩ := densityEstimate_mix_linf
    (greenC1_of_isSmoothConnectedDomain hΩs) hΩo hΩb hd hθ hθpos hmp hβ hr hS1 hSc hSpos hDS
    hnc hnb
  -- the pointwise inequality
  set P : E → ℝ := mixIntegrand c₀ mp d k θ w with hP
  set bc : E → ℝ := fun x ↦ Internal.ALG1.bcIntegrand (θ x) (S x / θ x - 1) d
    (Internal.ALG6.cCoef (θ x / mp) (nf x)) ((S x)⁻¹ • ∇ S x - (θ x)⁻¹ • ∇ θ x) (∇ θ x)
    with hbc
  set Y : E → ℝ := fun x ↦ θ x ^ 2 * (S x / θ x - 1) ^ 2 +
    d * θ x * ‖(S x)⁻¹ • ∇ S x - (θ x)⁻¹ • ∇ θ x‖ ^ 2 with hY
  set q : E → ℝ := fun x ↦ qLow k (θ x / mp) c₀ (fun i ↦ w i x / θ x) (gradV θ w x)
    ((θ x)⁻¹ • ∇ θ x) with hq
  have hR : ∀ x ∈ Ω, S x / θ x - 1 = rhoMap θ w x - 1 := fun x _ ↦ by
    simp only [hSdef, rhoMap, sum_div]
  have hqnn : ∀ x ∈ Ω, 0 ≤ q x := fun x hx ↦
    qLow_nonneg hk.nonneg (div_pos (hθpos x (subset_closure hx)) hmp) _
      (fun i ↦ (hvpos x (subset_closure hx) i).le) _ _
  have hWeq : ∀ x ∈ Ω, (S x)⁻¹ • ∇ S x - (θ x)⁻¹ • ∇ θ x =
      tiltVec Finset.univ k (fun i ↦ w i x / θ x) (gradV θ w x) 0 := by
    intro x hx
    have hnhds : Ω ∈ 𝓝 x := hΩo.mem_nhds hx
    have hwd : ∀ i, DifferentiableAt ℝ (w i) x := fun i ↦
      ((hw1 i).contDiffAt hnhds).differentiableAt (by norm_num)
    have hU0 : tiltU Finset.univ k (fun i ↦ w i x / θ x) 0 = rhoMap θ w x := by
      simp only [tiltU, neg_zero, zero_mul, Real.exp_zero, one_mul, rhoMap]
    have hgS : ∇ S x = ∑ j, ∇ (w j) x := by
      refine gradient_eq_of_hasFDerivAt ?_
      exact HasFDerivAt.toDual_sum _ fun j _ ↦ hasFDerivAt_toDual_gradient (hwd j)
    have hθx := hθpos x (subset_closure hx)
    have hρpos : 0 < rhoMap θ w x := by
      rw [← hU0]; exact (hk.tiltData (hvpos x (subset_closure hx))).tiltU_pos 0
    have hSx : S x = θ x * rhoMap θ w x := by
      simp only [hSdef, rhoMap, mul_sum]
      exact sum_congr rfl fun j _ ↦ by field_simp
    simp only [tiltVec, hU0, neg_zero, zero_mul, Real.exp_zero, one_smul, gradV,
      sum_sub_distrib, ← smul_sum, ← sum_smul, hgS, hSx]
    have e : ∑ j, w j x / θ x ^ 2 = rhoMap θ w x / θ x := by
      simp only [rhoMap, sum_div]; exact sum_congr rfl fun j _ ↦ by field_simp
    rw [e]
    match_scalars <;> field_simp
  have hpt : ∀ x ∈ Ω, d * (θ x ^ 2 * q x) ≤ P x - c₀ * mp * bc x := by
    intro x hx
    have hx' := subset_closure hx
    have hθx := hθpos x hx'
    have hnhds : Ω ∈ 𝓝 x := hΩo.mem_nhds hx
    have hθd : DifferentiableAt ℝ θ x :=
      (hθC1.contDiffAt hnhds).differentiableAt (by norm_num)
    have hwd : ∀ i, DifferentiableAt ℝ (w i) x := fun i ↦
      ((hw1 i).contDiffAt hnhds).differentiableAt (by norm_num)
    have hI := pointwise_ibpQ hE1 hk hmp hc₀.ne' hΩo (fun y hy ↦ hθpos y (subset_closure hy))
      (fun i y hy ↦ hwpos i y (subset_closure hy)) hx hθd hwd (hβ x hx').1 (hβ x hx').2
    have hT := hk.tiltData (hvpos x hx')
    have hL := sIntegrated_lower_bound_q hp (gradV θ w x) ((θ x)⁻¹ • ∇ θ x) hT hk.exists_pos
      (hβ x hx').1 (hβ x hx').2 hc₀.ne' (ρ := rhoMap θ w x)
    set v : Fin N → ℝ := fun i ↦ w i x / θ x with hv
    set g : Fin N → E := gradV θ w x with hg
    have hW : (S x)⁻¹ • ∇ S x - (θ x)⁻¹ • ∇ θ x = tiltVec Finset.univ k v g 0 := hWeq x hx
    have hcc : Internal.ALG6.cCoef (θ x / mp) (nf x) = cOf (θ x / mp) c₀ (nf x) := by
      simp only [Internal.ALG6.cCoef, cOf, hc₀def]
    have hbcx : bc x = θ x ^ 2 * (rhoMap θ w x - 1) ^ 2 +
        d * θ x * cOf (θ x / mp) c₀ (nf x) * ‖tiltVec Finset.univ k v g 0‖ ^ 2 -
        d * (rhoMap θ w x - 1) * ⟪∇ θ x, tiltVec Finset.univ k v g 0⟫ := by
      simp only [hbc, Internal.ALG1.bcIntegrand, hR x hx, hW, hcc]
    have hA : d * θ x ^ 2 * (c₀ / (θ x / mp) * (cOf (θ x / mp) c₀ (nf x) *
        ‖tiltVec Finset.univ k v g 0‖ ^ 2 - (rhoMap θ w x - 1) *
          ⟪(θ x)⁻¹ • ∇ θ x, tiltVec Finset.univ k v g 0⟫)) =
        c₀ * mp * (d * θ x * cOf (θ x / mp) c₀ (nf x) * ‖tiltVec Finset.univ k v g 0‖ ^ 2 -
          d * (rhoMap θ w x - 1) * ⟪∇ θ x, tiltVec Finset.univ k v g 0⟫) := by
      rw [real_inner_smul_left]
      field_simp
    have hPx : P x = c₀ * mp * (θ x ^ 2 * (rhoMap θ w x - 1) ^ 2) +
        d * (θ x ^ 2 * lhs64 k (θ x / mp) c₀ (rhoMap θ w x) v g ((θ x)⁻¹ • ∇ θ x)) := by
      simp only [hP, mixIntegrand, hI]
    have hqx : q x = qLow k (θ x / mp) c₀ v g ((θ x)⁻¹ • ∇ θ x) := rfl
    have hL' : c₀ / (θ x / mp) * (cOf (θ x / mp) c₀ (nf x) * ‖tiltVec Finset.univ k v g 0‖ ^ 2 -
        (rhoMap θ w x - 1) * ⟪(θ x)⁻¹ • ∇ θ x, tiltVec Finset.univ k v g 0⟫) +
        qLow k (θ x / mp) c₀ v g ((θ x)⁻¹ • ∇ θ x) ≤
        lhs64 k (θ x / mp) c₀ (rhoMap θ w x) v g ((θ x)⁻¹ • ∇ θ x) := by
      have e : qLow k (θ x / mp) c₀ v g ((θ x)⁻¹ • ∇ θ x) =
          phi2 (θ x / mp) (nf x) / 2 * ‖varVec Finset.univ k v 0 g + nf x • ((θ x)⁻¹ • ∇ θ x) +
            ((c₀ / (θ x / mp) - phi1 (θ x / mp) (nf x)) / phi2 (θ x / mp) (nf x)) •
              tiltVec Finset.univ k v g 0‖ ^ 2 +
          (∫ s in Ioi 0, ‖varVec Finset.univ k v s g‖ ^ 2) / 4000000 / (θ x / mp) ^ 2 := rfl
      have hc : (∫ s in Ioi 0, ‖varVec Finset.univ k v s g‖ ^ 2) / 4000000 / (θ x / mp) ^ 2 ≤
          (∫ s in Ioi 0, ‖varVec Finset.univ k v s g‖ ^ 2) / 2400000 / (θ x / mp) ^ 2 := by
        have h0 : 0 ≤ ∫ s in Ioi 0, ‖varVec Finset.univ k v s g‖ ^ 2 :=
          setIntegral_nonneg measurableSet_Ioi fun s _ ↦ sq_nonneg _
        gcongr
        norm_num
      rw [e]
      unfold lhs64
      linarith [hL]
    rw [hPx, hbcx, hqx]
    have h2 := mul_le_mul_of_nonneg_left hL' (by positivity : (0 : ℝ) ≤ d * θ x ^ 2)
    nlinarith [hA, h2]
  -- the function `D`
  set D : E → ℝ := fun x ↦ (P x - c₀ * mp * bc x) / d + Y x with hD
  have hPbI : IntegrableOn (fun x ↦ P x - c₀ * mp * bc x) Ω := hPI.sub (hbcI.const_mul _)
  have hDI : IntegrableOn D Ω := (hPbI.div_const d).add hYI
  have hDint : κ₀ * ∫ x in Ω, D x ≤ ∫ x in Ω, P x := by
    have hX : 0 ≤ ∫ x in Ω, (P x - c₀ * mp * bc x) :=
      setIntegral_nonneg hms fun x hx ↦ by
        have h1 := hpt x hx
        have : 0 ≤ d * (θ x ^ 2 * q x) := mul_nonneg hd.le (mul_nonneg (sq_nonneg _) (hqnn x hx))
        linarith
    have hYn : 0 ≤ ∫ x in Ω, Y x := setIntegral_nonneg hms fun x hx ↦ by
      have := hθpos x (subset_closure hx); simp only [hY]; positivity
    have hint : ∫ x in Ω, D x = (∫ x in Ω, (P x - c₀ * mp * bc x)) / d + ∫ x in Ω, Y x := by
      rw [integral_add (hPbI.div_const d) hYI, integral_div]
    have hsub : ∫ x in Ω, (P x - c₀ * mp * bc x) =
        (∫ x in Ω, P x) - c₀ * mp * ∫ x in Ω, bc x := by
      rw [integral_sub hPI (hbcI.const_mul _), integral_const_mul]
    rw [hint]
    set X := ∫ x in Ω, (P x - c₀ * mp * bc x)
    have hκ1 : κ₀ ≤ c₀ * mp * cOneSix := min_le_left _ _
    have hκ2 : κ₀ ≤ d := min_le_right _ _
    have e1 : κ₀ * (X / d) ≤ X := by
      rw [mul_div_assoc', div_le_iff₀ hd]; nlinarith
    have e2 : κ₀ * ∫ x in Ω, Y x ≤ c₀ * mp * (cOneSix * ∫ x in Ω, Y x) := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hκ1 hYn
    have hdens : cOneSix * ∫ x in Ω, Y x ≤ ∫ x in Ω, bc x := by
      refine le_trans ?_ hdens0
      refine mul_le_mul_of_nonneg_right ?_ hYn
      unfold cOneSix; norm_num
    have e3 : c₀ * mp * (cOneSix * ∫ x in Ω, Y x) ≤ c₀ * mp * ∫ x in Ω, bc x :=
      mul_le_mul_of_nonneg_left hdens (by positivity)
    rw [mul_add]
    linarith
  -- the gradient-free lower bound for `D`
  set L : E → ℝ := fun x ↦ (∑ j, w j x - θ x) ^ 2 +
    ∑ i ∈ Finset.univ.erase i₀, w i x ^ 2 * ‖fderiv ℝ θ x‖ ^ 2 with hL
  clear_value L D Y bc P q nf S
  have hfn : ∀ x, ‖fderiv ℝ θ x‖ = ‖∇ θ x‖ := fun x ↦
    (TauCeti.norm_gradient_eq_norm_fderiv _ _).symm
  have hLD : ∀ x ∈ Ω, L x ≤ (1 + N * A₀) * D x := by
    intro x hx
    have hx' := subset_closure hx
    have hβx := hβ x hx'
    have hθlo : mp / 2 ≤ θ x := by
      have h := hβx.1; rw [le_div_iff₀ hmp] at h; linarith only [h]
    have hθhi : θ x ≤ mp := by
      have h := hβx.2; rwa [div_le_one hmp] at h
    have hSx : S x = ∑ j, w j x := congrFun hSdef x
    have hqx : q x = qLow k (θ x / mp) c₀ (fun i ↦ w i x / θ x) (gradV θ w x)
        ((θ x)⁻¹ • ∇ θ x) := congrFun hq x
    have hYx : Y x = θ x ^ 2 * (S x / θ x - 1) ^ 2 +
        d * θ x * ‖tiltVec Finset.univ k (fun i ↦ w i x / θ x) (gradV θ w x) 0‖ ^ 2 := by
      rw [← hWeq x hx]; exact congrFun hY x
    have hDx0 : D x = (P x - c₀ * mp * bc x) / d + Y x := congrFun hD x
    have hLx : L x = (∑ j, w j x - θ x) ^ 2 +
        ∑ i ∈ Finset.univ.erase i₀, w i x ^ 2 * ‖∇ θ x‖ ^ 2 := by
      rw [congrFun hL x]
      simp only [hfn x]
    have h1 := hpt x hx
    have key := @sq_add_sum_sq_le_mixAii N (EuclideanSpace ℝ (Fin n)) _ _ k κ i₀ hk C₂ hC₂0
      hC₂ d mp Cw (θ x) hd hmp hCw hθlo hθhi (fun i ↦ w i x) (fun i ↦ hwpos i x hx')
      (fun i ↦ hwC i x hx') (gradV θ w x) (∇ θ x)
    rw [hLx, hDx0, hYx, hSx]
    rw [hqx] at h1
    exact D_bound_mixAii hd (by positivity) h1 key
  -- integrate
  have hfθ : ∀ x ∈ Ω, ‖fderiv ℝ θ x‖ = ‖Dθ x‖ := fun x hx ↦ by rw [(hDθF x hx).fderiv]
  have hSθI : IntegrableOn (fun x ↦ (∑ j, w j x - θ x) ^ 2) Ω :=
    integrableOn_of_continuousOn_closure hΩb (g := fun x ↦ (∑ j, w j x - θ x) ^ 2)
      (((continuousOn_finsetSum _ fun j _ ↦ hwc j).sub hθc).pow 2)
  have hwθI : ∀ i, IntegrableOn (fun x ↦ w i x ^ 2 * ‖fderiv ℝ θ x‖ ^ 2) Ω := fun i ↦
    (integrableOn_of_continuousOn_closure hΩb (g := fun x ↦ w i x ^ 2 * ‖Dθ x‖ ^ 2)
      (((hwc i).pow 2).mul (hDθc.norm.pow 2))).congr_fun
      (fun x hx ↦ by simp only [hfθ x hx]) hms
  have hLI : IntegrableOn L Ω := by
    rw [hL]; exact hSθI.add (integrable_finsetSum _ fun i _ ↦ hwθI i)
  have hLint : ∫ x in Ω, L x = (∫ x in Ω, (∑ j, w j x - θ x) ^ 2) +
      ∑ i ∈ Finset.univ.erase i₀, ∫ x in Ω, w i x ^ 2 * ‖fderiv ℝ θ x‖ ^ 2 := by
    simp only [hL]
    rw [integral_add hSθI (integrable_finsetSum _ fun i _ ↦ hwθI i),
      integral_finsetSum _ fun i _ ↦ hwθI i]
  have hmono : ∫ x in Ω, L x ≤ (1 + N * A₀) * ∫ x in Ω, D x := by
    rw [← integral_const_mul]
    exact setIntegral_mono_on hLI (hDI.const_mul _) hms hLD
  rw [← hLint]
  have hpos : 0 < 1 + N * A₀ := by positivity
  calc κ₀ / (1 + N * A₀) * ∫ x in Ω, L x ≤ κ₀ / (1 + N * A₀) * ((1 + N * A₀) *
        ∫ x in Ω, D x) := mul_le_mul_of_nonneg_left hmono (by positivity)
    _ = κ₀ * ∫ x in Ω, D x := by field_simp
    _ ≤ ∫ x in Ω, P x := hDint

end Dockery.Internal.Linf
