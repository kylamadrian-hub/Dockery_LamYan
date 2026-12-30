/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.Linf.ThmC.Gaps
public import Dockery.Linf.Hyp.Green
import Dockery.Linf.Hyp.SteadyState
import Dockery.NestedGroups.Dissipation.IdentityIBP
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.WeakCalculus

/-!
# The dissipation identity at a fixed time, for `W^{2,2}` densities

At a fixed time, let the densities `vⱼ > 0` be continuous on `Ω̄`, differentiable in `Ω` with a
derivative `Dvⱼ` continuous on `Ω̄` annihilating the inward normal on `∂Ω`, and in `W^{2,2}(Ω)`
with second derivatives `D2vⱼ`; let `vtⱼ ∈ L¹(Ω)` with `vtⱼ = dⱼ Δvⱼ + (m − S) vⱼ` a.e. in `Ω`
(`Δvⱼ = ∑ᵢ D2vⱼ i i`). With `θ` a positive strong steady state (`IsSteadyLinf`), weights `wⱼ > 0`
and coefficients `fᵢ` (`C¹` in `Ω`, continuous on `Ω̄`, bounded derivatives) with `∑ᵢ fᵢ = θ`,
`−∫_Ω entropyRate = ∫_Ω dissipIntegrand`.

This is the classical computation of `Dockery.Internal.N1.neg_integral_entropyRate_eq_all` (joint
paper (3.2.1)), with Green's formula for `W^{2,2}` functions with continuous gradient
(`Dockery.Internal.Linf.GreenC1`) in place of the classical one, the weak form of (1.2)
(`Dockery.Internal.Linf.integral_green_linf`), and the equation used a.e. in `Ω`.

## Main statements

* `Dockery.Internal.Linf.neg_integral_entropyRate_eq_linf`.

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, revision of 29 December 2026 (bounded measurable `m`), §3.2, (3.2.1).
-/

public section

namespace Dockery.Internal.Linf

open Set Filter Topology MeasureTheory TauCeti.PDE ReactionDiffusionLib.GilbargTrudinger
open Dockery.Proof Dockery.Internal.KEY
open scoped Gradient

variable {n N : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)

/-- A function with a derivative continuous on the open set `Ω` is `C¹` there. -/
theorem contDiffOn_one_of_hasFDerivAt {Ω : Set 𝔼} (hΩ : IsOpen Ω) {g : 𝔼 → ℝ}
    {Dg : 𝔼 → 𝔼 →L[ℝ] ℝ} (hD : ∀ x ∈ Ω, HasFDerivAt g (Dg x) x) (hc : ContinuousOn Dg Ω) :
    ContDiffOn ℝ 1 g Ω := by
  rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_fderiv_of_isOpen hΩ]
  refine ⟨fun x hx ↦ (hD x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  rw [contDiffOn_zero]
  exact hc.congr fun x hx ↦ (hD x hx).fderiv

/-- **The dissipation identity at a fixed time, `W^{2,2}` densities.** See the module
docstring. -/
theorem neg_integral_entropyRate_eq_linf {Ω : Set 𝔼} (hG : GreenC1 Ω) (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) {m θ : 𝔼 → ℝ} {d₀ : ℝ} (hθ : IsSteadyLinf Ω m d₀ θ)
    (hθpos : ∀ x ∈ closure Ω, 0 < θ x) {d : Fin N → ℝ} {v vt : Fin N → 𝔼 → ℝ}
    {Dv : Fin N → 𝔼 → 𝔼 →L[ℝ] ℝ} {D2v : Fin N → Fin n → Fin n → 𝔼 → ℝ}
    (hvc : ∀ j, ContinuousOn (v j) (closure Ω)) (hvpos : ∀ j, ∀ x ∈ closure Ω, 0 < v j x)
    (hDvc : ∀ j, ContinuousOn (Dv j) (closure Ω))
    (hvD : ∀ j, ∀ x ∈ Ω, HasFDerivAt (v j) (Dv j x) x)
    (hDvb : ∀ j, ∀ x ∈ frontier Ω, Dv j x (inwardUnitNormal Ω x) = 0)
    (hW : ∀ j, HasW2pWeakDerivs Ω 2 (v j) (fun i x ↦ Dv j x (EuclideanSpace.single i 1))
      (D2v j))
    (hvti : ∀ j, IntegrableOn (vt j) Ω)
    (hvt : ∀ j, ∀ᵐ x ∂(volume.restrict Ω),
      vt j x = d j * ∑ i, D2v j i i x + (m x - ∑ k, v k x) * v j x)
    {w f : Fin N → 𝔼 → ℝ} (hw1 : ∀ j, ContDiffOn ℝ 1 (w j) Ω)
    (hwc : ∀ j, ContinuousOn (w j) (closure Ω)) (hwpos : ∀ j, ∀ x ∈ closure Ω, 0 < w j x)
    (hDw : ∀ j, BCOn Ω (fderiv ℝ (w j))) (hf1 : ∀ i, ContDiffOn ℝ 1 (f i) Ω)
    (hfc : ∀ i, ContinuousOn (f i) (closure Ω)) (hDf : ∀ i, BCOn Ω (fderiv ℝ (f i)))
    (hfsum : ∀ x ∈ Ω, ∑ i, f i x = θ x) :
    -∫ x in Ω, entropyRate w f v vt x = ∫ x in Ω, dissipIntegrand d₀ d θ w f v x := by
  have hcpt : IsCompact (closure Ω) := hΩb.isCompact_closure
  have hms : MeasurableSet Ω := hΩo.measurableSet
  have hfin : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  obtain ⟨Dθ, hDθc, hθD, -⟩ := hθ.exists_fderiv_ext hΩo
  have hθc : ContinuousOn θ (closure Ω) := hθ.1
  have hθC : ContDiffOn ℝ 1 θ Ω :=
    contDiffOn_one_of_hasFDerivAt hΩo hθD (hDθc.mono subset_closure)
  have hθne : ∀ x ∈ closure Ω, θ x ≠ 0 := fun x hx ↦ (hθpos x hx).ne'
  have hvC : ∀ j, ContDiffOn ℝ 1 (v j) Ω := fun j ↦
    contDiffOn_one_of_hasFDerivAt hΩo (hvD j) ((hDvc j).mono subset_closure)
  have hDveq : ∀ j, ∀ x ∈ Ω, fderiv ℝ (v j) x = Dv j x := fun j x hx ↦ (hvD j x hx).fderiv
  have hUc : ∀ i, ContinuousOn (cumMassFn w v i) (closure Ω) := fun i ↦
    continuousOn_finsetSum _ fun k _ ↦ (hwc k).mul (hvc k)
  have hUpos : ∀ i, ∀ x ∈ closure Ω, 0 < cumMassFn w v i x := fun i x hx ↦
    cumMassFn_pos (fun j ↦ hwpos j x hx) (fun j ↦ hvpos j x hx) i
  have hUne : ∀ i, ∀ x ∈ closure Ω, cumMassFn w v i x ≠ 0 := fun i x hx ↦ (hUpos i x hx).ne'
  have bc : ∀ {g : 𝔼 → ℝ}, ContinuousOn g (closure Ω) → BCOn Ω g := fun hg ↦
    (BCOn.of_compact hcpt hg).mono subset_closure
  have bDv : ∀ j, BCOn Ω (fderiv ℝ (v j)) := fun j ↦
    ((BCOn.of_compact hcpt (hDvc j)).mono subset_closure).congr fun x hx ↦ hDveq j x hx
  have bDθ : BCOn Ω (fderiv ℝ θ) :=
    ((BCOn.of_compact hcpt hDθc).mono subset_closure).congr fun x hx ↦ (hθD x hx).fderiv
  have bUinv : ∀ i, BCOn Ω (fun x ↦ (cumMassFn w v i x)⁻¹) := fun i ↦
    bc ((hUc i).inv₀ (hUne i))
  have bθinv : BCOn Ω (fun x ↦ (θ x)⁻¹) := bc (hθc.inv₀ hθne)
  -- derivatives at interior points
  have hvd : ∀ j, ∀ x ∈ Ω, HasFDerivAt (v j) (fderiv ℝ (v j) x) x := fun j x hx ↦
    (hvD j x hx).differentiableAt.hasFDerivAt
  have hwd : ∀ j, ∀ x ∈ Ω, HasFDerivAt (w j) (fderiv ℝ (w j) x) x := fun j x hx ↦
    (((hw1 j).differentiableOn one_ne_zero x hx).differentiableAt (hΩo.mem_nhds hx)).hasFDerivAt
  have hfd : ∀ i, ∀ x ∈ Ω, HasFDerivAt (f i) (fderiv ℝ (f i) x) x := fun i x hx ↦
    (((hf1 i).differentiableOn one_ne_zero x hx).differentiableAt (hΩo.mem_nhds hx)).hasFDerivAt
  have hθd : ∀ x ∈ Ω, HasFDerivAt θ (fderiv ℝ θ x) x := fun x hx ↦
    (hθD x hx).differentiableAt.hasFDerivAt
  have hUd : ∀ i, ∀ x ∈ Ω, HasFDerivAt (cumMassFn w v i)
      (∑ k ∈ Finset.Iic i, (w k x • fderiv ℝ (v k) x + v k x • fderiv ℝ (w k) x)) x :=
    fun i x hx ↦ HasFDerivAt.fun_sum fun k _ ↦ (hwd k x hx).fun_mul (hvd k x hx)
  have bU' : ∀ i, BCOn Ω (fun x ↦
      ∑ k ∈ Finset.Iic i, (w k x • fderiv ℝ (v k) x + v k x • fderiv ℝ (w k) x)) := fun i ↦
    BCOn.finset_sum _ fun k _ ↦ ((bc (hwc k)).smul (bDv k)).add ((bc (hvc k)).smul (hDw k))
  have hU1 : ∀ i, ContDiffOn ℝ 1 (cumMassFn w v i) Ω := fun i ↦
    ContDiffOn.sum fun k _ ↦ (hw1 k).mul (hvC k)
  -- the ratios `gᵢⱼ = fᵢwⱼ/Uᵢ`
  have hg1 : ∀ i j, ContDiffOn ℝ 1 (fun y ↦ f i y * w j y / cumMassFn w v i y) Ω :=
    fun i j ↦ ((hf1 i).mul (hw1 j)).div (hU1 i) fun x hx ↦ hUne i x (subset_closure hx)
  have hgc : ∀ i j, ContinuousOn (fun y ↦ f i y * w j y / cumMassFn w v i y) (closure Ω) :=
    fun i j ↦ ((hfc i).mul (hwc j)).div (hUc i) (hUne i)
  have hgb : ∀ i j, BCOn Ω (fderiv ℝ (fun y ↦ f i y * w j y / cumMassFn w v i y)) := by
    intro i j
    have b := ((bUinv i).smul (((bc (hwc j)).smul (hDf i)).add ((bc (hfc i)).smul (hDw j)))).sub
      ((((bc (hfc i)).mul (bc (hwc j))).mul ((bUinv i).pow 2)).smul (bU' i))
    refine b.congr fun x hx ↦ ?_
    rw [(hasFDerivAt_ratio (hfd i x hx) (hwd j x hx) (hUd i x hx)
      (hUne i x (subset_closure hx))).fderiv]
    simp only [div_eq_mul_inv, inv_pow]
  -- the weak Laplacians
  set L : Fin N → 𝔼 → ℝ := fun j x ↦ ∑ i, D2v j i i x with hL
  have hLm : ∀ j, MemLp (L j) 2 (volume.restrict Ω) := fun j ↦
    memLp_finsetSum _ fun i _ ↦ (hW j).2.2.2.1 i i
  have hDvic : ∀ j i, ContinuousOn (fun x ↦ Dv j x (EuclideanSpace.single i 1)) (closure Ω) :=
    fun j i ↦ (hDvc j).clm_apply continuousOn_const
  have hNeu : ∀ j, ∀ x ∈ frontier Ω,
      ∑ i, inwardUnitNormal Ω x i * Dv j x (EuclideanSpace.single i 1) = 0 := by
    intro j x hx
    rw [← hDvb j x hx]
    conv_rhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr (inwardUnitNormal Ω x)]
    simp only [map_sum, map_smul, smul_eq_mul, EuclideanSpace.basisFun_repr,
      EuclideanSpace.basisFun_apply]
  -- Green's formula: `∫ (g Δvⱼ + Dg(∇vⱼ)) = 0` for `g` `C¹` with bounded derivative
  have green : ∀ j {g : 𝔼 → ℝ} {B : ℝ}, ContDiffOn ℝ 1 g Ω → ContinuousOn g (closure Ω) →
      (∀ x ∈ Ω, ‖fderiv ℝ g x‖ ≤ B) →
      IntegrableOn (fun x ↦ g x * L j x + fderiv ℝ g x (∇ (v j) x)) Ω ∧
        ∫ x in Ω, (g x * L j x + fderiv ℝ g x (∇ (v j) x)) = 0 := by
    intro j g B hgC hgc hgB
    have hgr := hG (v j) _ (D2v j) g B (hW j) (hDvic j) (hNeu j) hgC hgc hgB
    have I1 : IntegrableOn (fun x ↦ g x * L j x) Ω :=
      (ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.memLp_mul_of_continuousOn hΩo hΩb
        (hLm j) hgc).integrable (by norm_num)
    have I2 := integrableOn_sum_fderiv_mul hΩo hΩb (hDvic j) hgC hgB
    have heq : EqOn (fun x ↦ g x * ∑ i, D2v j i i x +
        ∑ i, fderiv ℝ g x (EuclideanSpace.single i 1) * Dv j x (EuclideanSpace.single i 1))
        (fun x ↦ g x * L j x + fderiv ℝ g x (∇ (v j) x)) Ω := by
      intro x hx
      simp only [hL, fderiv_apply_gradient, hDveq j x hx]
    refine ⟨(I1.add I2).congr_fun heq hms, ?_⟩
    rw [← setIntegral_congr_fun hms heq]
    exact hgr
  -- (T3) and (T2)
  have T3 : ∀ i j, IntegrableOn (fun x ↦ f i x * w j x / cumMassFn w v i x * L j x +
      fderiv ℝ (fun y ↦ f i y * w j y / cumMassFn w v i y) x (∇ (v j) x)) Ω ∧
      ∫ x in Ω, (f i x * w j x / cumMassFn w v i x * L j x +
        fderiv ℝ (fun y ↦ f i y * w j y / cumMassFn w v i y) x (∇ (v j) x)) = 0 := by
    intro i j
    obtain ⟨C, -, hC⟩ := (hgb i j).exists_nonneg
    exact green j (hg1 i j) (hgc i j) hC
  have T2 : ∀ j, IntegrableOn (fun x ↦ L j x) Ω ∧ ∫ x in Ω, L j x = 0 := by
    intro j
    obtain ⟨h1, h3⟩ := green j (g := fun _ ↦ (1 : ℝ)) (B := 0) contDiffOn_const
      continuousOn_const fun x _ ↦ by simp
    simp only [one_mul, fderiv_fun_const, Pi.zero_apply, zero_apply,
      add_zero] at h1 h3
    exact ⟨h1, h3⟩
  -- (T1) the weak form of (1.2) with `G = S/θ − 1`
  set S : 𝔼 → ℝ := fun y ↦ ∑ k, v k y with hS
  have hSd : ∀ x ∈ Ω, HasFDerivAt S (∑ k, fderiv ℝ (v k) x) x := fun x hx ↦
    HasFDerivAt.fun_sum fun k _ ↦ hvd k x hx
  have hGd : ∀ x ∈ Ω, HasFDerivAt (fun y ↦ S y / θ y - 1)
      ((θ x)⁻¹ • ∑ k, fderiv ℝ (v k) x - (S x / θ x ^ 2) • fderiv ℝ θ x) x := by
    intro x hx
    have hθx := hθne x (subset_closure hx)
    have hinv := (hasDerivAt_inv hθx).comp_hasFDerivAt x (hθd x hx)
    have h := ((hSd x hx).fun_mul hinv).sub_const 1
    refine (h.congr_fderiv ?_).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by simp [div_eq_mul_inv])
    ext u
    simp only [add_apply, sub_apply,
      smul_apply, smul_eq_mul, Function.comp_apply]
    field_simp
    ring
  have hG1 : ContDiffOn ℝ 1 (fun y ↦ S y / θ y - 1) Ω :=
    ((ContDiffOn.sum fun k _ ↦ hvC k).div hθC fun x hx ↦ hθne x (subset_closure hx)).sub
      contDiffOn_const
  have hGc : ContinuousOn (fun y ↦ S y / θ y - 1) (closure Ω) :=
    ((continuousOn_finsetSum _ fun k _ ↦ hvc k).div hθc hθne).sub continuousOn_const
  have bG' : BCOn Ω (fderiv ℝ (fun y ↦ S y / θ y - 1)) := by
    have b := (bθinv.smul (BCOn.finset_sum Finset.univ fun k _ ↦ bDv k)).sub
      (((bc (continuousOn_finsetSum Finset.univ fun k _ ↦ hvc k)).mul (bθinv.pow 2)).smul bDθ)
    refine b.congr fun x hx ↦ ?_
    rw [(hGd x hx).fderiv]
    simp only [hS, div_eq_mul_inv, inv_pow]
  obtain ⟨CG, -, hCG⟩ := bG'.exists_nonneg
  obtain ⟨T1i, T1z⟩ := integral_green_linf hG hΩo hΩb hθ hG1 hGc hCG
  -- the entropy rate is integrable
  have hERi : IntegrableOn (entropyRate w f v vt) Ω := by
    have hcm : ∀ {c h : 𝔼 → ℝ}, ContinuousOn c (closure Ω) → IntegrableOn h Ω →
        IntegrableOn (fun x ↦ c x * h x) Ω := fun hc hh ↦
      memLp_one_iff_integrable.1
        (ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.memLp_mul_of_continuousOn hΩo hΩb
          (memLp_one_iff_integrable.2 hh) hc)
    have hVt : ∀ i, IntegrableOn (cumMassFn w vt i) Ω := fun i ↦
      integrable_finsetSum _ fun k _ ↦ hcm (hwc k) (hvti k)
    have h2 : ∀ i, IntegrableOn (fun x ↦ f i x * (cumMassFn w vt i x / cumMassFn w v i x)) Ω :=
      fun i ↦ (hcm ((hfc i).div (hUc i) (hUne i)) (hVt i)).congr_fun
        (fun x _ ↦ by simp only [Pi.div_apply]; ring) hms
    exact (integrable_finsetSum _ fun j _ ↦ hvti j).sub (integrable_finsetSum _ fun i _ ↦ h2 i)
  -- the pointwise identity, a.e. in `Ω`
  set Y : 𝔼 → ℝ := fun x ↦ dissipIntegrand d₀ d θ w f v x with hY
  set t1 : 𝔼 → ℝ := fun x ↦ (S x / θ x - 1) * (θ x * (θ x - m x)) +
    d₀ * fderiv ℝ (fun y ↦ S y / θ y - 1) x (∇ θ x) with ht1
  set t2 : 𝔼 → ℝ := fun x ↦ ∑ j, d j * L j x with ht2
  set t3 : 𝔼 → ℝ := fun x ↦ ∑ i, ∑ j ∈ Finset.Iic i, d j *
    (f i x * w j x / cumMassFn w v i x * L j x +
      fderiv ℝ (fun y ↦ f i y * w j y / cumMassFn w v i y) x (∇ (v j) x)) with ht3
  have hpt : ∀ᵐ x ∂(volume.restrict Ω),
      -entropyRate w f v vt x = Y x + t1 x - t2 x + t3 x := by
    filter_upwards [ae_all_iff.2 hvt, ae_restrict_mem hms] with x hvx hx
    have hθx := hθne x (subset_closure hx)
    rw [entropyRate_eq_lap (d := d) (L := fun j ↦ L j x) (mx := m x) (θx := θ x)
      (fun j ↦ hvx j) (fun i ↦ hUne i x (subset_closure hx)) (hfsum x hx)]
    have hsplit : t3 x = ∑ i, ∑ j ∈ Finset.Iic i, d j *
        (f i x * w j x / cumMassFn w v i x * L j x) +
        ∑ i, ∑ j ∈ Finset.Iic i, d j *
          fderiv ℝ (fun y ↦ f i y * w j y / cumMassFn w v i y) x (∇ (v j) x) := by
      simp only [ht3, mul_add, Finset.sum_add_distrib]
    have eG : (S x / θ x - 1) * (θ x * (θ x - m x)) = (S x - θ x) * (θ x - m x) := by
      field_simp
    simp only [hY, ht1, ht2, dissipIntegrand]
    rw [hsplit, eG]
    simp only [hS]
    ring
  -- integrability of the pieces and conclusion
  have T1i' : IntegrableOn t1 Ω := T1i
  have T1z' : ∫ x in Ω, t1 x = 0 := T1z
  have ht2i : IntegrableOn t2 Ω := integrable_finsetSum _ fun j _ ↦ (T2 j).1.const_mul (d j)
  have ht3i : IntegrableOn t3 Ω := integrable_finsetSum _ fun i _ ↦
    integrable_finsetSum _ fun j _ ↦ (T3 i j).1.const_mul (d j)
  have ht2z : ∫ x in Ω, t2 x = 0 := by
    rw [ht2, integral_finsetSum _ fun j _ ↦ (T2 j).1.const_mul (d j)]
    simp [integral_const_mul, (T2 _).2]
  have ht3z : ∫ x in Ω, t3 x = 0 := by
    rw [ht3, integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
      (T3 i j).1.const_mul (d j)]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [integral_finsetSum _ fun j _ ↦ (T3 i j).1.const_mul (d j)]
    simp [integral_const_mul, (T3 _ _).2]
  have hYeq : (fun x ↦ -entropyRate w f v vt x - t1 x + t2 x - t3 x) =ᵐ[volume.restrict Ω] Y := by
    filter_upwards [hpt] with x hx
    linarith
  have hYi : IntegrableOn Y Ω :=
    (((hERi.neg.sub T1i').add ht2i).sub ht3i).congr hYeq
  have h1 := integral_congr_ae hpt
  rw [integral_neg] at h1
  have e1 := integral_add ((hYi.add T1i').sub ht2i) ht3i
  have e2 := integral_sub (hYi.add T1i') ht2i
  have e3 := integral_add hYi T1i'
  simp only [Pi.add_apply, Pi.sub_apply] at e1 e2 e3
  rw [h1]
  change _ = ∫ x in Ω, Y x
  linarith

end Dockery.Internal.Linf
