/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.Linf.ThmC.Steps
public import Dockery.Linf.Hyp.SlopeBound1D
public import Dockery.Linf.Facts.Bound
public import Dockery.Linf.Facts.Positivity
public import Dockery.ThmC.Density
public import Dockery.NestedGroups.Composition.PointwiseBoundEta
public import Dockery.NestedGroups.Dissipation.Inequality
public import Dockery.NestedGroups.Dissipation.IdentityIBP
public import Dockery.NestedGroups.Assembly.ScalarProfile
public import Dockery.NestedGroups.Entropy.ParametricIntegral

/-!
# The dissipation inequality of Theorem C for strong solutions

At every time `t > 0` a strong solution is `C¹` in space up to the boundary, so the pointwise
dissipation inequality (reserve `η = 0.282`, `Dockery.Internal.Port3.pointwise_dissipationp`) and
the one-dimensional density estimate (Lemma 4.5.2, here from the slope bound
`Dockery.Internal.Linf.slope_bound_linf` for bounded measurable `m ≥ 0`) hold at every time. Only
the identity between `−ℰ'` and the integral of the dissipation integrand is a.e. in time
(`Dockery.Internal.Linf.LinfEnergyIdentity`).

## Main statements

* `densityEstimate_integrated_linf`: Lemma 4.5.2 integrated over `Ω` (`c₁ = 1/2`).
* `integrableOn_dissipIntegrand`: the dissipation integrand is integrable at a fixed time.
* `dissipation_key_linf`: `κ (∫_Ω (S − θ)² + ∑_{i ≠ 1} ∫_Ω uᵢ |Dθ|²) ≤ ∫_Ω dissipIntegrand` for
  every `t ≥ 1`, for the normalized profile `20/33 ≤ θ ≤ e^{0.56}·20/33`.

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, revision of 29 December 2026 (bounded measurable `m`), §4.2, §4.4 (Proposition 4.4.1),
  §4.5 (Lemmas 4.5.1, 4.5.2, proof of Theorem C).
-/

public section

namespace Dockery.Internal.Linf

open Set MeasureTheory TauCeti.PDE InnerProductSpace
open scoped NNReal RealInnerProductSpace Gradient
open Dockery.Internal.KEY

local notation "E₁" => EuclideanSpace ℝ (Fin 1)

/-- **The slope bound for the normalized profile** (`m ≥ 0` a.e., `20/33 ≤ θ ≤ e^{0.56}·20/33`,
`η ≥ 0.282`): `d ‖Dθ(x)‖² ≤ 2ηθ(x)³`. As `Dockery.Internal.ThmC.slope_sq_le`. -/
theorem slope_sq_le_linf {Ω : Set E₁} {a b : ℝ} (hab : a < b)
    (hΩ : Ω = {x | a < x 0 ∧ x 0 < b}) {m θ : E₁ → ℝ} {d : ℝ} (hθ : IsSteadyLinf Ω m d θ)
    (hpos : ∀ x ∈ closure Ω, 0 < θ x) (hm0 : ∀ᵐ x ∂(volume.restrict Ω), 0 ≤ m x)
    (hnorm : ∀ x ∈ closure Ω, 20 / 33 ≤ θ x ∧ θ x ≤ Real.exp 0.56 * (20 / 33)) {η : ℝ}
    (hη : 0.282 ≤ η) {x : E₁} (hx : x ∈ Ω) :
    d * ‖fderiv ℝ θ x‖ ^ 2 ≤ 2 * η * θ x ^ 3 := by
  have hxc : x ∈ closure Ω := subset_closure hx
  have h1 := slope_bound_linf hab hΩ hθ hpos hm0 (c := 20 / 33) (by norm_num)
    (fun y hy ↦ (hnorm y hy).1) hx
  obtain ⟨hlo, hhi⟩ := hnorm x hxc
  have he := Dockery.Internal.ThmC.exp_056_lt
  have hθ9 : θ x ≤ 9 / 5 * (20 / 33) := hhi.trans (by nlinarith)
  have hθ0 : 0 ≤ θ x := le_trans (by norm_num) hlo
  have h3 : θ x ^ 3 ≤ (9 / 5 * (20 / 33)) ^ 3 := pow_le_pow_left₀ hθ0 hθ9 3
  have hη' : 0.564 * θ x ^ 3 ≤ 2 * η * θ x ^ 3 := by
    have := pow_nonneg hθ0 3
    nlinarith
  refine h1.trans (le_trans ?_ hη')
  norm_num at h3 ⊢
  linarith

/-- The derivative of a solution `θ` of (H5) is bounded and continuous in `Ω`, and `θ` is
differentiable at every point of `Ω`. -/
theorem IsSteadyLinf.bcOn_fderiv {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {m θ : EuclideanSpace ℝ (Fin n) → ℝ} {d : ℝ} (hΩo : IsOpen Ω) (hcpt : IsCompact (closure Ω))
    (hθ : IsSteadyLinf Ω m d θ) :
    BCOn Ω (fderiv ℝ θ) ∧ ∀ x ∈ Ω, HasFDerivAt θ (fderiv ℝ θ x) x := by
  obtain ⟨Dθ, hc, hF, -⟩ := hθ.exists_fderiv_ext hΩo
  refine ⟨((BCOn.of_compact hcpt hc).mono subset_closure).congr fun x hx ↦ (hF x hx).fderiv,
    fun x hx ↦ (hF x hx).fderiv.symm ▸ hF x hx⟩

/-- **Lemma 4.5.2 for bounded measurable `m`, integrated over `Ω`** (`Ω = (a, b)`, `m ≥ 0` a.e.,
normalized `θ`, reserve `η ≥ 0.282`, `c₁ = 1/2`), for every `S > 0` continuous on `Ω̄` with
bounded continuous derivative in `Ω`. As `Dockery.Internal.ThmC.densityEstimate_integrated_one`. -/
theorem densityEstimate_integrated_linf {Ω : Set E₁} {a b : ℝ} (hab : a < b)
    (hΩ : Ω = {x | a < x 0 ∧ x 0 < b}) {m θ : E₁ → ℝ} {d : ℝ} (hd : 0 < d)
    (hθ : IsSteadyLinf Ω m d θ) (hθpos : ∀ x ∈ closure Ω, 0 < θ x)
    (hm0 : ∀ᵐ x ∂(volume.restrict Ω), 0 ≤ m x)
    (hnorm : ∀ x ∈ closure Ω, 20 / 33 ≤ θ x ∧ θ x ≤ Real.exp 0.56 * (20 / 33)) {η : ℝ}
    (hη : 0.282 ≤ η) {S : E₁ → ℝ} (hSc : ContinuousOn S (closure Ω))
    (hSpos : ∀ x ∈ closure Ω, 0 < S x) (bDS : BCOn Ω (fderiv ℝ S)) :
    IntegrableOn (fun x ↦ (S x - θ x) ^ 2 + d * (η * θ x *
        ‖(S x)⁻¹ • ∇ S x - (θ x)⁻¹ • ∇ θ x‖ ^ 2 -
        (S x - θ x) * ⟪(θ x)⁻¹ • ∇ θ x, (S x)⁻¹ • ∇ S x - (θ x)⁻¹ • ∇ θ x⟫)) Ω ∧
    1 / 2 * ∫ x in Ω, (S x - θ x) ^ 2 ≤ ∫ x in Ω, ((S x - θ x) ^ 2 + d * (η * θ x *
        ‖(S x)⁻¹ • ∇ S x - (θ x)⁻¹ • ∇ θ x‖ ^ 2 -
        (S x - θ x) * ⟪(θ x)⁻¹ • ∇ θ x, (S x)⁻¹ • ∇ S x - (θ x)⁻¹ • ∇ θ x⟫)) := by
  have hΩs : IsSmoothConnectedDomain Ω := hΩ ▸ isSmoothConnectedDomain_Ioo_oneDim hab
  have hΩo : IsOpen Ω := hΩs.isOpen
  have hΩb : Bornology.IsBounded Ω := hΩs.isBounded
  have hcpt : IsCompact (closure Ω) := hΩb.isCompact_closure
  have hθc : ContinuousOn θ (closure Ω) := hθ.1
  have hηpos : 0 < η := lt_of_lt_of_le (by norm_num) hη
  have bS : BCOn Ω S := (BCOn.of_compact hcpt hSc).mono subset_closure
  have bθ : BCOn Ω θ := (BCOn.of_compact hcpt hθc).mono subset_closure
  have hSne : ∀ x ∈ closure Ω, S x ≠ 0 := fun x hx ↦ (hSpos x hx).ne'
  have bSinv : BCOn Ω (fun x ↦ (S x)⁻¹) :=
    (BCOn.of_compact hcpt (hSc.inv₀ hSne)).mono subset_closure
  have bθinv : BCOn Ω (fun x ↦ (θ x)⁻¹) :=
    (BCOn.inv hθc (by norm_num : (0 : ℝ) < 20 / 33) fun x hx ↦ (hnorm x hx).1).mono
      subset_closure
  have bDθ : BCOn Ω (fderiv ℝ θ) := (hθ.bcOn_fderiv hΩo hcpt).1
  have bgS := bDS.gradient
  have bgθ := bDθ.gradient
  set W := fun x ↦ (S x)⁻¹ • ∇ S x - (θ x)⁻¹ • ∇ θ x with hWdef
  have bW : BCOn Ω W := (bSinv.smul bgS).sub (bθinv.smul bgθ)
  set tgt := fun x ↦ (S x - θ x) ^ 2 + d * (η * θ x *
      ‖(S x)⁻¹ • ∇ S x - (θ x)⁻¹ • ∇ θ x‖ ^ 2 -
      (S x - θ x) * ⟪(θ x)⁻¹ • ∇ θ x, (S x)⁻¹ • ∇ S x - (θ x)⁻¹ • ∇ θ x⟫) with htgt
  have bsq : BCOn Ω (fun x ↦ (S x - θ x) ^ 2) := (bS.sub bθ).pow 2
  have btgt : BCOn Ω tgt := bsq.add ((BCOn.const Ω d).mul
    ((((BCOn.const Ω η).mul bθ).mul (bW.norm.pow 2)).sub
      ((bS.sub bθ).mul ((bθinv.smul bgθ).inner bW))))
  have hInt : IntegrableOn tgt Ω := btgt.integrableOn hΩo hΩb
  have hsqI : IntegrableOn (fun x ↦ (S x - θ x) ^ 2) Ω := bsq.integrableOn hΩo hΩb
  refine ⟨hInt, ?_⟩
  rw [← integral_const_mul]
  refine setIntegral_mono_on (hsqI.const_mul _) hInt hΩo.measurableSet fun x hx ↦ ?_
  have hθx : 0 < θ x := hθpos x (subset_closure hx)
  have hk := slope_sq_le_linf hab hΩ hθ hθpos hm0 hnorm hη hx
  have hk' : d * ‖(θ x)⁻¹ • ∇ θ x‖ ^ 2 ≤ 2 * η * θ x := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hθx.le, gradient,
      LinearIsometryEquiv.norm_map, mul_pow, ← mul_assoc, mul_comm d, mul_assoc, inv_pow]
    rw [inv_mul_le_iff₀ (by positivity)]
    nlinarith
  have := Dockery.Internal.ThmC.half_sq_le_quadForm (X := S x - θ x) (W := W x) hd hθx hηpos hk'
  simp only [hWdef] at this ⊢
  linarith

/-- **The dissipation integrand is integrable at a fixed time.** For `θ > 0` and `vⱼ > 0`
continuous on `Ω̄`, differentiable in `Ω` with bounded continuous derivatives, and weights
`wⱼ > 0`, coefficients `fᵢ` with the same properties, `dissipIntegrand d₀ d θ w f v` is
integrable on `Ω` (bounded open `Ω`). -/
theorem integrableOn_dissipIntegrand {n N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (d₀ : ℝ) (d : Fin N → ℝ)
    {θ : EuclideanSpace ℝ (Fin n) → ℝ} (hθc : ContinuousOn θ (closure Ω))
    (hθpos : ∀ x ∈ closure Ω, 0 < θ x) (hθd : ∀ x ∈ Ω, HasFDerivAt θ (fderiv ℝ θ x) x)
    (bDθ : BCOn Ω (fderiv ℝ θ)) {v w f : Fin N → EuclideanSpace ℝ (Fin n) → ℝ}
    (hvc : ∀ j, ContinuousOn (v j) (closure Ω)) (hvpos : ∀ j, ∀ x ∈ closure Ω, 0 < v j x)
    (hvd : ∀ j, ∀ x ∈ Ω, HasFDerivAt (v j) (fderiv ℝ (v j) x) x)
    (bDv : ∀ j, BCOn Ω (fderiv ℝ (v j)))
    (hwc : ∀ j, ContinuousOn (w j) (closure Ω)) (hwpos : ∀ j, ∀ x ∈ closure Ω, 0 < w j x)
    (hwd : ∀ j, ∀ x ∈ Ω, HasFDerivAt (w j) (fderiv ℝ (w j) x) x)
    (hDw : ∀ j, BCOn Ω (fderiv ℝ (w j)))
    (hfc : ∀ i, ContinuousOn (f i) (closure Ω))
    (hfd : ∀ i, ∀ x ∈ Ω, HasFDerivAt (f i) (fderiv ℝ (f i) x) x)
    (hDf : ∀ i, BCOn Ω (fderiv ℝ (f i))) :
    IntegrableOn (dissipIntegrand d₀ d θ w f v) Ω := by
  have hcpt : IsCompact (closure Ω) := hΩb.isCompact_closure
  have hθne : ∀ x ∈ closure Ω, θ x ≠ 0 := fun x hx ↦ (hθpos x hx).ne'
  have hUc : ∀ i, ContinuousOn (Dockery.Proof.cumMassFn w v i) (closure Ω) := fun i ↦
    continuousOn_finsetSum _ fun k _ ↦ (hwc k).mul (hvc k)
  have hUne : ∀ i, ∀ x ∈ closure Ω, Dockery.Proof.cumMassFn w v i x ≠ 0 := fun i x hx ↦
    (Dockery.Proof.cumMassFn_pos (fun j ↦ hwpos j x hx) (fun j ↦ hvpos j x hx) i).ne'
  have bc : ∀ {g : EuclideanSpace ℝ (Fin n) → ℝ}, ContinuousOn g (closure Ω) → BCOn Ω g :=
    fun hg ↦ (BCOn.of_compact hcpt hg).mono subset_closure
  have bUinv : ∀ i, BCOn Ω (fun x ↦ (Dockery.Proof.cumMassFn w v i x)⁻¹) := fun i ↦
    bc ((hUc i).inv₀ (hUne i))
  have bθinv : BCOn Ω (fun x ↦ (θ x)⁻¹) := bc (hθc.inv₀ hθne)
  have hUd : ∀ i, ∀ x ∈ Ω, HasFDerivAt (Dockery.Proof.cumMassFn w v i)
      (∑ k ∈ Finset.Iic i, (w k x • fderiv ℝ (v k) x + v k x • fderiv ℝ (w k) x)) x :=
    fun i x hx ↦ HasFDerivAt.fun_sum fun k _ ↦ (hwd k x hx).fun_mul (hvd k x hx)
  have bU' : ∀ i, BCOn Ω (fun x ↦
      ∑ k ∈ Finset.Iic i, (w k x • fderiv ℝ (v k) x + v k x • fderiv ℝ (w k) x)) := fun i ↦
    BCOn.finset_sum _ fun k _ ↦ ((bc (hwc k)).smul (bDv k)).add ((bc (hvc k)).smul (hDw k))
  have hgb : ∀ i j, BCOn Ω
      (fderiv ℝ (fun y ↦ f i y * w j y / Dockery.Proof.cumMassFn w v i y)) := by
    intro i j
    have b := ((bUinv i).smul (((bc (hwc j)).smul (hDf i)).add ((bc (hfc i)).smul (hDw j)))).sub
      ((((bc (hfc i)).mul (bc (hwc j))).mul ((bUinv i).pow 2)).smul (bU' i))
    refine b.congr fun x hx ↦ ?_
    rw [(hasFDerivAt_ratio (hfd i x hx) (hwd j x hx) (hUd i x hx)
      (hUne i x (subset_closure hx))).fderiv]
    simp only [div_eq_mul_inv, inv_pow]
  set S : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ ∑ k, v k y with hS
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
    simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, Function.comp_apply]
    field_simp
    ring
  have bG' : BCOn Ω (fderiv ℝ (fun y ↦ S y / θ y - 1)) := by
    have b := (bθinv.smul (BCOn.finset_sum Finset.univ fun k _ ↦ bDv k)).sub
      (((bc (continuousOn_finsetSum Finset.univ fun k _ ↦ hvc k)).mul (bθinv.pow 2)).smul bDθ)
    refine b.congr fun x hx ↦ ?_
    rw [(hGd x hx).fderiv]
    simp only [hS, div_eq_mul_inv, inv_pow]
  have bsq : BCOn Ω (fun x ↦ (∑ k, v k x - θ x) ^ 2) :=
    ((bc (continuousOn_finsetSum _ fun k _ ↦ hvc k)).sub (bc hθc)).pow 2
  have bY : BCOn Ω (dissipIntegrand d₀ d θ w f v) := by
    unfold dissipIntegrand
    exact (bsq.sub ((BCOn.const Ω d₀).mul (bG'.clm_apply bDθ.gradient))).sub
        (BCOn.finset_sum _ fun i _ ↦ BCOn.finset_sum _ fun j _ ↦
          (BCOn.const Ω (d j)).mul ((hgb i j).clm_apply (bDv j).gradient))
  exact bY.integrableOn hΩo hΩb

section Key

open Dockery.Internal.Port3 Dockery.Internal.ALG1 Dockery.Internal.ALG2 Dockery.Proof
  Dockery.Internal.N1

/-- **The dissipation inequality of Theorem C for strong solutions** (as in the proof of
Proposition 4.4.1, with Lemma 4.5.2 as density estimate and the reserve `η = 0.282`;
`Ω = (a, b)`, `m ≥ 0` a.e., normalized `θ`). There is `κ > 0` such that for every `t ≥ 1`,
`κ (∫_Ω (S − θ)² + ∑_{i ≠ 1} ∫_Ω uᵢ |Dθ|²) ≤ ∫_Ω dissipIntegrand`, the integrand being
integrable. As `Dockery.Internal.ThmC.dissipation_key_C`, whose right-hand side `−ℰ'(t)` is
replaced by the integral it equals (`LinfEnergyIdentity`, a.e. in `t`). -/
theorem dissipation_key_linf (h41 : lemma41p 0.282) {Ω : Set E₁} {a b : ℝ} (hab : a < b)
    (hΩ : Ω = {x | a < x 0 ∧ x 0 < b}) {m : E₁ → ℝ}
    (hm_meas : AEStronglyMeasurable m (volume.restrict Ω))
    (hm_bdd : ∃ K : ℝ, ∀ᵐ x ∂(volume.restrict Ω), |m x| ≤ K)
    {N : ℕ} (hN : 2 ≤ N) {d : Fin N → ℝ} (hd_pos : ∀ i, 0 < d i) (hd_mono : StrictMono d)
    {u₀ : Fin N → E₁ → ℝ} (hu₀_cont : ∀ i, ContinuousOn (u₀ i) (closure Ω))
    (hu₀_nonneg : ∀ i, ∀ x ∈ closure Ω, 0 ≤ u₀ i x) (hu₀_ne : ∀ i, ∃ x ∈ closure Ω, u₀ i x ≠ 0)
    {u : Fin N → ℝ → E₁ → ℝ} (hu : Dockery.Linf.IsStrongSolution Ω m d u₀ u)
    {θ : E₁ → ℝ} (hθ : IsSteadyLinf Ω m (d ⟨0, by omega⟩) θ)
    (hθpos : ∀ x ∈ closure Ω, 0 < θ x) (hm0 : ∀ᵐ x ∂(volume.restrict Ω), 0 ≤ m x)
    (hnorm : ∀ x ∈ closure Ω, 20 / 33 ≤ θ x ∧ θ x ≤ Real.exp 0.56 * (20 / 33)) :
    ∃ κ > 0, ∀ t ≥ (1 : ℝ),
      IntegrableOn (dissipIntegrand (d ⟨0, by omega⟩) d θ (weightW (d ⟨0, by omega⟩) d θ)
        (coefF (d ⟨0, by omega⟩) d θ) (fun j ↦ u j t)) Ω ∧
      κ * ((∫ x in Ω, (∑ j, u j t x - θ x) ^ 2) +
        ∑ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin N),
          ∫ x in Ω, u i t x * ‖fderiv ℝ θ x‖ ^ 2) ≤
      ∫ x in Ω, dissipIntegrand (d ⟨0, by omega⟩) d θ (weightW (d ⟨0, by omega⟩) d θ)
        (coefF (d ⟨0, by omega⟩) d θ) (fun j ↦ u j t) x := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  have hM : 1 ≤ M := by omega
  set i₀ : Fin (M + 1) := ⟨0, M.succ_pos⟩ with hi₀
  set i₁ : Fin (M + 1) := ⟨1, by omega⟩ with hi₁
  set d₀ := d i₀ with hd₀def
  have hd₀ : 0 < d₀ := hd_pos _
  have hΩs : IsSmoothConnectedDomain Ω := hΩ ▸ isSmoothConnectedDomain_Ioo_oneDim hab
  have hΩo : IsOpen Ω := hΩs.isOpen
  have hΩb : Bornology.IsBounded Ω := hΩs.isBounded
  have hcpt : IsCompact (closure Ω) := hΩb.isCompact_closure
  have hms : MeasurableSet Ω := hΩo.measurableSet
  have hθc : ContinuousOn θ (closure Ω) := hθ.1
  obtain ⟨bDθ, hθd⟩ := hθ.bcOn_fderiv hΩo hcpt
  obtain ⟨-, -, -, -, hθ1, -⟩ := hθ.data hΩo
  have hω : ∀ x ∈ closure Ω, 0 ≤ omegaOf θ x ∧ omegaOf θ x ≤ 14 / 25 := fun x hx ↦
    omegaOf_mem (hnorm x hx)
  -- facts 1 and 2: a uniform bound and positivity at positive times
  obtain ⟨C, hC⟩ := exists_bound_of_isStrongSolution one_pos hΩs hm_meas hm_bdd hd_pos hu
    hu₀_cont hu₀_nonneg
  have hpos : ∀ j, ∀ t > (0 : ℝ), ∀ x ∈ closure Ω, 0 < u j t x := fun j t ht x hx ↦
    pos_of_isStrongSolution hΩs hm_meas hm_bdd hd_pos hu hu₀_nonneg j (hu₀_ne j) ht hx
  -- the spatial derivative of the solution, continuous on `Ω̄ × (0, ∞)`
  choose Du hDuc hDu using fun j ↦ ((hu j).2.2.2.1).2
  -- the weights and coefficients
  set w := weightW d₀ d θ with hwdef
  set f := coefF d₀ d θ with hfdef
  have hwc : ∀ j, ContinuousOn (w j) (closure Ω) := fun j ↦
    continuousOn_weightW hθc hθpos hω _ d j
  have hw1 : ∀ j, ContDiffOn ℝ 1 (w j) Ω := fun j ↦
    contDiffOn_weightW hθ1 (fun x hx ↦ hθpos x (subset_closure hx))
      (fun x hx ↦ (hω x (subset_closure hx)).2) d₀ d j
  have hf1 : ∀ i, ContDiffOn ℝ 1 (f i) Ω := fun i ↦
    contDiffOn_coefF hθ1 (fun x hx ↦ hθpos x (subset_closure hx))
      (fun x hx ↦ (hω x (subset_closure hx)).2) hd₀.ne' hd_pos i
  have hfc : ∀ i, ContinuousOn (f i) (closure Ω) := fun i ↦
    continuousOn_coefF hθc hθpos hω (Nat.succ_pos M) hd_pos i
  have hwd : ∀ j, ∀ x ∈ Ω, HasFDerivAt (w j) (fderiv ℝ (w j) x) x := fun j x hx ↦
    (((hw1 j).differentiableOn one_ne_zero x hx).differentiableAt (hΩo.mem_nhds hx)).hasFDerivAt
  have hfd : ∀ i, ∀ x ∈ Ω, HasFDerivAt (f i) (fderiv ℝ (f i) x) x := fun i x hx ↦
    (((hf1 i).differentiableOn one_ne_zero x hx).differentiableAt (hΩo.mem_nhds hx)).hasFDerivAt
  have hDw : ∀ j, BCOn Ω (fderiv ℝ (w j)) := fun j ↦
    bcOn_fderiv_weightW hΩo hcpt hθc hθ1 hθpos hω bDθ d₀ d j
  have hDf : ∀ i, BCOn Ω (fderiv ℝ (f i)) := fun i ↦
    bcOn_fderiv_coefF hΩo hcpt hθc hθ1 hθpos hω bDθ hd₀.ne' hd_pos i
  obtain ⟨Wb, hWb0, hWb⟩ := exists_bound_family hcpt hwc
  have hd_le : ∀ k, d₀ ≤ d k := fun k ↦ hd_mono.monotone (Fin.mk_le_mk.2 (Nat.zero_le _))
  have hw1' : ∀ k, ∀ x ∈ closure Ω, 1 ≤ w k x := fun k x hx ↦ by
    have hr := Dockery.Internal.ALG8.rOf_nonneg (hω x hx).1 (hω x hx).2
    have hl : d₀ / d k ≤ 1 := (div_le_one (hd_pos k)).2 (hd_le k)
    exact Real.one_le_exp (mul_nonneg hr (by linarith))
  -- `τ₂ = 1 − d₁/d₂ > 0`
  set τ₁ : ℝ := 1 - d₀ / d i₁ with hτ₁
  have hτ₁pos : 0 < τ₁ := by
    have : d₀ < d i₁ := hd_mono (Fin.mk_lt_mk.2 (by omega))
    have : d₀ / d i₁ < 1 := (div_lt_one (hd_pos _)).2 this
    linarith
  have hτ : ∀ k : Fin (M + 1), k ≠ i₀ → τ₁ ≤ 1 - d₀ / d k := fun k hk ↦ by
    have hk1 : i₁ ≤ k := Fin.mk_le_mk.2 (by
      have : (k : ℕ) ≠ 0 := fun h ↦ hk (Fin.ext h)
      omega)
    have : d₀ / d k ≤ d₀ / d i₁ :=
      div_le_div_of_nonneg_left hd₀.le (hd_pos _) (hd_mono.monotone hk1)
    linarith
  -- constants
  set C' := max C 0 with hC'
  set Ub : ℝ := (M + 1) * (Wb * C') + 1 with hUb
  have hUb : 0 < Ub := by positivity
  set θmax : ℝ := Real.exp 0.56 * (20 / 33) with hθmax
  have hθmax : 0 < θmax := by positivity
  set c₂ : ℝ := 1 / 10000 * d₀ * τ₁ / (Ub * θmax ^ 2) with hc₂
  have hc₂pos : 0 < c₂ := by positivity
  refine ⟨min (1 / 2) c₂, lt_min (by norm_num) hc₂pos, fun t ht ↦ ?_⟩
  have ht0 : (0 : ℝ) < t := lt_of_lt_of_le one_pos ht
  -- the data at time `t`
  set v : Fin (M + 1) → E₁ → ℝ := fun j ↦ u j t with hvdef
  have hvc : ∀ j, ContinuousOn (v j) (closure Ω) := fun j ↦
    continuousOn_slice_of_continuousOn_prod (G := u j) (hu j).1 (mem_Ici.2 ht0.le)
  have hvpos : ∀ j, ∀ x ∈ closure Ω, 0 < v j x := fun j x hx ↦ hpos j t ht0 x hx
  have hvle : ∀ j, ∀ x ∈ closure Ω, v j x ≤ C := fun j x hx ↦ (hC j t ht0.le x hx).2
  have hvD : ∀ j, ∀ x ∈ Ω, HasFDerivAt (v j) (Du j (x, t)) x := fun j x hx ↦
    (hDu j).1 (x, t) ⟨hx, ht0⟩
  have hvd : ∀ j, ∀ x ∈ Ω, HasFDerivAt (v j) (fderiv ℝ (v j) x) x := fun j x hx ↦
    (hvD j x hx).fderiv.symm ▸ hvD j x hx
  have bDv : ∀ j, BCOn Ω (fderiv ℝ (v j)) := fun j ↦ by
    have hc : ContinuousOn (fun x ↦ Du j (x, t)) (closure Ω) :=
      (hDuc j).comp (by fun_prop : Continuous fun x : E₁ ↦ (x, t)).continuousOn
        fun x hx ↦ ⟨hx, ht0⟩
    exact ((BCOn.of_compact hcpt hc).mono subset_closure).congr fun x hx ↦ (hvD j x hx).fderiv
  have hYi : IntegrableOn (dissipIntegrand d₀ d θ w f v) Ω :=
    integrableOn_dissipIntegrand hΩo hΩb d₀ d hθc hθpos hθd bDθ hvc hvpos hvd bDv hwc
      (fun j x _ ↦ weightW_pos _ _ _ _ _) hwd hDw hfc hfd hDf
  refine ⟨hYi, ?_⟩
  -- Lemma 4.5.2 for `S = ∑ uⱼ(t)`
  set S : E₁ → ℝ := fun y ↦ ∑ k, v k y with hSdef
  have hSc : ContinuousOn S (closure Ω) := continuousOn_finsetSum _ fun k _ ↦ hvc k
  have hSpos : ∀ x ∈ closure Ω, 0 < S x := fun x hx ↦
    Finset.sum_pos (fun k _ ↦ hvpos k x hx) Finset.univ_nonempty
  have bDS : BCOn Ω (fderiv ℝ S) :=
    (BCOn.finset_sum Finset.univ fun k _ ↦ bDv k).congr fun x hx ↦
      (HasFDerivAt.fun_sum fun k _ ↦ hvd k x hx).fderiv
  obtain ⟨hZi, hZ⟩ := densityEstimate_integrated_linf hab hΩ hd₀ hθ hθpos hm0 hnorm
    (η := 0.282) (by norm_num) hSc hSpos bDS
  -- the gradient terms
  set gP : Fin (M + 1) → E₁ → ℝ := fun i x ↦ v i x * ‖fderiv ℝ θ x‖ ^ 2 with hgP
  have hgPi : ∀ i, IntegrableOn (gP i) Ω := fun i ↦
    (((BCOn.of_compact hcpt (hvc i)).mono subset_closure).mul (bDθ.norm.pow 2)).integrableOn
      hΩo hΩb
  -- the pointwise inequality
  have hpt : ∀ x ∈ Ω, ((S x - θ x) ^ 2 + d₀ * (0.282 * θ x *
        ‖(S x)⁻¹ • ∇ S x - (θ x)⁻¹ • ∇ θ x‖ ^ 2 -
        (S x - θ x) * ⟪(θ x)⁻¹ • ∇ θ x, (S x)⁻¹ • ∇ S x - (θ x)⁻¹ • ∇ θ x⟫)) +
        c₂ * ∑ i ∈ Finset.univ.erase i₀, gP i x ≤ dissipIntegrand d₀ d θ w f v x := by
    intro x hx
    have hxc : x ∈ closure Ω := subset_closure hx
    have hθx := hθpos x hxc
    have h1 := pointwise_dissipationp (by norm_num) h41 hd_pos hd_mono (hθd x hx) hθx (hω x hxc)
      (fun k ↦ hvd k x hx) (fun k ↦ hvpos k x hxc)
    refine le_trans ?_ h1
    gcongr ?_ + ?_
    · exact le_rfl
    -- `10⁻⁴ d P |h|² ≥ c₂ ∑_{i ≠ 1} uᵢ |Dθ|²`
    set P := meanTau (lamSeq d₀ d) (mmSeq w v x) M with hPdef
    have hU : cumMass (mmSeq w v x) M = ∑ k, w k x * v k x :=
      sum_range_eq_sum_fin (fun k ↦ w k x * v k x)
    have hUpos : 0 < ∑ k, w k x * v k x :=
      Finset.sum_pos (fun k _ ↦ mul_pos (weightW_pos _ _ _ _ _) (hvpos k x hxc))
        Finset.univ_nonempty
    have hUle : ∑ k, w k x * v k x ≤ Ub := by
      have : ∑ k, w k x * v k x ≤ ∑ _k : Fin (M + 1), Wb * C' :=
        Finset.sum_le_sum fun k _ ↦ mul_le_mul (hWb k x hxc)
          ((hvle k x hxc).trans (le_max_left _ _)) (hvpos k x hxc).le hWb0
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
      push_cast at this
      linarith
    have hnum : τ₁ * ∑ i ∈ Finset.univ.erase i₀, v i x ≤
        ∑ k ∈ Finset.range (M + 1), (1 - lamSeq d₀ d k) * mmSeq w v x k := by
      have e : ∑ k ∈ Finset.range (M + 1), (1 - lamSeq d₀ d k) * mmSeq w v x k =
          ∑ k, (1 - d₀ / d k) * (w k x * v k x) := by
        rw [← sum_range_eq_sum_fin (fun k ↦ (1 - d₀ / d k) * (w k x * v k x))]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk : k < M + 1 := Finset.mem_range.1 hk
        rw [lamSeq, mmSeq, extN_of_lt _ hk, extN_of_lt _ hk, extN_of_lt _ hk]
      rw [e, Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
      have h0 : 0 ≤ (1 - d₀ / d i₀) * (w i₀ x * v i₀ x) := by
        rw [hd₀def, div_self hd₀.ne', sub_self, zero_mul]
      refine le_add_of_nonneg_of_le h0 (Finset.sum_le_sum fun k hk ↦ ?_)
      have hk0 := (Finset.mem_erase.1 hk).1
      calc τ₁ * v k x ≤ (1 - d₀ / d k) * (1 * v k x) :=
            by rw [one_mul]; exact mul_le_mul_of_nonneg_right (hτ k hk0) (hvpos k x hxc).le
        _ ≤ (1 - d₀ / d k) * (w k x * v k x) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hw1' k x hxc)
              (hvpos k x hxc).le) (by linarith [hτ k hk0])
    have hP : τ₁ * (∑ i ∈ Finset.univ.erase i₀, v i x) / Ub ≤ P := by
      rw [hPdef, meanTau, hU]
      have hn0 : 0 ≤ τ₁ * ∑ i ∈ Finset.univ.erase i₀, v i x :=
        mul_nonneg hτ₁pos.le (Finset.sum_nonneg fun i _ ↦ (hvpos i x hxc).le)
      calc τ₁ * (∑ i ∈ Finset.univ.erase i₀, v i x) / Ub
          ≤ τ₁ * (∑ i ∈ Finset.univ.erase i₀, v i x) / ∑ k, w k x * v k x :=
            div_le_div_of_nonneg_left hn0 hUpos hUle
        _ ≤ _ := div_le_div_of_nonneg_right hnum hUpos.le
    have hh : ‖fderiv ℝ θ x‖ ^ 2 / θmax ^ 2 ≤ ‖(θ x)⁻¹ • ∇ θ x‖ ^ 2 := by
      have e : ‖(θ x)⁻¹ • ∇ θ x‖ ^ 2 = ‖fderiv ℝ θ x‖ ^ 2 / θ x ^ 2 := by
        rw [norm_smul, norm_inv, Real.norm_of_nonneg hθx.le, gradient,
          LinearIsometryEquiv.norm_map]
        field_simp
      rw [e]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
        (pow_le_pow_left₀ hθx.le (hnorm x hxc).2 2)
    have hsum : ∑ i ∈ Finset.univ.erase i₀, gP i x =
        (∑ i ∈ Finset.univ.erase i₀, v i x) * ‖fderiv ℝ θ x‖ ^ 2 := by
      rw [Finset.sum_mul]
    rw [hsum]
    have hP0 : 0 ≤ P := le_trans (div_nonneg (mul_nonneg hτ₁pos.le
      (Finset.sum_nonneg fun i _ ↦ (hvpos i x hxc).le)) hUb.le) hP
    calc c₂ * ((∑ i ∈ Finset.univ.erase i₀, v i x) * ‖fderiv ℝ θ x‖ ^ 2)
        = 1 / 10000 * d₀ * (τ₁ * (∑ i ∈ Finset.univ.erase i₀, v i x) / Ub) *
            (‖fderiv ℝ θ x‖ ^ 2 / θmax ^ 2) := by
          rw [hc₂]; field_simp
      _ ≤ 1 / 10000 * d₀ * P * ‖(θ x)⁻¹ • ∇ θ x‖ ^ 2 := by
          gcongr
  -- integrate
  have hsumi : IntegrableOn (fun x ↦ ∑ i ∈ Finset.univ.erase i₀, gP i x) Ω :=
    integrable_finsetSum _ fun i _ ↦ hgPi i
  have hlow := setIntegral_mono_on (hZi.add (hsumi.const_mul c₂)) hYi hms hpt
  simp only [Pi.add_apply] at hlow
  rw [integral_add hZi (hsumi.const_mul c₂), integral_const_mul,
    integral_finsetSum _ fun i _ ↦ hgPi i] at hlow
  have hS0 : 0 ≤ ∫ x in Ω, (∑ j, u j t x - θ x) ^ 2 :=
    setIntegral_nonneg hms fun x _ ↦ sq_nonneg _
  have hP0 : 0 ≤ ∑ i ∈ Finset.univ.erase i₀, ∫ x in Ω, u i t x * ‖fderiv ℝ θ x‖ ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ setIntegral_nonneg hms fun x hx ↦
      mul_nonneg (hvpos i x (subset_closure hx)).le (sq_nonneg _)
  have hZ' : 1 / 2 * ∫ x in Ω, (∑ j, u j t x - θ x) ^ 2 ≤ _ := hZ
  have hm1 : min (1 / 2) c₂ * ∫ x in Ω, (∑ j, u j t x - θ x) ^ 2 ≤
      1 / 2 * ∫ x in Ω, (∑ j, u j t x - θ x) ^ 2 :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) hS0
  have hm2 : min (1 / 2) c₂ * ∑ i ∈ Finset.univ.erase i₀,
        ∫ x in Ω, u i t x * ‖fderiv ℝ θ x‖ ^ 2 ≤
      c₂ * ∑ i ∈ Finset.univ.erase i₀, ∫ x in Ω, u i t x * ‖fderiv ℝ θ x‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) hP0
  have hlow' : 1 / 2 * (∫ x in Ω, (∑ j, u j t x - θ x) ^ 2) +
      c₂ * ∑ i ∈ Finset.univ.erase i₀, ∫ x in Ω, u i t x * ‖fderiv ℝ θ x‖ ^ 2 ≤
      ∫ x in Ω, dissipIntegrand d₀ d θ w f v x := (add_le_add_left hZ' _).trans hlow
  rw [mul_add]
  exact (add_le_add hm1 hm2).trans hlow'

end Key

end Dockery.Internal.Linf
