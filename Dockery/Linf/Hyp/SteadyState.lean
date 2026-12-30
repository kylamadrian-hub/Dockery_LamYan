/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.Linf.Hyp.Green
public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueStrongSolution
public import Mathlib.Analysis.Calculus.Gradient.Basic
import ReactionDiffusionLib.LamLou.Internal.ParamDependence.ZeroFlux
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.WeakCalculus
import ReactionDiffusionLib.LamLou.Internal.StrongMax.Lemma135Main
import ReactionDiffusionLib.GilbargTrudinger.Internal.Ch09.W2nBridge
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# The steady state `θ` for bounded measurable `m`

The hypothesis (H5) of the frozen `_linf` theorems: `θ` is a strong solution of
`d Δθ + θ(m − θ) = 0` in `Ω`, `∂_ν θ = 0` on `∂Ω`, in `∩_{1<p<∞} W^{2,p}(Ω)`, with `θ` and `∇θ`
continuous on `Ω̄` (`LamLou.IsObliqueStrongSolution` with `a = d I`, `b = 0`, `c = m − θ`,
`p = −ν`, `p₀ = 0`, `f = 0`), and `θ > 0` on `Ω̄`. This file derives from it the facts on `θ`
that the proofs of the joint paper use:

* `θ` is `C¹` in `Ω` and its derivative extends continuously to `Ω̄`, with `∂_ν θ = 0` on `∂Ω`;
* the weak form of (1.2): `∫_Ω (G θ(θ − m) + d DG(∇θ)) = 0` for every `G` that is `C¹` in `Ω`,
  continuous on `Ω̄`, with bounded derivative (`integral_green_linf`);
* the bounds of (H5): if `a ≤ m ≤ b` a.e. in `Ω`, then `a ≤ θ ≤ b` on `Ω̄`;
* non-constancy: if `m` is not a.e. constant, then `Dθ(x₀) ≠ 0` for some `x₀ ∈ Ω`;
* invariance under `m =ᵐ m'` and under the rescaling `(θ, m, d) ↦ κ⁻¹ (θ, m, d)`.

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, revision of 29 December 2026 (bounded measurable `m`), §1, (H5), (1.2), §3.1.1.
-/

public section

namespace Dockery.Internal.Linf

open Set Filter Topology MeasureTheory TauCeti TauCeti.PDE ReactionDiffusionLib.LamLou
open ReactionDiffusionLib.GilbargTrudinger ReactionDiffusionLib.LamLou.Internal
open ReactionDiffusionLib.LamLou.Internal.ParamDependence
open scoped ENNReal

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)

/-- **The hypothesis (H5) on `θ`** of the frozen `_linf` theorems (without positivity):
`θ ∈ ∩_{1<p<∞} W^{2,p}(Ω)` is a strong solution of `d Δθ + (m − θ) θ = 0` in `Ω` with
`∂_ν θ = 0` on `∂Ω`, `θ` and `∇θ` continuous on `Ω̄`. -/
abbrev IsSteadyLinf (Ω : Set 𝔼) (m : 𝔼 → ℝ) (d : ℝ) (θ : 𝔼 → ℝ) : Prop :=
  IsObliqueStrongSolution Ω (fun _ ↦ d • (1 : Matrix (Fin n) (Fin n) ℝ)) (fun _ ↦ 0)
    (fun x ↦ m x - θ x) (fun x ↦ -inwardUnitNormal Ω x) (fun _ ↦ 0) θ (fun _ ↦ 0)

/-- The operator `aⁱʲDᵢⱼu + bⁱDᵢu + cu` for `a = d I`, `b = 0` is `d Δu + c u`. -/
theorem strongOp_smul_one_zero (d : ℝ) (c u : 𝔼 → ℝ) (Du : Fin n → 𝔼 → ℝ)
    (D2u : Fin n → Fin n → 𝔼 → ℝ) (x : 𝔼) :
    strongOp (fun _ ↦ d • (1 : Matrix (Fin n) (Fin n) ℝ)) (fun _ ↦ 0) c u Du D2u x =
      d * ∑ i, D2u i i x + c x * u x := by
  simp [strongOp, Matrix.one_apply, Finset.mul_sum]

section Data

variable {Ω : Set (EuclideanSpace ℝ (Fin n))} {m θ : EuclideanSpace ℝ (Fin n) → ℝ} {d : ℝ}

/-- **Unpacking (H5).** The weak derivatives `Dθ`, `D²θ` of `θ`, with `θ ∈ C¹(Ω)`,
`∂ᵢθ = Dᵢθ` in `Ω`, `Dθ` continuous on `Ω̄`, the equation `d Δθ + (m − θ)θ = 0` a.e. in `Ω`, and
`ν · Dθ = 0` on `∂Ω`. -/
theorem IsSteadyLinf.data (hΩ : IsOpen Ω) (hθ : IsSteadyLinf Ω m d θ) :
    ∃ (Dθ : Fin n → 𝔼 → ℝ) (D2θ : Fin n → Fin n → 𝔼 → ℝ),
      (∀ q : ℝ≥0∞, 1 < q → q < ∞ → HasW2pWeakDerivs Ω q θ Dθ D2θ) ∧
      (∀ i, ContinuousOn (Dθ i) (closure Ω)) ∧ ContDiffOn ℝ 1 θ Ω ∧
      (∀ x ∈ Ω, HasFDerivAt θ (∑ i, Dθ i x • EuclideanSpace.proj (𝕜 := ℝ) i) x) ∧
      (∀ x ∈ Ω, ∀ i, fderiv ℝ θ x (EuclideanSpace.single i 1) = Dθ i x) ∧
      (∀ᵐ x ∂(volume.restrict Ω), d * ∑ i, D2θ i i x + (m x - θ x) * θ x = 0) ∧
      ∀ x ∈ frontier Ω, ∑ i, inwardUnitNormal Ω x i * Dθ i x = 0 := by
  obtain ⟨hθc, Dθ, D2θ, hW, hDc, hL, hB⟩ := hθ
  have hW2 := hW 2 (by norm_num) (by norm_num)
  obtain ⟨hC, hD⟩ := PrincipalEigen.contDiffOn_of_hasW2pWeakDerivs hΩ hW2
    (hθc.mono subset_closure) fun i ↦ (hDc i).mono subset_closure
  refine ⟨Dθ, D2θ, hW, hDc, hC, hasFDerivAt_of_hasW2pWeakDerivs hΩ hW2
    (hθc.mono subset_closure) (fun i ↦ (hDc i).mono subset_closure), hD,
    hL.mono fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [strongOp_smul_one_zero] at hx
    linarith
  · have := hB x hx
    simp only [PiLp.neg_apply, neg_mul, Finset.sum_neg_distrib, zero_mul, add_zero,
      neg_eq_zero] at this
    exact this

/-- **`θ ∈ C¹(Ω̄)`.** The derivative of `θ` extends continuously to `Ω̄`, and the extension
annihilates the inward normal on `∂Ω` (`∂_ν θ = 0`). This is the form in which the classical
class `IsObliqueClassicalSolution` supplies the derivative. -/
theorem IsSteadyLinf.exists_fderiv_ext (hΩ : IsOpen Ω) (hθ : IsSteadyLinf Ω m d θ) :
    ∃ Dθ : 𝔼 → 𝔼 →L[ℝ] ℝ, ContinuousOn Dθ (closure Ω) ∧ (∀ x ∈ Ω, HasFDerivAt θ (Dθ x) x) ∧
      ∀ x ∈ frontier Ω, Dθ x (inwardUnitNormal Ω x) = 0 := by
  obtain ⟨Dθ, -, -, hDc, -, hF, -, -, hB⟩ := hθ.data hΩ
  refine ⟨fun x ↦ ∑ i, Dθ i x • EuclideanSpace.proj (𝕜 := ℝ) i,
    continuousOn_finsetSum _ fun i _ ↦ (hDc i).smul continuousOn_const, hF, fun x hx ↦ ?_⟩
  rw [← hB x hx]
  simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul, proj_apply']
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- The derivative of `θ` is bounded in `Ω`. -/
theorem IsSteadyLinf.exists_bound_fderiv (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hθ : IsSteadyLinf Ω m d θ) : ∃ C, ∀ x ∈ Ω, ‖fderiv ℝ θ x‖ ≤ C := by
  obtain ⟨Dθ, hc, hF, -⟩ := hθ.exists_fderiv_ext hΩ
  obtain ⟨C, hC⟩ := hΩb.isCompact_closure.exists_bound_of_continuousOn hc
  exact ⟨C, fun x hx ↦ by rw [(hF x hx).fderiv]; exact hC x (subset_closure hx)⟩

end Data

/-! ### The weak form of (1.2) -/

/-- `Dg(∇θ) = ∑ᵢ ∂ᵢg ∂ᵢθ`. -/
theorem fderiv_apply_gradient {g θ : 𝔼 → ℝ} (x : 𝔼) :
    fderiv ℝ g x (gradient θ x) = ∑ i, fderiv ℝ g x (EuclideanSpace.single i 1) *
      fderiv ℝ θ x (EuclideanSpace.single i 1) := by
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr (gradient θ x)]
  simp only [map_sum, map_smul, smul_eq_mul, EuclideanSpace.basisFun_repr,
    EuclideanSpace.basisFun_apply, fderiv_single_eq_gradient]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

section Weak

variable {Ω : Set (EuclideanSpace ℝ (Fin n))} {m θ : EuclideanSpace ℝ (Fin n) → ℝ} {d : ℝ}

/-- **The weak form of (1.2)** (Green's formula against `θ`): for `G` that is `C¹` in `Ω`,
continuous on `Ω̄`, with bounded derivative, `∫_Ω (G θ(θ − m) + d DG(∇θ)) = 0`; the integrand is
integrable. Same form as the classical `Dockery.Internal.N1.integral_green_steadyState_all`. -/
theorem integral_green_linf (hG : GreenC1 Ω) (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hθ : IsSteadyLinf Ω m d θ) {G : 𝔼 → ℝ} (hGC : ContDiffOn ℝ 1 G Ω)
    (hGc : ContinuousOn G (closure Ω)) {B : ℝ} (hDG : ∀ x ∈ Ω, ‖fderiv ℝ G x‖ ≤ B) :
    IntegrableOn (fun x ↦ G x * (θ x * (θ x - m x)) + d * fderiv ℝ G x (gradient θ x)) Ω ∧
      ∫ x in Ω, (G x * (θ x * (θ x - m x)) + d * fderiv ℝ G x (gradient θ x)) = 0 := by
  obtain ⟨Dθ, D2θ, hW, hDc, -, -, hD, hL, hB⟩ := hθ.data hΩ
  have hW2 := hW 2 (by norm_num) (by norm_num)
  have hgreen := hG θ Dθ D2θ G B hW2 hDc hB hGC hGc hDG
  have hfin : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  have I1 : IntegrableOn (fun x ↦ G x * ∑ i, D2θ i i x) Ω :=
    (PrincipalEigen.memLp_mul_of_continuousOn hΩ hΩb
      (memLp_finsetSum _ fun i _ ↦ hW2.2.2.2.1 i i) hGc).integrable (by norm_num)
  have I2 := integrableOn_sum_fderiv_mul hΩ hΩb hDc hGC hDG
  have hI : IntegrableOn (fun x ↦ d * (G x * ∑ i, D2θ i i x) +
      d * ∑ i, fderiv ℝ G x (EuclideanSpace.single i 1) * Dθ i x) Ω :=
    (I1.const_mul d).add (I2.const_mul d)
  have hae : (fun x ↦ d * (G x * ∑ i, D2θ i i x) +
      d * ∑ i, fderiv ℝ G x (EuclideanSpace.single i 1) * Dθ i x) =ᵐ[volume.restrict Ω]
      fun x ↦ G x * (θ x * (θ x - m x)) + d * fderiv ℝ G x (gradient θ x) := by
    filter_upwards [hL, ae_restrict_mem hΩ.measurableSet] with x hx hxΩ
    rw [fderiv_apply_gradient]
    simp only [hD x hxΩ]
    linear_combination (G x) * hx
  refine ⟨hI.congr hae, ?_⟩
  rw [← integral_congr_ae hae, integral_add (I1.const_mul d) (I2.const_mul d),
    integral_const_mul, integral_const_mul, ← mul_add, ← integral_add I1 I2, hgreen, mul_zero]

/-- **The weak form of (1.2) with `G = ψ(θ)`**: for `ψ ∈ C¹(ℝ)`,
`∫_Ω ψ(θ) θ(θ − m) + d ∫_Ω ψ'(θ) |∇θ|² = 0`, both integrands being integrable. -/
theorem integral_comp_green_linf (hG : GreenC1 Ω) (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (hθ : IsSteadyLinf Ω m d θ) {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ 1 ψ) :
    IntegrableOn (fun x ↦ ψ (θ x) * (θ x * (θ x - m x))) Ω ∧
      IntegrableOn (fun x ↦ deriv ψ (θ x) *
        ∑ i, (fderiv ℝ θ x (EuclideanSpace.single i 1)) ^ 2) Ω ∧
      (∫ x in Ω, ψ (θ x) * (θ x * (θ x - m x))) +
        d * ∫ x in Ω, deriv ψ (θ x) * ∑ i, (fderiv ℝ θ x (EuclideanSpace.single i 1)) ^ 2
        = 0 := by
  have hθc : ContinuousOn θ (closure Ω) := hθ.1
  obtain ⟨-, -, -, -, hC, -⟩ := hθ.data hΩ
  obtain ⟨Cθ, hCθ⟩ := hθ.exists_bound_fderiv hΩ hΩb
  have hψ' : Continuous (deriv ψ) := hψ.continuous_deriv le_rfl
  obtain ⟨Cψ, hCψ⟩ := hΩb.isCompact_closure.exists_bound_of_continuousOn
    (hψ'.comp_continuousOn hθc)
  have hfd : ∀ x ∈ Ω, fderiv ℝ (fun y ↦ ψ (θ y)) x = deriv ψ (θ x) • fderiv ℝ θ x := by
    intro x hx
    have h1 : HasDerivAt ψ (deriv ψ (θ x)) (θ x) :=
      (hψ.differentiable one_ne_zero _).hasDerivAt
    have h2 : HasFDerivAt θ (fderiv ℝ θ x) x :=
      ((hC.differentiableOn one_ne_zero x hx).differentiableAt (hΩ.mem_nhds hx)).hasFDerivAt
    exact (h1.comp_hasFDerivAt x h2).fderiv
  have hGC : ContDiffOn ℝ 1 (fun y ↦ ψ (θ y)) Ω := hψ.comp_contDiffOn hC
  have hGc : ContinuousOn (fun y ↦ ψ (θ y)) (closure Ω) := hψ.continuous.comp_continuousOn hθc
  have hDG : ∀ x ∈ Ω, ‖fderiv ℝ (fun y ↦ ψ (θ y)) x‖ ≤ Cψ * Cθ := fun x hx ↦ by
    rw [hfd x hx, norm_smul]
    exact mul_le_mul (hCψ x (subset_closure hx)) (hCθ x hx) (norm_nonneg _)
      ((norm_nonneg _).trans (hCψ x (subset_closure hx)))
  obtain ⟨hI, hEq⟩ := integral_green_linf hG hΩ hΩb hθ hGC hGc hDG
  have hpt : ∀ x ∈ Ω, fderiv ℝ (fun y ↦ ψ (θ y)) x (gradient θ x) =
      deriv ψ (θ x) * ∑ i, (fderiv ℝ θ x (EuclideanSpace.single i 1)) ^ 2 := fun x hx ↦ by
    rw [hfd x hx, smul_apply, smul_eq_mul, fderiv_apply_gradient]
    simp only [sq]
  have hIB : IntegrableOn (fun x ↦ deriv ψ (θ x) *
      ∑ i, (fderiv ℝ θ x (EuclideanSpace.single i 1)) ^ 2) Ω := by
    refine integrableOn_of_continuousOn_of_le hΩ hΩb ((hψ'.comp_continuousOn
      (hθc.mono subset_closure)).mul (continuousOn_finsetSum _ fun i _ ↦
        (continuousOn_fderiv_single hΩ hC i).pow 2)) (C := Cψ * (n * Cθ ^ 2)) fun x hx ↦ ?_
    rw [norm_mul]
    refine mul_le_mul (hCψ x (subset_closure hx)) ?_ (norm_nonneg _)
      ((norm_nonneg _).trans (hCψ x (subset_closure hx)))
    refine (norm_sum_le _ _).trans ?_
    calc ∑ i, ‖(fderiv ℝ θ x (EuclideanSpace.single i 1)) ^ 2‖ ≤ ∑ _i : Fin n, Cθ ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [norm_pow]
          exact pow_le_pow_left₀ (norm_nonneg _) (norm_fderiv_single_le (hCθ x hx) i) 2
      _ = n * Cθ ^ 2 := by simp
  have hae : (fun x ↦ ψ (θ x) * (θ x * (θ x - m x)) +
      d * fderiv ℝ (fun y ↦ ψ (θ y)) x (gradient θ x)) =ᵐ[volume.restrict Ω]
      fun x ↦ ψ (θ x) * (θ x * (θ x - m x)) +
        d * (deriv ψ (θ x) * ∑ i, (fderiv ℝ θ x (EuclideanSpace.single i 1)) ^ 2) := by
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx
    rw [hpt x hx]
  have hI' := hI.congr hae
  have hIA : IntegrableOn (fun x ↦ ψ (θ x) * (θ x * (θ x - m x))) Ω := by
    refine IntegrableOn.congr_fun (hI'.sub (hIB.const_mul d)) (fun x _ ↦ ?_)
      hΩ.measurableSet
    simp only [Pi.sub_apply]
    ring
  refine ⟨hIA, hIB, ?_⟩
  rw [integral_congr_ae hae, integral_add hIA (hIB.const_mul d), integral_const_mul] at hEq
  exact hEq

end Weak

/-! ### Bounds on `θ` from a.e. bounds on `m` -/

/-- A nonempty open set is not null: if a.e. point of `Ω` lies outside the open set `U ⊆ Ω`,
then `U` is empty. -/
theorem eq_empty_of_ae_notMem {Ω U : Set 𝔼} (hU : IsOpen U) (hUΩ : U ⊆ Ω)
    (h : ∀ᵐ x ∂(volume.restrict Ω), x ∉ U) : U = ∅ := by
  have h0 : volume.restrict Ω U = 0 := by
    rw [ae_iff] at h
    simpa using h
  rw [Measure.restrict_apply hU.measurableSet, inter_eq_left.2 hUΩ] at h0
  by_contra hne
  exact (hU.measure_pos volume (nonempty_iff_ne_empty.2 hne)).ne' h0

section Bounds

variable {Ω : Set (EuclideanSpace ℝ (Fin n))} {m θ : EuclideanSpace ℝ (Fin n) → ℝ} {d : ℝ}

/-- **Upper bound (H5)**: if `m ≤ b` a.e. in `Ω`, then `θ ≤ b` on `Ω̄`. The test function is
`G = h(θ − b)`, `h` the smooth transition from `0` to `1`. -/
theorem le_of_ae_le_linf (hG : GreenC1 Ω) (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hθ : IsSteadyLinf Ω m d θ) (hd : 0 < d) (hpos : ∀ x ∈ closure Ω, 0 < θ x) {b : ℝ}
    (hm : ∀ᵐ x ∂(volume.restrict Ω), m x ≤ b) : ∀ x ∈ closure Ω, θ x ≤ b := by
  have hθc : ContinuousOn θ (closure Ω) := hθ.1
  set ψ : ℝ → ℝ := fun s ↦ Real.smoothTransition (s - b)
  have hψ : ContDiff ℝ 1 ψ := Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
  obtain ⟨hIA, -, hEq⟩ := integral_comp_green_linf hG hΩ hΩb hθ hψ
  have hψ' : ∀ s, 0 ≤ deriv ψ s := fun s ↦ by
    simp only [ψ, deriv_comp_sub_const]
    exact Real.smoothTransition.monotone.deriv_nonneg
  have hB : 0 ≤ ∫ x in Ω, deriv ψ (θ x) *
      ∑ i, (fderiv ℝ θ x (EuclideanSpace.single i 1)) ^ 2 :=
    integral_nonneg fun x ↦ mul_nonneg (hψ' _) (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
  have hAnn : 0 ≤ᵐ[volume.restrict Ω] fun x ↦ ψ (θ x) * (θ x * (θ x - m x)) := by
    filter_upwards [hm, ae_restrict_mem hΩ.measurableSet] with x hx hxΩ
    have hθx := hpos x (subset_closure hxΩ)
    by_cases hb : θ x ≤ b
    · simp [ψ, Real.smoothTransition.zero_of_nonpos (by linarith : θ x - b ≤ 0)]
    · exact mul_nonneg (Real.smoothTransition.nonneg _)
        (mul_nonneg hθx.le (by linarith [not_le.1 hb]))
  have hdB := mul_nonneg hd.le hB
  have hA0 : ∫ x in Ω, ψ (θ x) * (θ x * (θ x - m x)) = 0 :=
    le_antisymm (by linarith) (integral_nonneg_of_ae hAnn)
  have hz := (integral_eq_zero_iff_of_nonneg_ae hAnn hIA).1 hA0
  set U := Ω ∩ θ ⁻¹' Ioi b
  have hU : IsOpen U := (hθc.mono subset_closure).isOpen_inter_preimage hΩ isOpen_Ioi
  have hUe : U = ∅ := by
    refine eq_empty_of_ae_notMem hU inter_subset_left ?_
    filter_upwards [hz, hm] with x hx hmx
    rintro ⟨hxΩ, hxb⟩
    have hθx := hpos x (subset_closure hxΩ)
    have hxb' : b < θ x := hxb
    have : 0 < ψ (θ x) * (θ x * (θ x - m x)) :=
      mul_pos (Real.smoothTransition.pos_of_pos (sub_pos.2 hxb')) (mul_pos hθx (by linarith))
    exact this.ne' hx
  have hΩle : ∀ x ∈ Ω, θ x ≤ b := fun x hx ↦ by
    by_contra h
    have : x ∈ U := ⟨hx, not_le.1 h⟩
    rw [hUe] at this
    exact this
  exact le_on_closure hΩle hθc continuousOn_const

/-- **Lower bound (H5)**: if `a ≤ m` a.e. in `Ω`, then `a ≤ θ` on `Ω̄`. The test function is
`G = h(a − θ)`, `h` the smooth transition from `0` to `1`. -/
theorem le_of_le_ae_linf (hG : GreenC1 Ω) (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hθ : IsSteadyLinf Ω m d θ) (hd : 0 < d) (hpos : ∀ x ∈ closure Ω, 0 < θ x) {a : ℝ}
    (hm : ∀ᵐ x ∂(volume.restrict Ω), a ≤ m x) : ∀ x ∈ closure Ω, a ≤ θ x := by
  have hθc : ContinuousOn θ (closure Ω) := hθ.1
  set ψ : ℝ → ℝ := fun s ↦ Real.smoothTransition (a - s)
  have hψ : ContDiff ℝ 1 ψ := Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)
  obtain ⟨hIA, -, hEq⟩ := integral_comp_green_linf hG hΩ hΩb hθ hψ
  have hψ' : ∀ s, deriv ψ s ≤ 0 := fun s ↦ by
    simp only [ψ, deriv_comp_const_sub, neg_nonpos]
    exact Real.smoothTransition.monotone.deriv_nonneg
  have hB : ∫ x in Ω, deriv ψ (θ x) *
      ∑ i, (fderiv ℝ θ x (EuclideanSpace.single i 1)) ^ 2 ≤ 0 := by
    have := integral_nonneg (μ := volume.restrict Ω) (f := fun x ↦ -(deriv ψ (θ x) *
      ∑ i, (fderiv ℝ θ x (EuclideanSpace.single i 1)) ^ 2)) fun x ↦ neg_nonneg.2
      (mul_nonpos_of_nonpos_of_nonneg (hψ' (θ x))
        (Finset.sum_nonneg fun i _ ↦ sq_nonneg (fderiv ℝ θ x (EuclideanSpace.single i 1))))
    rwa [integral_neg, neg_nonneg] at this
  have hAnn : 0 ≤ᵐ[volume.restrict Ω] fun x ↦ -(ψ (θ x) * (θ x * (θ x - m x))) := by
    filter_upwards [hm, ae_restrict_mem hΩ.measurableSet] with x hx hxΩ
    have hθx := hpos x (subset_closure hxΩ)
    by_cases ha : a ≤ θ x
    · simp [ψ, Real.smoothTransition.zero_of_nonpos (by linarith : a - θ x ≤ 0)]
    · rw [Pi.zero_apply, neg_nonneg]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.smoothTransition.nonneg _)
        (mul_nonpos_of_nonneg_of_nonpos hθx.le (by linarith [not_le.1 ha]))
  have hdB := mul_nonpos_of_nonneg_of_nonpos hd.le hB
  have hA0 : ∫ x in Ω, -(ψ (θ x) * (θ x * (θ x - m x))) = 0 := by
    rw [integral_neg]
    exact le_antisymm (by linarith) (by
      have := integral_nonneg_of_ae hAnn
      rwa [integral_neg] at this)
  have hz := (integral_eq_zero_iff_of_nonneg_ae hAnn hIA.neg).1 hA0
  set U := Ω ∩ θ ⁻¹' Iio a
  have hU : IsOpen U := (hθc.mono subset_closure).isOpen_inter_preimage hΩ isOpen_Iio
  have hUe : U = ∅ := by
    refine eq_empty_of_ae_notMem hU inter_subset_left ?_
    filter_upwards [hz, hm] with x hx hmx
    rintro ⟨hxΩ, hxa⟩
    have hθx := hpos x (subset_closure hxΩ)
    have hxa' : θ x < a := hxa
    have : 0 < -(ψ (θ x) * (θ x * (θ x - m x))) := by
      rw [neg_pos]
      exact mul_neg_of_pos_of_neg (Real.smoothTransition.pos_of_pos (sub_pos.2 hxa'))
        (mul_neg_of_pos_of_neg hθx (by linarith))
    exact this.ne' hx
  have hΩle : ∀ x ∈ Ω, a ≤ θ x := fun x hx ↦ by
    by_contra h
    have : x ∈ U := ⟨hx, not_le.1 h⟩
    rw [hUe] at this
    exact this
  exact le_on_closure hΩle continuousOn_const hθc

/-- **(H5), last sentence**: if `a ≤ m ≤ b` a.e. in `Ω`, then `a ≤ θ ≤ b` on `Ω̄`. -/
theorem mem_Icc_of_ae_mem_Icc_linf (hG : GreenC1 Ω) (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (hθ : IsSteadyLinf Ω m d θ) (hd : 0 < d)
    (hpos : ∀ x ∈ closure Ω, 0 < θ x) {a b : ℝ}
    (hm : ∀ᵐ x ∂(volume.restrict Ω), a ≤ m x ∧ m x ≤ b) :
    ∀ x ∈ closure Ω, a ≤ θ x ∧ θ x ≤ b := fun x hx ↦
  ⟨le_of_le_ae_linf hG hΩ hΩb hθ hd hpos (hm.mono fun _ h ↦ h.1) x hx,
    le_of_ae_le_linf hG hΩ hΩb hθ hd hpos (hm.mono fun _ h ↦ h.2) x hx⟩

end Bounds

/-! ### Non-constancy -/

/-- **A resource that is not a.e. constant gives `Dθ ≠ 0` somewhere.** If `θ > 0` satisfies
(H5) on a connected open `Ω` and `m` is not a.e. constant on `Ω`, then `Dθ(x₀) ≠ 0` for some
`x₀ ∈ Ω`. Same conclusion as the classical `Dockery.Proof.exists_fderiv_ne_zero_of_nonconstant`.
If `Dθ ≡ 0`, then `θ ≡ c > 0`, its weak Hessian vanishes a.e., and the equation gives
`(m − c) c = 0` a.e. -/
theorem exists_fderiv_ne_zero_linf {Ω : Set 𝔼} (hΩ : IsOpen Ω) (hΩc : IsPreconnected Ω)
    {m θ : 𝔼 → ℝ} {d : ℝ} (hθ : IsSteadyLinf Ω m d θ) (hpos : ∀ x ∈ closure Ω, 0 < θ x)
    (hm_nc : ¬ ∃ c : ℝ, m =ᵐ[volume.restrict Ω] fun _ ↦ c) :
    ∃ x₀ ∈ Ω, fderiv ℝ θ x₀ ≠ 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨Dθ, D2θ, hW, -, hC, -, hD, hL, -⟩ := hθ.data hΩ
  rcases Ω.eq_empty_or_nonempty with hE | ⟨x₁, hx₁⟩
  · refine hm_nc ⟨0, ?_⟩
    rw [hE, Measure.restrict_empty, ae_zero]
    exact Filter.eventually_bot
  have hθeq : ∀ x ∈ Ω, θ x = θ x₁ := fun x hx ↦
    hΩ.is_const_of_fderiv_eq_zero hΩc (hC.differentiableOn one_ne_zero) (fun z hz ↦ hcon z hz)
      hx hx₁
  have hD0 : ∀ x ∈ Ω, ∀ i, Dθ i x = 0 := fun x hx i ↦ by
    rw [← hD x hx i, hcon x hx, zero_apply]
  set O : TopologicalSpace.Opens 𝔼 := ⟨Ω, hΩ⟩
  have hW' : HasW2pWeakDerivs (O : Set 𝔼) 2 θ Dθ D2θ := hW 2 (by norm_num) (by norm_num)
  have hD2 : ∀ i, D2θ i i =ᵐ[volume.restrict Ω] 0 := fun i ↦ by
    have h1 := hasWeakLineDerivOn_D2u hW' i i
    have h0 : HasWeakLineDerivOn volume O (Dθ i) 0 (EuclideanSpace.single i 1) :=
      hasWeakLineDerivOn_zero.congr_ae ((ae_restrict_iff' hΩ.measurableSet).2
        (Eventually.of_forall fun x hx ↦ (hD0 x hx i).symm))
    exact h1.ae_eq h0
  have hsum : ∀ᵐ x ∂(volume.restrict Ω), ∑ i, D2θ i i x = 0 :=
    (ae_all_iff.2 hD2).mono fun x hx ↦ Finset.sum_eq_zero fun i _ ↦ hx i
  have hc : 0 < θ x₁ := hpos x₁ (subset_closure hx₁)
  apply hm_nc
  refine ⟨θ x₁, ?_⟩
  filter_upwards [hL, hsum, ae_restrict_mem hΩ.measurableSet] with x hx hs hxΩ
  rw [hs, hθeq x hxΩ, mul_zero, zero_add] at hx
  rcases mul_eq_zero.1 hx with h | h
  · linarith
  · linarith

/-! ### Invariance -/

section Invariance

variable {Ω : Set (EuclideanSpace ℝ (Fin n))} {m θ : EuclideanSpace ℝ (Fin n) → ℝ} {d : ℝ}

/-- (H5) depends on `m` only through its class modulo null sets in `Ω`. -/
theorem IsSteadyLinf.congr_ae (hθ : IsSteadyLinf Ω m d θ) {m' : 𝔼 → ℝ}
    (hmm : m =ᵐ[volume.restrict Ω] m') : IsSteadyLinf Ω m' d θ := by
  obtain ⟨hθc, Dθ, D2θ, hW, hDc, hL, hB⟩ := hθ
  refine ⟨hθc, Dθ, D2θ, hW, hDc, ?_, hB⟩
  filter_upwards [hL, hmm] with x hx hmx
  rw [strongOp_smul_one_zero] at hx ⊢
  rw [← hmx]
  exact hx

/-- The weak derivatives scale linearly. -/
theorem hasW2pWeakDerivs_const_mul {q : ℝ≥0∞} {u : 𝔼 → ℝ} {Du : Fin n → 𝔼 → ℝ}
    {D2u : Fin n → Fin n → 𝔼 → ℝ} (h : HasW2pWeakDerivs Ω q u Du D2u) (c : ℝ) :
    HasW2pWeakDerivs Ω q (fun x ↦ c * u x) (fun i x ↦ c * Du i x)
      (fun i j x ↦ c * D2u i j x) := by
  obtain ⟨h1, hu, hDu, hD2u, hw1, hw2⟩ := h
  refine ⟨h1, hu.const_mul c, fun i ↦ (hDu i).const_mul c, fun i j ↦ (hD2u i j).const_mul c,
    fun φ hφ hc hs i ↦ ?_, fun φ hφ hc hs i j ↦ ?_⟩
  · have e1 : ∫ x in Ω, φ x * (c * Du i x) = c * ∫ x in Ω, φ x * Du i x := by
      rw [← integral_const_mul]; congr 1; ext x; ring
    have e2 : ∫ x in Ω, c * u x * fderiv ℝ φ x (EuclideanSpace.single i 1) =
        c * ∫ x in Ω, u x * fderiv ℝ φ x (EuclideanSpace.single i 1) := by
      rw [← integral_const_mul]; congr 1; ext x; ring
    rw [e1, e2, hw1 φ hφ hc hs i]
    ring
  · have e1 : ∫ x in Ω, φ x * (c * D2u i j x) = c * ∫ x in Ω, φ x * D2u i j x := by
      rw [← integral_const_mul]; congr 1; ext x; ring
    have e2 : ∫ x in Ω, c * u x * iteratedFDeriv ℝ 2 φ x
          ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] =
        c * ∫ x in Ω, u x * iteratedFDeriv ℝ 2 φ x
          ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] := by
      rw [← integral_const_mul]; congr 1; ext x; ring
    rw [e1, e2, hw2 φ hφ hc hs i j]

/-- **Rescaling (H5)**: `κ⁻¹ θ` solves (1.2) with `(κ⁻¹ m, κ⁻¹ d)`. As the classical
`Dockery.Proof.isPositiveSteadyState_rescale` (positivity of `κ` is not needed here). -/
theorem IsSteadyLinf.rescale (κ : ℝ) (hθ : IsSteadyLinf Ω m d θ) :
    IsSteadyLinf Ω (fun x ↦ κ⁻¹ * m x) (κ⁻¹ * d) (fun x ↦ κ⁻¹ * θ x) := by
  obtain ⟨hθc, Dθ, D2θ, hW, hDc, hL, hB⟩ := hθ
  refine ⟨continuousOn_const.mul hθc, fun i x ↦ κ⁻¹ * Dθ i x, fun i j x ↦ κ⁻¹ * D2θ i j x,
    fun q h1 h2 ↦ hasW2pWeakDerivs_const_mul (hW q h1 h2) _,
    fun i ↦ continuousOn_const.mul (hDc i), ?_, fun x hx ↦ ?_⟩
  · filter_upwards [hL] with x hx
    rw [strongOp_smul_one_zero] at hx ⊢
    rw [← Finset.mul_sum]
    linear_combination κ⁻¹ ^ 2 * hx
  · have h := hB x hx
    simp only [PiLp.neg_apply, neg_mul, Finset.sum_neg_distrib, zero_mul, add_zero,
      neg_eq_zero] at h ⊢
    simp_rw [mul_left_comm _ κ⁻¹, ← Finset.mul_sum, h, mul_zero]

/-- The hypotheses (H2) on `m` are invariant under `m ↦ κ⁻¹ m`, `κ > 0`: a.e. strong
measurability, essential boundedness and "not a.e. constant". -/
theorem hm_rescale {κ : ℝ} (hκ : 0 < κ) (hm_meas : AEStronglyMeasurable m (volume.restrict Ω))
    (hm_bdd : ∃ K : ℝ, ∀ᵐ x ∂(volume.restrict Ω), |m x| ≤ K)
    (hm_nc : ¬ ∃ c : ℝ, m =ᵐ[volume.restrict Ω] fun _ ↦ c) :
    AEStronglyMeasurable (fun x ↦ κ⁻¹ * m x) (volume.restrict Ω) ∧
      (∃ K : ℝ, ∀ᵐ x ∂(volume.restrict Ω), |κ⁻¹ * m x| ≤ K) ∧
      ¬ ∃ c : ℝ, (fun x ↦ κ⁻¹ * m x) =ᵐ[volume.restrict Ω] fun _ ↦ c := by
  refine ⟨hm_meas.const_mul _, ?_, ?_⟩
  · obtain ⟨K, hK⟩ := hm_bdd
    refine ⟨κ⁻¹ * K, hK.mono fun x hx ↦ ?_⟩
    rw [abs_mul, abs_of_pos (inv_pos.2 hκ)]
    exact mul_le_mul_of_nonneg_left hx (inv_pos.2 hκ).le
  · rintro ⟨c, hc⟩
    refine hm_nc ⟨κ * c, hc.mono fun x hx ↦ ?_⟩
    simp only at hx ⊢
    rw [← hx]
    field_simp

end Invariance

end Dockery.Internal.Linf
