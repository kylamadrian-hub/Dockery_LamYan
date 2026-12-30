/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.GilbargTrudinger.Ch09_StrongSolutions.HasW2pWeakDerivs
public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain
public import PaperLib.Analysis.ParabolicEllipticSchauder.DefiningBoundary
import ReactionDiffusionLib.LamLou.Internal.ParamDependence.ZeroFlux
import ReactionDiffusionLib.GilbargTrudinger.Internal.Ch09.W2nBridge
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.WeakCalculus
import TauCeti.Analysis.Sobolev.Leibniz
import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomainCharts

/-!
# Green's first identity for the Neumann problem against `C¹` functions

Let `Ω` be a smooth bounded connected domain (or an interval). If `u ∈ W^{2,2}(Ω)` has a
continuous gradient on `Ω̄` with `∂_ν u = 0` at every point of `∂Ω`, and `g` is `C¹` in `Ω`,
continuous on `Ω̄`, with bounded derivative, then
`∫_Ω (g Δu + ∇g · ∇u) = 0`, that is, `∫_Ω g Δu = −∫_Ω ∇g · ∇u`.

This is the form of Green's formula consumed by the proofs of the joint paper (the test functions
there are functions of `θ` and of the solution, `C¹` in `Ω` and continuous on `Ω̄`, with bounded
gradient). The proof is the boundary-layer argument of
`ReactionDiffusionLib.LamLou.Internal.ParamDependence.integral_flux_eq_zero_of_definingFunction`,
with the test function `g` only `C¹` in `Ω` (instead of `W^{2,q}`).

## Main statements

* `Dockery.Internal.Linf.GreenC1`: the identity on `Ω`, as a proposition.
* `Dockery.Internal.Linf.greenC1_of_definingFunction`: it holds when `Ω` has a `C²` defining
  function whose gradient on `∂Ω` is normal.
* `Dockery.Internal.Linf.greenC1_interval`,
  `Dockery.Internal.Linf.greenC1_of_isSmoothBoundedDomain`,
  `Dockery.Internal.Linf.greenC1_of_isSmoothConnectedDomain`.

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, revision of 29 December 2026 (bounded measurable `m`), §2.
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  2nd ed., §7.5.
-/

public section

namespace Dockery.Internal.Linf

open Set Filter Topology MeasureTheory TauCeti.PDE ReactionDiffusionLib.GilbargTrudinger
open ReactionDiffusionLib.LamLou.Internal ReactionDiffusionLib.LamLou.Internal.ParamDependence
open scoped ENNReal

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)

/-- **Green's first identity for the Neumann problem against `C¹` functions** on `Ω`: for
`u ∈ W^{2,2}(Ω)` with continuous gradient on `Ω̄` and `ν · ∇u = 0` on `∂Ω`, and `g` that is `C¹`
in `Ω`, continuous on `Ω̄`, with `‖Dg‖ ≤ B` in `Ω`, `∫_Ω (g Δu + ∇g · ∇u) = 0`. -/
@[expose] def GreenC1 (Ω : Set 𝔼) : Prop :=
  ∀ (u : 𝔼 → ℝ) (Du : Fin n → 𝔼 → ℝ) (D2u : Fin n → Fin n → 𝔼 → ℝ) (g : 𝔼 → ℝ) (B : ℝ),
    HasW2pWeakDerivs Ω 2 u Du D2u → (∀ i, ContinuousOn (Du i) (closure Ω)) →
    (∀ x ∈ frontier Ω, ∑ i, inwardUnitNormal Ω x i * Du i x = 0) →
    ContDiffOn ℝ 1 g Ω → ContinuousOn g (closure Ω) → (∀ x ∈ Ω, ‖fderiv ℝ g x‖ ≤ B) →
    ∫ x in Ω, (g x * ∑ i, D2u i i x +
      ∑ i, fderiv ℝ g x (EuclideanSpace.single i 1) * Du i x) = 0

/-! ### Integrability -/

/-- A function continuous and bounded on a bounded open set is integrable there. -/
theorem integrableOn_of_continuousOn_of_le {Ω : Set 𝔼} (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) {f : 𝔼 → ℝ} (hf : ContinuousOn f Ω) {C : ℝ}
    (hC : ∀ x ∈ Ω, ‖f x‖ ≤ C) : IntegrableOn f Ω := by
  have : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  exact Integrable.of_bound (hf.aestronglyMeasurable hΩ.measurableSet) C
    ((ae_restrict_iff' hΩ.measurableSet).2 (Eventually.of_forall hC))

/-- A partial derivative is bounded by the norm of the derivative. -/
theorem norm_fderiv_single_le {g : 𝔼 → ℝ} {x : 𝔼} {B : ℝ} (h : ‖fderiv ℝ g x‖ ≤ B)
    (i : Fin n) : ‖fderiv ℝ g x (EuclideanSpace.single i 1)‖ ≤ B := by
  calc ‖fderiv ℝ g x (EuclideanSpace.single i 1)‖
      ≤ ‖fderiv ℝ g x‖ * ‖(EuclideanSpace.single i (1 : ℝ) : 𝔼)‖ := (fderiv ℝ g x).le_opNorm _
    _ = ‖fderiv ℝ g x‖ := by simp
    _ ≤ B := h

/-- The partial derivatives of a `C¹` function on an open set are continuous there. -/
theorem continuousOn_fderiv_single {Ω : Set 𝔼} (hΩ : IsOpen Ω) {g : 𝔼 → ℝ}
    (hg : ContDiffOn ℝ 1 g Ω) (i : Fin n) :
    ContinuousOn (fun x ↦ fderiv ℝ g x (EuclideanSpace.single i 1)) Ω :=
  (hg.continuousOn_fderiv_of_isOpen hΩ le_rfl).clm_apply continuousOn_const

/-- `∑ᵢ Dᵢg Dᵢu` is integrable on `Ω` when `g` is `C¹` with bounded derivative and `Du` is
continuous on `Ω̄`. -/
theorem integrableOn_sum_fderiv_mul {Ω : Set 𝔼} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {Du : Fin n → 𝔼 → ℝ} (hDuc : ∀ i, ContinuousOn (Du i) (closure Ω)) {g : 𝔼 → ℝ} {B : ℝ}
    (hgC : ContDiffOn ℝ 1 g Ω) (hgB : ∀ x ∈ Ω, ‖fderiv ℝ g x‖ ≤ B) :
    IntegrableOn (fun x ↦ ∑ i, fderiv ℝ g x (EuclideanSpace.single i 1) * Du i x) Ω := by
  refine integrable_finsetSum _ fun i _ ↦ ?_
  obtain ⟨C, hC⟩ := hΩb.isCompact_closure.exists_bound_of_continuousOn (hDuc i)
  refine integrableOn_of_continuousOn_of_le hΩ hΩb
    ((continuousOn_fderiv_single hΩ hgC i).mul ((hDuc i).mono subset_closure)) (C := B * C)
    fun x hx ↦ ?_
  rw [norm_mul]
  exact mul_le_mul (norm_fderiv_single_le (hgB x hx) i) (hC x (subset_closure hx))
    (norm_nonneg _) ((norm_nonneg _).trans (hgB x hx))

/-! ### The weak identity and the boundary layer -/

/-- **The weak identity** `∫_Ω χ (g Δu + ∇g · ∇u) = −∫_Ω g ∇u · ∇χ` for `χ ∈ C¹` with compact
support in `Ω`, `g` being `C¹` in `Ω` with bounded derivative. -/
theorem setIntegral_mul_flux_eq_of_contDiffOn {Ω : Set 𝔼} (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) {u : 𝔼 → ℝ} {Du : Fin n → 𝔼 → ℝ}
    {D2u : Fin n → Fin n → 𝔼 → ℝ} (hu : HasW2pWeakDerivs Ω 2 u Du D2u)
    (hDuc : ∀ i, ContinuousOn (Du i) (closure Ω)) {g : 𝔼 → ℝ} {B : ℝ}
    (hgC : ContDiffOn ℝ 1 g Ω) (hgc : ContinuousOn g (closure Ω))
    (hgB : ∀ x ∈ Ω, ‖fderiv ℝ g x‖ ≤ B) {χ : 𝔼 → ℝ}
    (hχ : ContDiff ℝ 1 χ) (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ Ω) :
    ∫ x in Ω, χ x * (g x * ∑ i, D2u i i x +
        ∑ i, fderiv ℝ g x (EuclideanSpace.single i 1) * Du i x) =
      -∫ x in Ω, g x * ∑ i, Du i x * fderiv ℝ χ x (EuclideanSpace.single i 1) := by
  set O : TopologicalSpace.Opens 𝔼 := ⟨Ω, hΩ⟩
  have hu' : HasW2pWeakDerivs (O : Set 𝔼) 2 u Du D2u := hu
  have hχΩ : ContinuousOn χ (closure Ω) := hχ.continuous.continuousOn
  have hdχ : ∀ i : Fin n, Continuous fun x ↦ fderiv ℝ χ x (EuclideanSpace.single i 1) :=
    fun i ↦ (hχ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have key : ∀ i, ∫ x in Ω, χ x * (g x * D2u i i x +
      fderiv ℝ g x (EuclideanSpace.single i 1) * Du i x) =
      -∫ x in Ω, g x * Du i x * fderiv ℝ χ x (EuclideanSpace.single i 1) := by
    intro i
    have H := (hasWeakLineDerivOn_D2u hu' i i).contDiffOn_smul_of_ne_zero hgC one_ne_zero
    have k := PrincipalEigen.setIntegral_mul_eq_neg_of_hasWeakLineDerivOn hΩ H hχ hc hs
    simp only [smul_eq_mul] at k
    exact k
  have h2 : ∀ i, MemLp (D2u i i) 2 (volume.restrict Ω) := fun i ↦ hu.2.2.2.1 i i
  have hfin : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  obtain ⟨Cχ, hCχ⟩ := hΩb.isCompact_closure.exists_bound_of_continuousOn hχΩ
  have hiL : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      IntegrableOn (fun x ↦ χ x * (g x * D2u i i x +
        fderiv ℝ g x (EuclideanSpace.single i 1) * Du i x)) Ω := by
    intro i _
    have e1 : IntegrableOn (fun x ↦ (χ x * g x) * D2u i i x) Ω :=
      (PrincipalEigen.memLp_mul_of_continuousOn hΩ hΩb (h2 i) (hχΩ.mul hgc)).integrable
        (by norm_num)
    obtain ⟨C, hC⟩ := hΩb.isCompact_closure.exists_bound_of_continuousOn (hDuc i)
    have e2 : IntegrableOn
        (fun x ↦ χ x * (fderiv ℝ g x (EuclideanSpace.single i 1) * Du i x)) Ω := by
      refine integrableOn_of_continuousOn_of_le hΩ hΩb ((hχΩ.mono subset_closure).mul
        ((continuousOn_fderiv_single hΩ hgC i).mul ((hDuc i).mono subset_closure)))
        (C := Cχ * (B * C)) fun x hx ↦ ?_
      rw [norm_mul, norm_mul]
      exact mul_le_mul (hCχ x (subset_closure hx))
        (mul_le_mul (norm_fderiv_single_le (hgB x hx) i) (hC x (subset_closure hx))
          (norm_nonneg _) ((norm_nonneg _).trans (hgB x hx)))
        (by positivity) ((norm_nonneg _).trans (hCχ x (subset_closure hx)))
    refine (e1.add e2).congr_fun (fun x _ ↦ ?_) hΩ.measurableSet
    simp only [Pi.add_apply]
    ring
  have hiR : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      IntegrableOn (fun x ↦ g x * Du i x * fderiv ℝ χ x (EuclideanSpace.single i 1)) Ω :=
    fun i _ ↦ integrableOn_of_continuousOn_closure hΩb
      ((hgc.mul (hDuc i)).mul (hdχ i).continuousOn)
  have eL : ∫ x in Ω, χ x * (g x * ∑ i, D2u i i x +
        ∑ i, fderiv ℝ g x (EuclideanSpace.single i 1) * Du i x) =
      ∑ i, ∫ x in Ω, χ x * (g x * D2u i i x +
        fderiv ℝ g x (EuclideanSpace.single i 1) * Du i x) := by
    rw [← integral_finsetSum _ hiL]
    congr 1
    ext x
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
  have eR : ∫ x in Ω, g x * ∑ i, Du i x * fderiv ℝ χ x (EuclideanSpace.single i 1) =
      ∑ i, ∫ x in Ω, g x * Du i x * fderiv ℝ χ x (EuclideanSpace.single i 1) := by
    rw [← integral_finsetSum _ hiR]
    congr 1
    ext x
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [eL, eR, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ key i

/-- **Green's identity with vanishing boundary flux, `C¹` test functions.** Let `ρ` be a `C²`
defining function of the bounded open set `Ω`. If `u ∈ W^{2,2}(Ω)` has a continuous gradient on
`Ω̄` with `∇u · ∇ρ = 0` on `∂Ω`, and `g` is `C¹` in `Ω`, continuous on `Ω̄`, with bounded
derivative, then `∫_Ω (g Δu + ∇g · ∇u) = 0`. -/
theorem integral_flux_eq_zero_of_contDiffOn {Ω : Set 𝔼} {ρ : 𝔼 → ℝ} (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (hρ : ContDiff ℝ 2 ρ) (hin : ∀ x ∈ Ω, 0 < ρ x)
    (hout : ∀ x ∉ Ω, ρ x ≤ 0)
    (hgrad : ∀ x ∈ frontier Ω, 0 < ∑ i, (fderiv ℝ ρ x (EuclideanSpace.single i 1)) ^ 2)
    {u : 𝔼 → ℝ} {Du : Fin n → 𝔼 → ℝ} {D2u : Fin n → Fin n → 𝔼 → ℝ}
    (hu : HasW2pWeakDerivs Ω 2 u Du D2u) (hDuc : ∀ i, ContinuousOn (Du i) (closure Ω))
    (hflux : ∀ x ∈ frontier Ω, ∑ i, Du i x * fderiv ℝ ρ x (EuclideanSpace.single i 1) = 0)
    {g : 𝔼 → ℝ} {B : ℝ} (hgC : ContDiffOn ℝ 1 g Ω) (hgc : ContinuousOn g (closure Ω))
    (hgB : ∀ x ∈ Ω, ‖fderiv ℝ g x‖ ≤ B) :
    ∫ x in Ω, (g x * ∑ i, D2u i i x +
      ∑ i, fderiv ℝ g x (EuclideanSpace.single i 1) * Du i x) = 0 := by
  set f : 𝔼 → ℝ := fun x ↦ g x * ∑ i, D2u i i x +
    ∑ i, fderiv ℝ g x (EuclideanSpace.single i 1) * Du i x
  have hf : IntegrableOn f Ω := by
    have hfin : IsFiniteMeasure (volume.restrict Ω) :=
      isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
    have hm : MemLp (fun x ↦ ∑ i, D2u i i x) 2 (volume.restrict Ω) :=
      memLp_finsetSum _ fun i _ ↦ hu.2.2.2.1 i i
    exact ((PrincipalEigen.memLp_mul_of_continuousOn hΩ hΩb hm hgc).integrable
      (by norm_num)).add (integrableOn_sum_fderiv_mul hΩ hΩb hDuc hgC hgB)
  set χ : ℕ → 𝔼 → ℝ := fun k ↦ bdryCutoff ρ (1 / ((k : ℝ) + 1))
  have hρ1 : ContDiff ℝ 1 ρ := hρ.of_le (by norm_num)
  have hεpos : ∀ k : ℕ, (0 : ℝ) < 1 / ((k : ℝ) + 1) := fun k ↦ by positivity
  have heq : ∀ k, ∫ x in Ω, χ k x * f x =
      -∫ x in Ω, g x * ∑ i, Du i x * fderiv ℝ (χ k) x (EuclideanSpace.single i 1) :=
    fun k ↦ setIntegral_mul_flux_eq_of_contDiffOn hΩ hΩb hu hDuc hgC hgc hgB
      (contDiff_bdryCutoff hρ1)
      (hasCompactSupport_bdryCutoff hΩb hρ.continuous hout (hεpos k))
      (tsupport_bdryCutoff_subset_domain hρ.continuous hout (hεpos k))
  have hR := (tendsto_flux_integral hΩ hΩb hρ hin hout hDuc hgc hflux hgrad).neg
  rw [neg_zero] at hR
  have hL : Tendsto (fun k ↦ ∫ x in Ω, χ k x * f x) atTop (𝓝 (∫ x in Ω, f x)) := by
    refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖f x‖)
      (fun k ↦ ((contDiff_bdryCutoff hρ1).continuous.aestronglyMeasurable).mul
        hf.aestronglyMeasurable) hf.norm (fun k ↦ Eventually.of_forall fun x ↦ ?_)
      ((ae_restrict_iff' hΩ.measurableSet).2 (Eventually.of_forall fun x hx ↦ ?_))
    · rw [norm_mul]
      refine mul_le_of_le_one_left (norm_nonneg _) ?_
      rw [Real.norm_eq_abs, abs_of_nonneg bdryCutoff_nonneg]
      exact bdryCutoff_le_one
    · have hρx := hin x hx
      have hev : ∀ᶠ k : ℕ in atTop, 1 / ((k : ℝ) + 1) < ρ x / 2 :=
        (tendsto_order.1 tendsto_one_div_add_atTop_nhds_zero_nat).2 _ (half_pos hρx)
      refine tendsto_const_nhds.congr' (hev.mono fun k hk ↦ ?_)
      simp only [χ]
      rw [bdryCutoff_eq_one (hεpos k) (by linarith), one_mul]
  exact tendsto_nhds_unique hL (hR.congr fun k ↦ (heq k).symm)

/-! ### Domains -/

/-- **`GreenC1` from a defining function**: Green's first identity against `C¹` functions holds
on a bounded open set with a `C²` defining function `ρ` whose gradient on `∂Ω` is a nonzero
multiple of the inward unit normal. -/
theorem greenC1_of_definingFunction {Ω : Set 𝔼} {ρ : 𝔼 → ℝ} (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (hρ : ContDiff ℝ 2 ρ) (hin : ∀ x ∈ Ω, 0 < ρ x)
    (hout : ∀ x ∉ Ω, ρ x ≤ 0)
    (hgrad : ∀ x ∈ frontier Ω, 0 < ∑ i, (fderiv ℝ ρ x (EuclideanSpace.single i 1)) ^ 2)
    (hnormal : ∀ x ∈ frontier Ω, ∃ k : ℝ, ∀ i,
      fderiv ℝ ρ x (EuclideanSpace.single i 1) = k * inwardUnitNormal Ω x i) :
    GreenC1 Ω := by
  intro u Du D2u g B hu hDuc hB hgC hgc hgB
  have hflux : ∀ x ∈ frontier Ω,
      ∑ i, Du i x * fderiv ℝ ρ x (EuclideanSpace.single i 1) = 0 := by
    intro x hx
    obtain ⟨k, hk⟩ := hnormal x hx
    simp only [hk]
    have := hB x hx
    calc ∑ i, Du i x * (k * inwardUnitNormal Ω x i)
        = k * ∑ i, inwardUnitNormal Ω x i * Du i x := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
      _ = 0 := by rw [this, mul_zero]
  exact integral_flux_eq_zero_of_contDiffOn hΩ hΩb hρ hin hout hgrad hu hDuc hflux hgC hgc hgB

/-- **`GreenC1` on smooth bounded domains**, `n ≥ 2`. -/
theorem greenC1_of_isSmoothBoundedDomain (hn : 2 ≤ n) {Ω : Set 𝔼}
    (hΩ : IsSmoothBoundedDomain Ω) : GreenC1 Ω := by
  obtain ⟨ρ, hρ, hpos, hfr, hneg, hgr⟩ := exists_globalSmoothDefiningFunction hn hΩ
  have hΩo : IsOpen Ω := hΩ.isOpen
  have hν : ∀ x ∈ frontier Ω, inwardUnitNormal Ω x = gradient ρ x := fun x hx ↦
    inwardUnitNormal_eq_of_unique (((hgr x hx).2 _).2 rfl)
      fun ν' h ↦ ((hgr x hx).2 ν').1 h
  refine greenC1_of_definingFunction hΩo hΩ.isBounded (hρ.of_le (by simp)) hpos
    (fun x hx ↦ ?_) (fun x hx ↦ ?_) (fun x hx ↦ ⟨1, fun i ↦ ?_⟩)
  · by_cases hc : x ∈ closure Ω
    · exact (hfr x ⟨hc, by rwa [hΩo.interior_eq]⟩).le
    · exact (hneg x hc).le
  · have h1 := (hgr x hx).1
    have : ∑ i, (fderiv ℝ ρ x (EuclideanSpace.single i 1)) ^ 2 = ‖gradient ρ x‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp only [fderiv_single_eq_gradient]
    rw [this, h1]
    norm_num
  · rw [one_mul, hν x hx, fderiv_single_eq_gradient]

/-- **`GreenC1` on an interval** `(a, b) ⊆ ℝ¹`, with the defining function
`ρ(w) = (w₀ − a)(b − w₀)`. -/
theorem greenC1_interval {a b : ℝ} (hab : a < b) :
    GreenC1 {w : EuclideanSpace ℝ (Fin 1) | a < w 0 ∧ w 0 < b} := by
  set Ω := {w : EuclideanSpace ℝ (Fin 1) | a < w 0 ∧ w 0 < b}
  set p : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
  set ρ : EuclideanSpace ℝ (Fin 1) → ℝ := fun w ↦ (p w - a) * (b - p w)
  have hp : ∀ w, p w = w 0 := fun w ↦ rfl
  have hΩo : IsOpen Ω :=
    (isOpen_lt continuous_const p.continuous).inter (isOpen_lt p.continuous continuous_const)
  have hΩb : Bornology.IsBounded Ω := by
    refine (Metric.isBounded_iff_subset_closedBall 0).2 ⟨max |a| |b|, fun w hw ↦ ?_⟩
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sqrt_sq_eq_abs,
      Real.norm_eq_abs, abs_abs]
    rcases hw with ⟨h1, h2⟩
    rw [abs_le]
    constructor
    · linarith [neg_abs_le a, le_max_left |a| |b|]
    · linarith [le_abs_self b, le_max_right |a| |b|]
  have hρd : ∀ w, HasFDerivAt ρ ((p w - a) • (-p) + (b - p w) • p) w := fun w ↦ by
    have h1 : HasFDerivAt (fun w ↦ p w - a) p w := p.hasFDerivAt.sub_const a
    have h2 : HasFDerivAt (fun w ↦ b - p w) (-p) w := p.hasFDerivAt.const_sub b
    exact h1.mul h2
  have hρ' : ∀ w, fderiv ℝ ρ w (EuclideanSpace.single 0 1) = (b - w 0) - (w 0 - a) := by
    intro w
    rw [(hρd w).fderiv]
    simp [p]
    ring
  have hρC : ContDiff ℝ 2 ρ := by
    have := p.contDiff (n := 2)
    exact (this.sub contDiff_const).mul (contDiff_const.sub this)
  have hfr : ∀ x ∈ frontier Ω, x 0 = a ∨ x 0 = b := by
    intro x hx
    have hcl : closure Ω ⊆ {w : EuclideanSpace ℝ (Fin 1) | a ≤ w 0 ∧ w 0 ≤ b} :=
      closure_minimal (fun w hw ↦ ⟨hw.1.le, hw.2.le⟩)
        ((isClosed_le continuous_const p.continuous).inter
          (isClosed_le p.continuous continuous_const))
    have h1 := hcl hx.1
    have h2 : x ∉ Ω := fun h ↦ hx.2 (by rw [hΩo.interior_eq]; exact h)
    by_contra hne
    push Not at hne
    exact h2 ⟨lt_of_le_of_ne h1.1 (Ne.symm hne.1), lt_of_le_of_ne h1.2 hne.2⟩
  refine greenC1_of_definingFunction hΩo hΩb hρC (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    (fun x hx ↦ ?_) (fun x hx ↦ ⟨b - a, fun i ↦ ?_⟩)
  · rcases hx with ⟨h1, h2⟩
    simp only [ρ, hp]
    exact mul_pos (by linarith) (by linarith)
  · simp only [ρ, hp]
    by_cases h1 : a < x 0
    · have h2 : b ≤ x 0 := by
        by_contra h
        exact hx ⟨h1, not_le.1 h⟩
      exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    · exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  · rw [Fin.sum_univ_one, hρ']
    rcases hfr x hx with h | h <;> rw [h] <;> nlinarith
  · have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    rw [hρ']
    rcases hfr x hx with h | h
    · rw [inwardUnitNormal_slab_of_eq_left 0 hab h, h]
      simp
    · rw [inwardUnitNormal_slab_of_eq_right 0 hab h, h]
      simp

/-- **`GreenC1` on every smooth bounded connected domain** (all dimensions). -/
theorem greenC1_of_isSmoothConnectedDomain {Ω : Set 𝔼} (hΩ : IsSmoothConnectedDomain Ω) :
    GreenC1 Ω := by
  obtain ⟨hΩs, hΩc⟩ := isSmoothConnectedDomain_iff.1 hΩ
  rcases Nat.lt_or_ge n 2 with hn | hn
  · interval_cases n
    · intro u Du D2u g B _ _ _ _ _ _
      simp
    · obtain ⟨a, b, hab, rfl⟩ := eq_interval_of_isConnected hΩs.isOpen hΩs.isBounded hΩc
      exact greenC1_interval hab
  · exact greenC1_of_isSmoothBoundedDomain hn hΩs

end Dockery.Internal.Linf
