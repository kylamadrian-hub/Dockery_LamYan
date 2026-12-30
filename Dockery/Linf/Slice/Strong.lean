/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.Linf.Slice.Basic
public import Dockery.Linf.Energy.TimeSlice
public import Dockery.Frozen.Linf.Defs.IsStrongSolution
public import ReactionDiffusionLib.GilbargTrudinger.Ch09_StrongSolutions.HasW2pWeakDerivs
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.WeakCalculus
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Spatial slices of strong solutions are `W^{2,2}` functions

For a strong solution of (1.1) (`Dockery.Linf.IsStrongSolution`), each species has a spatial
gradient `Du` that is continuous on `Ω̄ × (0, ∞)`, is the classical spatial derivative inside, and
satisfies `Du · ν = 0` on `∂Ω × (0, ∞)` (from the two classical boundary inequalities). If moreover
`u ∈ W^{2,1}_q(Ω × (a, b))`, `q ≥ 2`, with second spatial derivatives `uxx`, then for a.e.
`r ∈ (a, b)` the slice `u(r, ·)` lies in `W^{2,2}(Ω)` (Gilbarg–Trudinger class `HasW2pWeakDerivs`)
with first derivatives `Du(·, r)` and second derivatives `uxx(·, r)`. This is the form consumed by
Green's formula `Dockery.Internal.Linf.GreenC1`.

The proof slices the space-time weak derivatives
(`Dockery.Internal.Linf.ae_hasWeakLineDerivOn_slice`) and identifies the slice of the first
derivative with the classical one by uniqueness of weak derivatives.

## Main statements

* `Dockery.Internal.Linf.exists_gradient_of_isStrongSolution`: the gradient and the Neumann
  condition.
* `Dockery.Internal.Linf.ae_hasW2pWeakDerivs_slice`: the slices are in `W^{2,2}(Ω)`.

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, revision of 29 December 2026 (bounded measurable `m`), §1, (H).
-/

public section

namespace Dockery.Internal.Linf

open Set Filter Topology MeasureTheory TauCeti TauCeti.PDE
open ReactionDiffusionLib.GilbargTrudinger ReactionDiffusionLib.ParabolicEmbedding
open scoped ENNReal

variable {n N : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)

/-- A linear functional on `ℝⁿ` in coordinates. -/
theorem clm_apply_eq_sum (L : 𝔼 →L[ℝ] ℝ) (v : 𝔼) :
    L v = ∑ i, v i * L (EuclideanSpace.single i 1) := by
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr v]
  simp only [map_sum, map_smul, smul_eq_mul, EuclideanSpace.basisFun_repr,
    EuclideanSpace.basisFun_apply]

/-- **The spatial gradient of a strong solution.** Each species has a gradient `Du` continuous on
`Ω̄ × (0, ∞)`, equal to the classical spatial derivative in `Ω × (0, ∞)`, with `Du · ν = 0` on
`∂Ω × (0, ∞)`. -/
theorem exists_gradient_of_isStrongSolution {Ω : Set 𝔼} {m : 𝔼 → ℝ} {d : Fin N → ℝ}
    {u₀ : Fin N → 𝔼 → ℝ} {u : Fin N → ℝ → 𝔼 → ℝ} (hu : Dockery.Linf.IsStrongSolution Ω m d u₀ u)
    (j : Fin N) :
    ∃ Du : 𝔼 × ℝ → 𝔼 →L[ℝ] ℝ, ContinuousOn Du (closure Ω ×ˢ Ioi 0) ∧
      (∀ X ∈ Ω ×ˢ Ioi 0, HasFDerivAt (fun y ↦ u j X.2 y) (Du X) X.1) ∧
      ∀ X ∈ frontier Ω ×ˢ Ioi 0, Du X (inwardUnitNormal Ω X.1) = 0 := by
  obtain ⟨-, D₁, hD₁c, hD₁d, hD₁b⟩ := (hu j).2.2.2.1
  obtain ⟨-, D₂, hD₂c, hD₂d, hD₂b⟩ := (hu j).2.2.2.2
  have heqΩ : EqOn D₁ D₂ (Ω ×ˢ Ioi 0) := fun X hX ↦ (hD₁d X hX).unique (hD₂d X hX)
  have hcl : closure Ω ×ˢ Ioi (0 : ℝ) ⊆ closure (Ω ×ˢ Ioi 0) := by
    rw [closure_prod_eq]
    exact Set.prod_mono subset_rfl subset_closure
  have heq : EqOn D₁ D₂ (closure Ω ×ˢ Ioi 0) :=
    heqΩ.of_subset_closure hD₁c hD₂c (Set.prod_mono subset_closure subset_rfl) hcl
  refine ⟨D₁, hD₁c, hD₁d, fun X hX ↦ ?_⟩
  have h1 := hD₁b X hX
  have h2 := hD₂b X hX
  have hXc : X ∈ closure Ω ×ˢ Ioi 0 := ⟨frontier_subset_closure hX.1, hX.2⟩
  rw [← heq hXc] at h2
  simp only [map_neg, zero_mul, add_zero] at h1 h2
  linarith

/-! ### Slices -/

/-- A function continuous on the closure of a bounded open set is in every `Lᵖ` there. -/
theorem memLp_of_continuousOn_closure {Ω : Set 𝔼} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {g : 𝔼 → ℝ} (hg : ContinuousOn g (closure Ω)) (p : ℝ≥0∞) : MemLp g p (volume.restrict Ω) := by
  obtain ⟨C, hC⟩ := hΩb.isCompact_closure.exists_bound_of_continuousOn hg
  have : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  exact MemLp.of_bound ((hg.mono subset_closure).aestronglyMeasurable hΩ.measurableSet) C
    ((ae_restrict_iff' hΩ.measurableSet).2 (Eventually.of_forall fun x hx ↦
      hC x (subset_closure hx)))

/-- Slices of a function integrable on a cylinder are integrable for a.e. time. -/
theorem ae_integrableOn_slice {Ω : Set 𝔼} {I : Set ℝ} {f : 𝔼 × ℝ → ℝ}
    (hf : IntegrableOn f (Ω ×ˢ I)) :
    ∀ᵐ r ∂(volume.restrict I), IntegrableOn (fun x ↦ f (x, r)) Ω := by
  rw [IntegrableOn, volume_restrict_prod] at hf
  exact hf.prod_left_ae

/-- Slices of an `L²` function on a cylinder of finite measure are `L²` for a.e. time. -/
theorem ae_memLp_two_slice {Ω : Set 𝔼} {I : Set ℝ} {f : 𝔼 × ℝ → ℝ}
    [IsFiniteMeasure (volume.restrict (Ω ×ˢ I))] (hf : MemLp f 2 (volume.restrict (Ω ×ˢ I))) :
    ∀ᵐ r ∂(volume.restrict I), MemLp (fun x ↦ f (x, r)) 2 (volume.restrict Ω) := by
  have h1 : IntegrableOn f (Ω ×ˢ I) := hf.integrable (by norm_num)
  have h2 : IntegrableOn (fun X ↦ f X ^ 2) (Ω ×ˢ I) := hf.integrable_sq
  filter_upwards [ae_integrableOn_slice h1, ae_integrableOn_slice h2] with r hr1 hr2
  exact (memLp_two_iff_integrable_sq hr1.aestronglyMeasurable).2 hr2

/-- **Slices of a `W^{2,1}_q` function with a classical spatial gradient.** Let
`U ∈ W^{2,1}_q(Ω × (a, b))`, `q ≥ 2`, `0 < a`, with weak derivatives `Ut`, `Ux`, `Uxx`
(`IsW21pSobolev`), let `U` be continuous on `Ω̄ × (0, ∞)` with a spatial gradient `Du` continuous
on `Ω̄ × (0, ∞)` that is the classical spatial derivative in `Ω × (0, ∞)`. Then for a.e.
`r ∈ (a, b)`, `U(r, ·) ∈ W^{2,2}(Ω)` with `DᵢU(r, ·) = Du(·, r)(eᵢ)` and
`DᵢₖU(r, ·) = Uxx i k (·, r)`. -/
theorem ae_hasW2pWeakDerivs_slice {Ω : Set 𝔼} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {a b : ℝ} (ha : 0 < a) {U : ℝ → 𝔼 → ℝ} {Ut : 𝔼 × ℝ → ℝ} {Ux : Fin n → 𝔼 × ℝ → ℝ}
    {Uxx : Fin n → Fin n → 𝔼 × ℝ → ℝ} {q : ℝ} (hq : 2 ≤ q)
    (hW : IsW21pSobolev q (Ω ×ˢ Ioo a b) (fun X ↦ (U X.2 X.1 : ℂ)) (fun X ↦ (Ut X : ℂ))
      (fun i X ↦ (Ux i X : ℂ)) (fun i k X ↦ (Uxx i k X : ℂ)))
    (hUc : ContinuousOn (fun X : 𝔼 × ℝ ↦ U X.2 X.1) (closure Ω ×ˢ Ioi 0))
    {Du : 𝔼 × ℝ → 𝔼 →L[ℝ] ℝ} (hDuc : ContinuousOn Du (closure Ω ×ˢ Ioi 0))
    (hDu : ∀ X ∈ Ω ×ˢ Ioi 0, HasFDerivAt (fun y ↦ U X.2 y) (Du X) X.1) :
    ∀ᵐ r ∂(volume.restrict (Ioo a b)), HasW2pWeakDerivs Ω 2 (U r)
      (fun i x ↦ Du (x, r) (EuclideanSpace.single i 1)) (fun i k x ↦ Uxx i k (x, r)) := by
  have hQ : IsOpen (Ω ×ˢ Ioo a b) := hΩ.prod isOpen_Ioo
  have hfin : IsFiniteMeasure (volume.restrict (Ω ×ˢ Ioo a b)) := by
    rw [volume_restrict_prod]
    have : IsFiniteMeasure (volume.restrict Ω) :=
      isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
    infer_instance
  have hfinΩ : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  have hle : (⟨Ω ×ˢ Ioo a b, hQ⟩ : TopologicalSpace.Opens (𝔼 × ℝ)) ≤
      ⟨interior (Ω ×ˢ Ioo a b), isOpen_interior⟩ :=
    show Ω ×ˢ Ioo a b ⊆ interior (Ω ×ˢ Ioo a b) from hQ.interior_eq.ge
  have hq1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
    rw [ENNReal.one_le_ofReal]; linarith
  have hq2 : (2 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp]
    exact ENNReal.ofReal_le_ofReal hq
  -- real weak derivatives on the cylinder
  have hD1 : ∀ i, HasWeakLineDerivOn volume ⟨Ω ×ˢ Ioo a b, hQ⟩ (fun X ↦ U X.2 X.1) (Ux i)
      (EuclideanSpace.single i 1, 0) := fun i ↦
    hasWeakLineDerivOn_of_ofReal ((hW.2.2.2.2.1 i).mono hle)
  have hD2 : ∀ i k, HasWeakLineDerivOn volume ⟨Ω ×ˢ Ioo a b, hQ⟩ (Ux i) (Uxx i k)
      (EuclideanSpace.single k 1, 0) := fun i k ↦
    hasWeakLineDerivOn_of_ofReal ((hW.2.2.2.2.2.1 i k).mono hle)
  -- integrability of the slices
  have hUxI : ∀ i, IntegrableOn (Ux i) (Ω ×ˢ Ioo a b) := fun i ↦ by
    have h : Integrable (fun x ↦ Ux i x) (volume.restrict (Ω ×ˢ Ioo a b)) := by
      simpa using ((hW.2.1 i).integrable hq1).re
    exact h
  have hUxx2 : ∀ i k, MemLp (Uxx i k) 2 (volume.restrict (Ω ×ˢ Ioo a b)) := fun i k ↦ by
    have h := ((hW.2.2.1 i k).mono_exponent hq2).re
    simpa using h
  have hUxxs : ∀ i k, ∀ᵐ r ∂(volume.restrict (Ioo a b)),
      MemLp (fun x ↦ Uxx i k (x, r)) 2 (volume.restrict Ω) := fun i k ↦
    ae_memLp_two_slice (hUxx2 i k)
  have hcont : ∀ r ∈ Ioo a b, ContinuousOn (U r) (closure Ω) := fun r hr ↦
    hUc.comp (continuous_id.prodMk continuous_const).continuousOn
      fun x hx ↦ ⟨hx, ha.trans hr.1⟩
  have hDcont : ∀ r ∈ Ioo a b, ∀ i,
      ContinuousOn (fun x ↦ Du (x, r) (EuclideanSpace.single i 1)) (closure Ω) :=
    fun r hr i ↦ (hDuc.comp (continuous_id.prodMk continuous_const).continuousOn
      fun x hx ↦ ⟨hx, ha.trans hr.1⟩).clm_apply continuousOn_const
  have hUs : ∀ᵐ r ∂(volume.restrict (Ioo a b)), LocallyIntegrableOn (fun x ↦ U r x) Ω := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    exact ((hcont r hr).mono subset_closure).locallyIntegrableOn hΩ.measurableSet
  -- slices of the weak derivatives
  have hS1 : ∀ i, ∀ᵐ r ∂(volume.restrict (Ioo a b)), HasWeakLineDerivOn volume ⟨Ω, hΩ⟩
      (fun x ↦ U r x) (fun x ↦ Ux i (x, r)) (EuclideanSpace.single i 1) := fun i ↦
    ae_hasWeakLineDerivOn_slice hΩ isOpen_Ioo (hD1 i) hUs
      ((ae_integrableOn_slice (hUxI i)).mono fun r hr ↦ hr.locallyIntegrableOn)
  have hS2 : ∀ i k, ∀ᵐ r ∂(volume.restrict (Ioo a b)), HasWeakLineDerivOn volume ⟨Ω, hΩ⟩
      (fun x ↦ Ux i (x, r)) (fun x ↦ Uxx i k (x, r)) (EuclideanSpace.single k 1) :=
    fun i k ↦ ae_hasWeakLineDerivOn_slice hΩ isOpen_Ioo (hD2 i k)
      ((ae_integrableOn_slice (hUxI i)).mono fun r hr ↦ hr.locallyIntegrableOn)
      ((hUxxs i k).mono fun r hr ↦
        IntegrableOn.locallyIntegrableOn (MemLp.integrable (by norm_num) hr))
  filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_all_iff.2 hS1,
    ae_all_iff.2 fun i ↦ ae_all_iff.2 (hS2 i), ae_all_iff.2 fun i ↦ ae_all_iff.2 (hUxxs i)]
    with r hr h1 h2 h3
  have hr0 : 0 < r := ha.trans hr.1
  have hC : ∀ i, HasWeakLineDerivOn volume ⟨Ω, hΩ⟩ (U r)
      (fun x ↦ Du (x, r) (EuclideanSpace.single i 1)) (EuclideanSpace.single i 1) := fun i ↦
    hasWeakLineDerivOn_of_hasLineDerivAt
      (((hcont r hr).mono subset_closure).locallyIntegrableOn hΩ.measurableSet)
      (((hDcont r hr i).mono subset_closure).locallyIntegrableOn hΩ.measurableSet)
      fun x hx ↦ (hDu (x, r) ⟨hx, hr0⟩).hasLineDerivAt _
  have hae : ∀ i, (fun x ↦ Ux i (x, r)) =ᵐ[volume.restrict Ω]
      fun x ↦ Du (x, r) (EuclideanSpace.single i 1) := fun i ↦ (h1 i).ae_eq (hC i)
  exact ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.hasW2pWeakDerivs_of_hasWeakLineDerivOn
    hΩ (by norm_num) (memLp_of_continuousOn_closure hΩ hΩb (hcont r hr) 2)
    (fun i ↦ memLp_of_continuousOn_closure hΩ hΩb (hDcont r hr i) 2) h3 hC
    fun i k ↦ (h2 i k).congr_ae (hae i)

end Dockery.Internal.Linf
