/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.NestedGroups.Entropy.ParametricIntegral
public import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Time slices of a function with a weak time derivative

Let `Ω ⊆ ℝⁿ` be open and bounded, `a < b`, and let `g(t, x)` be jointly continuous on
`J × Ω̄` for an open `J ⊇ [a, b]`. If `gt ∈ L¹(Ω × (a, b))` is the weak derivative of `g` in the
time direction on `Ω × (a, b)`, then for almost every `x ∈ Ω` the slice `t ↦ g(t, x)` is the
primitive of `t ↦ gt(x, t)` on `[a, b]`:
`g(t, x) = g(a, x) + ∫_a^t gt(x, r) dr` for all `t ∈ [a, b]`.

This is the absolute continuity in time that a `W^{2,1}_q` function has (only the weak time
derivative and its integrability are used). The proof pairs `g` with a fixed test function `ψ(x)`
in space: `t ↦ ∫_Ω ψ g(t, ·)` has the weak derivative `t ↦ ∫_Ω ψ gt(·, t)` (Fubini), hence is
its primitive (fundamental theorem of calculus for weak derivatives on an interval). The
fundamental lemma of the calculus of variations in `x` gives the slice identity at each fixed
`t`, for a.e. `x`; rational times and continuity give it for all `t` at once.

## Main statements

* `Dockery.Internal.Linf.hasWeakLineDerivOn_of_ofReal`: a complex weak derivative of real
  functions (the form of `IsW21pSobolev`) is a real weak derivative.
* `Dockery.Internal.Linf.hasWeakLineDerivOn_pairing`: the spatial pairing with a test function.
* `Dockery.Internal.Linf.ae_eq_add_integral_of_hasWeakLineDerivOn`: the slice identity.

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, revision of 29 December 2026 (bounded measurable `m`), §1, (H) (strong solutions,
  `uᵢ ∈ W^{2,1}_p`).
-/

public section

namespace Dockery.Internal.Linf

open Set Filter Topology MeasureTheory TauCeti
open scoped ContDiff Distributions

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)

/-! ### Real weak derivatives from complex ones -/

/-- A complex weak derivative of the complexifications of real functions is a real weak
derivative. -/
theorem hasWeakLineDerivOn_of_ofReal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] {μ : Measure E} {Ω : TopologicalSpace.Opens E} {u u' : E → ℝ} {v : E}
    (h : HasWeakLineDerivOn μ Ω (fun x ↦ (u x : ℂ)) (fun x ↦ (u' x : ℂ)) v) :
    HasWeakLineDerivOn μ Ω u u' v := by
  refine hasWeakLineDerivOn_iff_testFunction.2 ⟨inferInstance, fun x hx ↦ ?_, fun x hx ↦ ?_,
    fun φ ↦ ?_⟩
  · obtain ⟨s, hs, hi⟩ := h.locallyIntegrableOn x hx
    exact ⟨s, hs, by simpa using hi.re⟩
  · obtain ⟨s, hs, hi⟩ := h.locallyIntegrableOn_deriv x hx
    exact ⟨s, hs, by simpa using hi.re⟩
  · have hφ := h.integral_lineDeriv_smul_eq_neg_integral_smul φ
    simp only [Complex.real_smul, ← Complex.ofReal_mul] at hφ
    simp only [smul_eq_mul]
    exact_mod_cast hφ

/-! ### Cylinders and product test functions -/

/-- Lebesgue measure on a cylinder `Ω × I` is the product of the restricted measures. -/
theorem volume_restrict_prod (Ω : Set 𝔼) (I : Set ℝ) :
    volume.restrict (Ω ×ˢ I) = (volume.restrict Ω).prod (volume.restrict I) := by
  rw [Measure.volume_eq_prod, Measure.prod_restrict]

/-- Fubini on a cylinder, with time as the outer variable. -/
theorem integral_eq_setIntegral_setIntegral {Ω : Set 𝔼} {I : Set ℝ} {f : 𝔼 × ℝ → ℝ}
    (hf : IntegrableOn f (Ω ×ˢ I)) (h0 : ∀ X, X ∉ Ω ×ˢ I → f X = 0) :
    ∫ X, f X = ∫ t in I, ∫ x in Ω, f (x, t) := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h0, volume_restrict_prod]
  rw [IntegrableOn, volume_restrict_prod] at hf
  exact integral_prod_symm f hf

/-- The support of `ψ(x) η(t)` lies in `tsupport ψ × tsupport η`. -/
theorem tsupport_mul_test_subset (ψ : 𝔼 → ℝ) (η : ℝ → ℝ) :
    tsupport (fun X : 𝔼 × ℝ ↦ ψ X.1 * η X.2) ⊆ tsupport ψ ×ˢ tsupport η := by
  refine closure_minimal (fun X hX ↦ ?_) ((isClosed_tsupport ψ).prod (isClosed_tsupport η))
  have h := Function.mem_support.1 hX
  exact ⟨subset_tsupport _ (left_ne_zero_of_mul h), subset_tsupport _ (right_ne_zero_of_mul h)⟩

/-- The time derivative of a product test function `ψ(x) η(t)`. -/
theorem lineDeriv_mul_test {ψ : 𝔼 → ℝ} {η : ℝ → ℝ} (hη : Differentiable ℝ η) (X : 𝔼 × ℝ) :
    lineDeriv ℝ (fun X : 𝔼 × ℝ ↦ ψ X.1 * η X.2) X ((0 : 𝔼), (1 : ℝ)) =
      ψ X.1 * deriv η X.2 := by
  have h1 : HasDerivAt (fun s : ℝ ↦ η (X.2 + s)) (deriv η X.2) 0 := by
    have := ((hη (X.2 + 0)).hasDerivAt).comp_const_add X.2 0
    simpa using this
  have h2 : HasLineDerivAt ℝ (fun X : 𝔼 × ℝ ↦ ψ X.1 * η X.2) (ψ X.1 * deriv η X.2) X
      ((0 : 𝔼), (1 : ℝ)) := by
    unfold HasLineDerivAt
    simpa using h1.const_mul (ψ X.1)
  exact h2.lineDeriv

/-! ### The spatial pairing -/

section Pairing

variable {Ω : Set (EuclideanSpace ℝ (Fin n))} {J : Set ℝ} {a b : ℝ}
  {g : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} {gt : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}

/-- A function jointly continuous on `J × Ω̄` is continuous on the cylinder `Ω × I`, `I ⊆ J`,
in the space-first orientation. -/
theorem continuousOn_swap_of_continuousOn_prod {I : Set ℝ} (hIJ : I ⊆ J)
    (hg : ContinuousOn (fun q : ℝ × 𝔼 ↦ g q.1 q.2) (J ×ˢ closure Ω)) :
    ContinuousOn (fun X : 𝔼 × ℝ ↦ g X.2 X.1) (Ω ×ˢ I) := by
  have hmaps : MapsTo (Prod.swap : 𝔼 × ℝ → ℝ × 𝔼) (Ω ×ˢ I) (J ×ˢ closure Ω) :=
    fun X hX ↦ ⟨hIJ hX.2, subset_closure hX.1⟩
  exact hg.comp continuous_swap.continuousOn hmaps

/-- Integrability on a cylinder of a bounded multiple of an integrable function. -/
theorem integrableOn_mul_of_bound {S : Set (𝔼 × ℝ)} {φ f : 𝔼 × ℝ → ℝ}
    (hf : IntegrableOn f S) (hφ : Continuous φ) {C : ℝ} (hC : ∀ X, ‖φ X‖ ≤ C) :
    IntegrableOn (fun X ↦ φ X * f X) S :=
  hf.bdd_mul hφ.aestronglyMeasurable (Eventually.of_forall hC)

variable (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hJ : IsOpen J) (habJ : Icc a b ⊆ J)
  (hg : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ g q.1 q.2) (J ×ˢ closure Ω))
  (hgt : IntegrableOn gt (Ω ×ˢ Ioo a b))
include hΩ hΩb hJ habJ hg hgt

/-- **The spatial pairing has the paired weak time derivative.** For a test function `ψ`
supported in `Ω`, `t ↦ ∫_Ω ψ g(t, ·)` has the weak derivative `t ↦ ∫_Ω ψ gt(·, t)` on
`(a, b)`. -/
theorem hasWeakLineDerivOn_pairing
    (hw : HasWeakLineDerivOn volume ⟨Ω ×ˢ Ioo a b, hΩ.prod isOpen_Ioo⟩ (fun X ↦ g X.2 X.1) gt
      ((0 : 𝔼), (1 : ℝ)))
    {ψ : 𝔼 → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) (hψs : tsupport ψ ⊆ Ω) :
    HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ (fun t ↦ ∫ x in Ω, ψ x * g t x)
      (fun t ↦ ∫ x in Ω, ψ x * gt (x, t)) 1 := by
  have hIoo : Ioo a b ⊆ J := Ioo_subset_Icc_self.trans habJ
  obtain ⟨Cψ, hCψ⟩ := hψ.continuous.bounded_above_of_compact_support hψc
  obtain ⟨Cg, hCg⟩ := Dockery.Proof.exists_bound_of_continuousOn_prod hΩb isCompact_Icc
    (hg.mono (prod_mono habJ subset_rfl))
  have hU : ContinuousOn (fun t ↦ ∫ x in Ω, ψ x * g t x) J :=
    Dockery.Proof.continuousOn_setIntegral_of_continuousOn_prod hΩ hΩb hJ
      (G := fun t x ↦ ψ x * g t x) ((hψ.continuous.comp continuous_snd).continuousOn.mul hg)
  have hF : IntegrableOn (fun X : 𝔼 × ℝ ↦ ψ X.1 * gt X) (Ω ×ˢ Ioo a b) :=
    integrableOn_mul_of_bound hgt (hψ.continuous.comp continuous_fst) fun X ↦ hCψ X.1
  have hV : IntegrableOn (fun t ↦ ∫ x in Ω, ψ x * gt (x, t)) (Ioo a b) := by
    rw [IntegrableOn, volume_restrict_prod] at hF
    exact hF.integral_prod_right
  refine hasWeakLineDerivOn_iff_testFunction.2 ⟨inferInstance,
    (hU.mono hIoo).locallyIntegrableOn measurableSet_Ioo, hV.locallyIntegrableOn,
    fun η ↦ ?_⟩
  have hη : ContDiff ℝ ∞ (η : ℝ → ℝ) := η.contDiff
  have hηc : HasCompactSupport (η : ℝ → ℝ) := η.hasCompactSupport
  have hηs : tsupport (η : ℝ → ℝ) ⊆ Ioo a b := η.tsupport_subset
  have hηd : Differentiable ℝ (η : ℝ → ℝ) := hη.differentiable (by simp)
  obtain ⟨Cη, hCη⟩ := hη.continuous.bounded_above_of_compact_support hηc
  obtain ⟨Cη', hCη'⟩ := (hη.continuous_deriv (by simp)).bounded_above_of_compact_support
    hηc.deriv
  -- the space-time test function `ψ(x) η(t)`
  set φ : 𝔼 × ℝ → ℝ := fun X ↦ ψ X.1 * (η : ℝ → ℝ) X.2 with hφdef
  have hφ : ContDiff ℝ ∞ φ := (hψ.comp contDiff_fst).mul (hη.comp contDiff_snd)
  have hφs : tsupport φ ⊆ Ω ×ˢ Ioo a b :=
    (tsupport_mul_test_subset ψ η).trans (prod_mono hψs hηs)
  have hφc : HasCompactSupport φ :=
    (hψc.prod hηc).of_isClosed_subset (isClosed_tsupport _) (tsupport_mul_test_subset ψ η)
  have hid := hw.integral_lineDeriv_smul_eq_neg_integral_smul ⟨φ, hφ, hφc, hφs⟩
  simp only [TestFunction.coe_mk, smul_eq_mul] at hid
  simp only [hφdef, lineDeriv_mul_test hηd] at hid
  -- vanishing outside the cylinder
  have hψ0 : ∀ x, x ∉ Ω → ψ x = 0 := fun x hx ↦ image_eq_zero_of_notMem_tsupport
    (fun h ↦ hx (hψs h))
  have hη0 : ∀ t, t ∉ Ioo a b → (η : ℝ → ℝ) t = 0 := fun t ht ↦
    image_eq_zero_of_notMem_tsupport (fun h ↦ ht (hηs h))
  have hη'0 : ∀ t, t ∉ Ioo a b → deriv (η : ℝ → ℝ) t = 0 := fun t ht ↦
    Function.notMem_support.1 fun h ↦ ht (hηs (support_deriv_subset h))
  have hcyl0 : ∀ (k : ℝ → ℝ) (f : 𝔼 × ℝ → ℝ), (∀ t, t ∉ Ioo a b → k t = 0) →
      ∀ X, X ∉ Ω ×ˢ Ioo a b → ψ X.1 * k X.2 * f X = 0 := by
    intro k f hk X hX
    rcases not_and_or.1 (mem_prod.not.1 hX) with h | h
    · simp [hψ0 _ h]
    · simp [hk _ h]
  -- the two sides
  have hL : ∫ X : 𝔼 × ℝ, ψ X.1 * deriv (η : ℝ → ℝ) X.2 * g X.2 X.1 =
      ∫ t, lineDeriv ℝ (η : ℝ → ℝ) t 1 * ∫ x in Ω, ψ x * g t x := by
    have hint : IntegrableOn (fun X : 𝔼 × ℝ ↦ ψ X.1 * deriv (η : ℝ → ℝ) X.2 * g X.2 X.1)
        (Ω ×ˢ Ioo a b) := by
      have : IsFiniteMeasure (volume.restrict (Ω ×ˢ Ioo a b)) := by
        rw [volume_restrict_prod]
        have : IsFiniteMeasure (volume.restrict Ω) :=
          isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
        infer_instance
      refine Integrable.of_bound ?_ (Cψ * Cη' * Cg) ?_
      · exact ((((hψ.continuous.comp continuous_fst).mul
          ((hη.continuous_deriv (by simp)).comp continuous_snd)).continuousOn).mul
          (continuousOn_swap_of_continuousOn_prod hIoo hg)).aestronglyMeasurable
          (hΩ.prod isOpen_Ioo).measurableSet
      · refine (ae_restrict_iff' (hΩ.prod isOpen_Ioo).measurableSet).2
          (Eventually.of_forall fun X hX ↦ ?_)
        rw [norm_mul, norm_mul]
        exact mul_le_mul (mul_le_mul (hCψ _) (hCη' _) (norm_nonneg _)
          ((norm_nonneg _).trans (hCψ X.1))) (hCg _ (Ioo_subset_Icc_self hX.2) _
          (subset_closure hX.1)) (norm_nonneg _)
          (mul_nonneg ((norm_nonneg _).trans (hCψ X.1)) ((norm_nonneg _).trans (hCη' X.2)))
    have h2 : ∫ t, lineDeriv ℝ (η : ℝ → ℝ) t 1 * ∫ x in Ω, ψ x * g t x =
        ∫ t in Ioo a b, deriv (η : ℝ → ℝ) t * ∫ x in Ω, ψ x * g t x := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ by simp [hη'0 t ht]]
      simp
    rw [integral_eq_setIntegral_setIntegral hint (hcyl0 _ _ hη'0), h2]
    refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
    simp only
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp only; ring)
  have hR : ∫ X : 𝔼 × ℝ, ψ X.1 * (η : ℝ → ℝ) X.2 * gt X =
      ∫ t, (η : ℝ → ℝ) t * ∫ x in Ω, ψ x * gt (x, t) := by
    have hint : IntegrableOn (fun X : 𝔼 × ℝ ↦ ψ X.1 * (η : ℝ → ℝ) X.2 * gt X)
        (Ω ×ˢ Ioo a b) :=
      integrableOn_mul_of_bound hgt ((hψ.continuous.comp continuous_fst).mul
        (hη.continuous.comp continuous_snd)) (C := Cψ * Cη) fun X ↦ by
          rw [norm_mul]
          exact mul_le_mul (hCψ _) (hCη _) (norm_nonneg _) ((norm_nonneg _).trans (hCψ X.1))
    have h2 : ∫ t, (η : ℝ → ℝ) t * ∫ x in Ω, ψ x * gt (x, t) =
        ∫ t in Ioo a b, (η : ℝ → ℝ) t * ∫ x in Ω, ψ x * gt (x, t) :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ by simp [hη0 t ht]).symm
    rw [integral_eq_setIntegral_setIntegral hint (hcyl0 _ _ hη0), h2]
    refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
    simp only
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp only; ring)
  simp only [smul_eq_mul]
  rw [← hL, ← hR]
  exact hid

/-- **Time slices are primitives of the weak time derivative.** If `gt ∈ L¹(Ω × (a, b))` is the
weak time derivative of `g` on `Ω × (a, b)` and `g` is jointly continuous on `J × Ω̄`,
`J ⊇ [a, b]` open, then for a.e. `x ∈ Ω`, `gt(x, ·)` is integrable on `(a, b)` and
`g(t, x) = g(a, x) + ∫_a^t gt(x, r) dr` for every `t ∈ [a, b]`. -/
theorem ae_eq_add_integral_of_hasWeakLineDerivOn (hab : a < b)
    (hw : HasWeakLineDerivOn volume ⟨Ω ×ˢ Ioo a b, hΩ.prod isOpen_Ioo⟩ (fun X ↦ g X.2 X.1) gt
      ((0 : 𝔼), (1 : ℝ))) :
    ∀ᵐ x ∂(volume.restrict Ω), IntegrableOn (fun r ↦ gt (x, r)) (Ioo a b) ∧
      ∀ t ∈ Icc a b, g t x = g a x + ∫ r in a..t, gt (x, r) := by
  have haI : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have hgt' : Integrable gt ((volume.restrict Ω).prod (volume.restrict (Ioo a b))) := by
    rw [← volume_restrict_prod]; exact hgt
  have hgs : ∀ s ∈ Icc a b, IntegrableOn (g s) Ω := fun s hs ↦
    Dockery.Proof.integrableOn_of_continuousOn_closure hΩb
      (Dockery.Proof.continuousOn_slice_of_continuousOn_prod hg (habJ hs))
  -- the slice identity at a fixed time
  have hfix : ∀ t ∈ Icc a b, ∀ᵐ x ∂(volume.restrict Ω),
      g t x = g a x + ∫ r in a..t, gt (x, r) := by
    intro t ht
    have hsub : Integrable gt ((volume.restrict Ω).prod (volume.restrict (Ioo a t))) := by
      rw [← volume_restrict_prod]
      exact hgt.mono_set (prod_mono subset_rfl (Ioo_subset_Ioo_right ht.2))
    have hIeq : ∀ x, ∫ r in a..t, gt (x, r) = ∫ r in Ioo a t, gt (x, r) := fun x ↦ by
      rw [intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo]
    have hslice : IntegrableOn (fun x ↦ ∫ r in a..t, gt (x, r)) Ω :=
      hsub.integral_prod_left.congr (Eventually.of_forall fun x ↦ (hIeq x).symm)
    set H : 𝔼 → ℝ := fun x ↦ g t x - g a x - ∫ r in a..t, gt (x, r) with hH
    have hHint : IntegrableOn H Ω := ((hgs t ht).sub (hgs a haI)).sub hslice
    suffices hpair : ∀ ψ : 𝔼 → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ω →
        ∫ x, ψ x • H x = 0 by
      have hzero := hΩ.ae_eq_zero_of_integral_contDiff_smul_eq_zero hHint.locallyIntegrableOn
        hpair
      filter_upwards [(ae_restrict_iff' hΩ.measurableSet).2 hzero] with x hx
      simp only [hH] at hx
      linarith
    -- the pairing of `H` with a test function vanishes
    intro ψ hψ hψc hψs
    obtain ⟨Cψ, hCψ⟩ := hψ.continuous.bounded_above_of_compact_support hψc
    have hψm : ∀ {μ : Measure 𝔼}, AEStronglyMeasurable ψ μ := hψ.continuous.aestronglyMeasurable
    have hψb : ∀ {μ : Measure 𝔼}, ∀ᵐ x ∂μ, ‖ψ x‖ ≤ Cψ := Eventually.of_forall hCψ
    have hψ0 : ∀ x, x ∉ Ω → ψ x = 0 := fun x hx ↦ image_eq_zero_of_notMem_tsupport
      (fun h ↦ hx (hψs h))
    have hP := hasWeakLineDerivOn_pairing hΩ hΩb hJ habJ hg hgt hw hψ hψc hψs
    have hU : ContinuousOn (fun t ↦ ∫ x in Ω, ψ x * g t x) (Icc a b) :=
      (Dockery.Proof.continuousOn_setIntegral_of_continuousOn_prod hΩ hΩb hJ
        (G := fun t x ↦ ψ x * g t x)
        ((hψ.continuous.comp continuous_snd).continuousOn.mul hg)).mono habJ
    have hF : Integrable (fun X : 𝔼 × ℝ ↦ ψ X.1 * gt X)
        ((volume.restrict Ω).prod (volume.restrict (Ioo a b))) := by
      rw [← volume_restrict_prod]
      exact integrableOn_mul_of_bound hgt (hψ.continuous.comp continuous_fst) fun X ↦ hCψ X.1
    have hV : IntegrableOn (fun t ↦ ∫ x in Ω, ψ x * gt (x, t)) (Ioo a b) :=
      hF.integral_prod_right
    have hftc := hP.integral_eq_sub hV hU (Eventually.of_forall fun _ ↦ rfl) haI ht
    have hFt : Integrable (fun X : 𝔼 × ℝ ↦ ψ X.1 * gt X)
        ((volume.restrict Ω).prod (volume.restrict (Ioo a t))) := by
      rw [← volume_restrict_prod]
      exact integrableOn_mul_of_bound (by rw [IntegrableOn, volume_restrict_prod]; exact hsub)
        (hψ.continuous.comp continuous_fst) fun X ↦ hCψ X.1
    have hswap : ∫ r in a..t, ∫ x in Ω, ψ x * gt (x, r) =
        ∫ x in Ω, ψ x * ∫ r in a..t, gt (x, r) := by
      rw [intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo]
      rw [← integral_integral_swap (f := fun x r ↦ ψ x * gt (x, r)) hFt]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      simp only
      rw [integral_const_mul, hIeq]
    have hext : ∫ x, ψ x * H x = ∫ x in Ω, ψ x * H x :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by simp [hψ0 x hx]).symm
    have hsplit : ∫ x in Ω, ψ x * H x = (∫ x in Ω, ψ x * g t x) - (∫ x in Ω, ψ x * g a x) -
        ∫ x in Ω, ψ x * ∫ r in a..t, gt (x, r) := by
      simp only [hH, mul_sub]
      rw [integral_sub, integral_sub]
      · exact (hgs t ht).bdd_mul hψm hψb
      · exact (hgs a haI).bdd_mul hψm hψb
      · exact ((hgs t ht).bdd_mul hψm hψb).sub ((hgs a haI).bdd_mul hψm hψb)
      · exact hslice.bdd_mul hψm hψb
    simp only [smul_eq_mul]
    rw [hext, hsplit, ← hswap, hftc]
    ring
  -- all rational times at once
  have hall : ∀ᵐ x ∂(volume.restrict Ω), ∀ q : ℚ, (q : ℝ) ∈ Icc a b →
      g q x = g a x + ∫ r in a..(q : ℝ), gt (x, r) := by
    rw [ae_all_iff]
    intro q
    by_cases hq : (q : ℝ) ∈ Icc a b
    · filter_upwards [hfix q hq] with x hx _ using hx
    · exact Eventually.of_forall fun x h ↦ absurd h hq
  filter_upwards [hall, hgt'.prod_right_ae, ae_restrict_mem hΩ.measurableSet]
    with x hx hint hxΩ
  refine ⟨hint, fun t ht ↦ ?_⟩
  have hc1 : ContinuousOn (fun t ↦ g t x) (Icc a b) := by
    have hmaps : MapsTo (fun t : ℝ ↦ (t, x)) (Icc a b) (J ×ˢ closure Ω) :=
      fun t ht ↦ ⟨habJ ht, subset_closure hxΩ⟩
    exact hg.comp (continuous_id.prodMk continuous_const).continuousOn hmaps
  have hii : IntervalIntegrable (fun r ↦ gt (x, r)) volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).2 hint
  have hc2 : ContinuousOn (fun t ↦ g a x + ∫ r in a..t, gt (x, r)) (Icc a b) := by
    have := intervalIntegral.continuousOn_primitive_interval' hii left_mem_uIcc
    rw [uIcc_of_le hab.le] at this
    exact continuousOn_const.add this
  have hS : EqOn (fun t ↦ g t x) (fun t ↦ g a x + ∫ r in a..t, gt (x, r))
      (Ioo a b ∩ range ((↑) : ℚ → ℝ)) := by
    rintro _ ⟨hs, q, rfl⟩
    exact hx q (Ioo_subset_Icc_self hs)
  have hcl : Icc a b ⊆ closure (Ioo a b ∩ range ((↑) : ℚ → ℝ)) := by
    rw [← closure_Ioo hab.ne]
    exact closure_minimal (Rat.denseRange_cast.open_subset_closure_inter isOpen_Ioo)
      isClosed_closure
  exact hS.of_subset_closure hc1 hc2 (inter_subset_left.trans Ioo_subset_Icc_self) hcl ht

end Pairing

end Dockery.Internal.Linf
