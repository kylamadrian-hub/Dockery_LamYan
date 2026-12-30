/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.UniformSpace.CompactConvergence
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Spatial slices of a weak derivative in a spatial direction

Let `Ω ⊆ ℝⁿ` and `I ⊆ ℝ` be open. If `G` is the weak derivative of `F` on the cylinder `Ω × I`
in a spatial direction `(v, 0)`, and the slices `F(·, r)`, `G(·, r)` are locally integrable on
`Ω` for a.e. `r ∈ I`, then for a.e. `r ∈ I` the slice `G(·, r)` is the weak derivative of the
slice `F(·, r)` on `Ω` in the direction `v`.

For a fixed test function `φ` on `Ω`, pairing with the product test functions `φ(x) η(r)` and
Fubini's theorem give the slice identity for a.e. `r` (fundamental lemma in `r`). A countable
family of test functions suffices: on each stage `K_m` of a compact exhaustion of `Ω`, the test
functions supported in `K_m`, mapped to their jets `x ↦ (φ x, Dφ x)` in the second-countable space
`C(ℝⁿ, ℝ × (ℝⁿ →L ℝ))` (compact-open topology), have a countable subset whose jets are
sequentially dense; the slice identity passes to limits of such sequences (dominated
convergence on `K_m`).

## Main statements

* `Dockery.Internal.Linf.ae_slice_identity`: the slice identity for one test function.
* `Dockery.Internal.Linf.ae_hasWeakLineDerivOn_slice`: the slice lemma.

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, revision of 29 December 2026 (bounded measurable `m`), §1, (H) (strong solutions,
  `uᵢ ∈ W^{2,1}_p`).
-/

public section

namespace Dockery.Internal.Linf

open Set Filter Topology MeasureTheory TauCeti Metric
open scoped ContDiff Distributions

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)

/-! ### A compact exhaustion -/

/-- The `m`-th stage `closedBall 0 m \ thickening (1/(m+1)) Ωᶜ` of a compact exhaustion of `Ω`. -/
@[expose] noncomputable def sliceStage (Ω : Set 𝔼) (m : ℕ) : Set 𝔼 :=
  closedBall 0 m \ thickening (1 / ((m : ℝ) + 1)) Ωᶜ

theorem isCompact_sliceStage (Ω : Set 𝔼) (m : ℕ) : IsCompact (sliceStage Ω m) :=
  (isCompact_closedBall _ _).diff isOpen_thickening

theorem sliceStage_subset (Ω : Set 𝔼) (m : ℕ) : sliceStage Ω m ⊆ Ω := by
  intro x hx
  by_contra h
  exact hx.2 (self_subset_thickening (by positivity) _ h)

/-- Every compact subset of the open set `Ω` lies in some stage. -/
theorem exists_subset_sliceStage {Ω K : Set 𝔼} (hΩ : IsOpen Ω) (hK : IsCompact K)
    (hKΩ : K ⊆ Ω) : ∃ m, K ⊆ sliceStage Ω m := by
  obtain ⟨δ, hδ, hδK⟩ := hK.exists_thickening_subset_open hΩ hKΩ
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  obtain ⟨m, hm⟩ := exists_nat_gt (max R (1 / δ))
  have hRm : R ≤ m := (le_max_left _ _).trans hm.le
  have hδm : 1 / ((m : ℝ) + 1) < δ := by
    have h1 : 1 / δ < m := (le_max_right _ _).trans_lt hm
    rw [div_lt_iff₀ hδ] at h1
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  refine ⟨m, fun x hx ↦ ⟨closedBall_subset_closedBall hRm (hR hx), fun hx' ↦ ?_⟩⟩
  obtain ⟨y, hy, hxy⟩ := mem_thickening_iff.1 hx'
  exact hy (hδK (mem_thickening_iff.2 ⟨x, hx, by rw [dist_comm]; linarith⟩))

/-! ### Jets of test functions and a countable dense family -/

/-- The jet `x ↦ (φ x, Dφ x)` of a test function, as a continuous map. -/
@[expose] noncomputable def testJet {Ω : TopologicalSpace.Opens 𝔼} (φ : 𝓓(Ω, ℝ)) :
    C(𝔼, ℝ × (𝔼 →L[ℝ] ℝ)) :=
  ⟨fun x ↦ (φ x, fderiv ℝ φ x),
    φ.continuous.prodMk (φ.contDiff.continuous_fderiv (by simp))⟩

theorem testJet_apply {Ω : TopologicalSpace.Opens 𝔼} (φ : 𝓓(Ω, ℝ)) (x : 𝔼) :
    testJet φ x = (φ x, fderiv ℝ φ x) := rfl

/-- In a second-countable space, the image of any set has a countable subset whose images are
sequentially dense in it. -/
theorem exists_countable_seq_tendsto {α X : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] (f : α → X) (A : Set α) :
    ∃ D ⊆ A, D.Countable ∧ ∀ a ∈ A, ∃ s : ℕ → α, (∀ k, s k ∈ D) ∧
      Tendsto (fun k ↦ f (s k)) atTop (𝓝 (f a)) := by
  obtain ⟨c, hc, hcd⟩ := TopologicalSpace.exists_countable_dense (f '' A)
  have hpre : ∀ y : f '' A, ∃ a ∈ A, f a = y := fun y ↦ y.2
  choose g hgA hgf using hpre
  refine ⟨g '' c, ?_, hc.image g, fun a ha ↦ ?_⟩
  · rintro _ ⟨y, -, rfl⟩
    exact hgA y
  · have hmem : (⟨f a, a, ha, rfl⟩ : f '' A) ∈ closure c := hcd.closure_eq ▸ mem_univ _
    obtain ⟨y, hyc, hy⟩ := mem_closure_iff_seq_limit.1 hmem
    refine ⟨fun k ↦ g (y k), fun k ↦ ⟨y k, hyc k, rfl⟩, ?_⟩
    have := (continuous_subtype_val.tendsto _).comp hy
    simpa [Function.comp_def, hgf] using this

/-- The jet of a test function vanishes off its support. -/
theorem testJet_eq_zero {Ω : TopologicalSpace.Opens 𝔼} {φ : 𝓓(Ω, ℝ)} {x : 𝔼}
    (hx : x ∉ tsupport φ) : testJet φ x = 0 := by
  rw [testJet_apply, image_eq_zero_of_notMem_tsupport hx, fderiv_of_notMem_tsupport ℝ hx]
  rfl

/-- **Limits of jets.** If the jets of test functions `s k`, all supported in the compact `K`,
converge (compact-open topology) to the jet of `φ`, supported in `K`, then for every continuous
linear functional `ℓ` on jets and integrable `H`, `∫ ℓ(jet (s k)) H → ∫ ℓ(jet φ) H`. -/
theorem tendsto_integral_testJet {Ω : TopologicalSpace.Opens 𝔼} {K : Set 𝔼} (hK : IsCompact K)
    {s : ℕ → 𝓓(Ω, ℝ)} {φ : 𝓓(Ω, ℝ)} (hs : ∀ k, tsupport (s k) ⊆ K) (hφ : tsupport φ ⊆ K)
    (hlim : Tendsto (fun k ↦ testJet (s k)) atTop (𝓝 (testJet φ)))
    (ℓ : (ℝ × (𝔼 →L[ℝ] ℝ)) →L[ℝ] ℝ) {H : 𝔼 → ℝ} (hH : Integrable H) :
    Tendsto (fun k ↦ ∫ x, ℓ (testJet (s k) x) * H x) atTop
      (𝓝 (∫ x, ℓ (testJet φ x) * H x)) := by
  have hU := ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.1 hlim K hK
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (testJet φ).continuous.continuousOn
  have hev := Metric.tendstoUniformlyOn_iff.1 hU 1 one_pos
  refine tendsto_integral_filter_of_dominated_convergence
    (fun x ↦ ‖ℓ‖ * (|C| + 1) * ‖H x‖) (Eventually.of_forall fun k ↦
      ((ℓ.continuous.comp (testJet (s k)).continuous).aestronglyMeasurable).mul
        hH.aestronglyMeasurable) ?_ ((hH.norm.const_mul _)) ?_
  · filter_upwards [hev] with k hk
    refine Eventually.of_forall fun x ↦ ?_
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    refine (ℓ.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    by_cases hx : x ∈ K
    · have h1 := hk x hx
      rw [dist_comm, dist_eq_norm] at h1
      calc ‖testJet (s k) x‖ = ‖(testJet (s k) x - testJet φ x) + testJet φ x‖ := by
            rw [sub_add_cancel]
        _ ≤ ‖testJet (s k) x - testJet φ x‖ + ‖testJet φ x‖ := norm_add_le _ _
        _ ≤ |C| + 1 := by linarith [hC x hx, le_abs_self C]
    · rw [testJet_eq_zero fun h ↦ hx (hs k h), norm_zero]
      positivity
  · refine Eventually.of_forall fun x ↦ ?_
    refine Tendsto.mul ?_ tendsto_const_nhds
    by_cases hx : x ∈ K
    · exact (ℓ.continuous.tendsto _).comp (hU.tendsto_at hx)
    · have h0 : ∀ k, testJet (s k) x = 0 := fun k ↦ testJet_eq_zero fun h ↦ hx (hs k h)
      simp only [h0, testJet_eq_zero fun h ↦ hx (hφ h), tendsto_const_nhds]

/-! ### The slice identity for a fixed test function -/

section Fixed

variable {Ω : Set (EuclideanSpace ℝ (Fin n))} {I : Set ℝ}

/-- Product of compactly supported continuous factors with a function locally integrable on the
cylinder: integrability and Fubini with time outside. -/
theorem integral_mul_mul_eq_integral {ψ : 𝔼 → ℝ} {η : ℝ → ℝ}
    (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) (hψs : tsupport ψ ⊆ Ω)
    (hη : Continuous η) (hηc : HasCompactSupport η) (hηs : tsupport η ⊆ I)
    {F : 𝔼 × ℝ → ℝ} (hF : LocallyIntegrableOn F (Ω ×ˢ I)) :
    Integrable (fun X : 𝔼 × ℝ ↦ ψ X.1 * η X.2 * F X) ∧
      ∫ X : 𝔼 × ℝ, ψ X.1 * η X.2 * F X = ∫ r, η r * ∫ x, ψ x * F (x, r) := by
  set C := tsupport ψ ×ˢ tsupport η
  have hCc : IsCompact C := hψc.prod hηc
  have hCs : C ⊆ Ω ×ˢ I := Set.prod_mono hψs hηs
  have hFC : IntegrableOn F C := hF.integrableOn_compact_subset hCs hCc
  obtain ⟨Bψ, hBψ⟩ := hψ.bounded_above_of_compact_support hψc
  obtain ⟨Bη, hBη⟩ := hη.bounded_above_of_compact_support hηc
  have hon : IntegrableOn (fun X : 𝔼 × ℝ ↦ ψ X.1 * η X.2 * F X) C :=
    hFC.bdd_mul ((hψ.comp continuous_fst).mul (hη.comp continuous_snd)).aestronglyMeasurable
      (c := Bψ * Bη) (Eventually.of_forall fun X ↦ by
        rw [norm_mul]
        exact mul_le_mul (hBψ _) (hBη _) (norm_nonneg _) ((norm_nonneg _).trans (hBψ X.1)))
  have h0 : ∀ X, X ∉ C → ψ X.1 * η X.2 * F X = 0 := by
    intro X hX
    rcases not_and_or.1 (mem_prod.not.1 hX) with h | h
    · simp [image_eq_zero_of_notMem_tsupport h]
    · simp [image_eq_zero_of_notMem_tsupport h]
  have hint : Integrable (fun X : 𝔼 × ℝ ↦ ψ X.1 * η X.2 * F X) :=
    hon.integrable_of_forall_notMem_eq_zero h0
  refine ⟨hint, ?_⟩
  rw [Measure.volume_eq_prod] at hint ⊢
  rw [integral_prod_symm _ hint]
  refine integral_congr_ae (Eventually.of_forall fun r ↦ ?_)
  simp only
  rw [← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp only; ring)

/-- Fubini for one factor: the time profile `r ↦ ∫ ψ F(·, r)` is integrable on compact subsets
of `I`. -/
theorem integrableOn_slice_pairing {ψ : 𝔼 → ℝ}
    (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) (hψs : tsupport ψ ⊆ Ω)
    {F : 𝔼 × ℝ → ℝ} (hF : LocallyIntegrableOn F (Ω ×ˢ I)) {J : Set ℝ} (hJ : IsCompact J)
    (hJI : J ⊆ I) : IntegrableOn (fun r ↦ ∫ x, ψ x * F (x, r)) J := by
  set C := tsupport ψ ×ˢ J
  have hFC : IntegrableOn F C :=
    hF.integrableOn_compact_subset (Set.prod_mono hψs hJI) (hψc.prod hJ)
  obtain ⟨Bψ, hBψ⟩ := hψ.bounded_above_of_compact_support hψc
  have hon : IntegrableOn (fun X : 𝔼 × ℝ ↦ ψ X.1 * F X) C :=
    hFC.bdd_mul (hψ.comp continuous_fst).aestronglyMeasurable
      (Eventually.of_forall fun X ↦ hBψ X.1)
  have huniv : IntegrableOn (fun X : 𝔼 × ℝ ↦ ψ X.1 * F X) (univ ×ˢ J) := by
    refine hon.of_forall_sdiff_eq_zero (MeasurableSet.univ.prod hJ.measurableSet) ?_
    rintro X ⟨hX, hXC⟩
    have : X.1 ∉ tsupport ψ := fun h ↦ hXC ⟨h, hX.2⟩
    simp [image_eq_zero_of_notMem_tsupport this]
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
    at huniv
  exact huniv.integral_prod_right

/-- The space-time test function `φ(x) η(r)`. -/
@[expose] noncomputable def prodTest (hΩ : IsOpen Ω) (hI : IsOpen I) (φ : 𝓓(⟨Ω, hΩ⟩, ℝ))
    (η : 𝓓(⟨I, hI⟩, ℝ)) : 𝓓(⟨Ω ×ˢ I, hΩ.prod hI⟩, ℝ) := by
  refine ⟨fun X ↦ φ X.1 * η X.2, (φ.contDiff.comp contDiff_fst).mul
    (η.contDiff.comp contDiff_snd), ?_, ?_⟩
  · refine (φ.hasCompactSupport.prod η.hasCompactSupport).of_isClosed_subset
      (isClosed_tsupport _) ?_
    refine closure_minimal (fun X hX ↦ ?_) ((isClosed_tsupport _).prod (isClosed_tsupport _))
    have h := Function.mem_support.1 hX
    exact ⟨subset_tsupport _ (left_ne_zero_of_mul h), subset_tsupport _ (right_ne_zero_of_mul h)⟩
  · refine (closure_minimal (fun X hX ↦ ?_)
      ((isClosed_tsupport _).prod (isClosed_tsupport _))).trans
      (Set.prod_mono φ.tsupport_subset η.tsupport_subset)
    have h := Function.mem_support.1 hX
    exact ⟨subset_tsupport _ (left_ne_zero_of_mul h), subset_tsupport _ (right_ne_zero_of_mul h)⟩

theorem prodTest_apply (hΩ : IsOpen Ω) (hI : IsOpen I) (φ : 𝓓(⟨Ω, hΩ⟩, ℝ))
    (η : 𝓓(⟨I, hI⟩, ℝ)) (X : 𝔼 × ℝ) : prodTest hΩ hI φ η X = φ X.1 * η X.2 := rfl

/-- The derivative of `φ(x) η(r)` in a spatial direction `(v, 0)`. -/
theorem lineDeriv_prodTest (hΩ : IsOpen Ω) (hI : IsOpen I) (φ : 𝓓(⟨Ω, hΩ⟩, ℝ))
    (η : 𝓓(⟨I, hI⟩, ℝ)) (X : 𝔼 × ℝ) (v : 𝔼) :
    lineDeriv ℝ (prodTest hΩ hI φ η) X (v, (0 : ℝ)) = fderiv ℝ φ X.1 v * η X.2 := by
  have hφd : DifferentiableAt ℝ (⇑φ) X.1 := φ.contDiff.differentiable (by simp) X.1
  have h1 : HasDerivAt (fun t : ℝ ↦ φ (X.1 + t • v)) (fderiv ℝ φ X.1 v) 0 := by
    have := hφd.hasFDerivAt.hasLineDerivAt v
    simpa [HasLineDerivAt] using this
  have h2 : HasLineDerivAt ℝ (prodTest hΩ hI φ η) (fderiv ℝ φ X.1 v * η X.2) X (v, (0 : ℝ)) := by
    unfold HasLineDerivAt
    simpa [prodTest_apply] using h1.mul_const (η X.2)
  exact h2.lineDeriv

variable (hΩ : IsOpen Ω) (hI : IsOpen I)

/-- **The slice identity for one test function.** If `G` is the weak derivative of `F` on
`Ω × I` in the direction `(v, 0)`, then for each test function `φ` on `Ω`, for a.e. `r ∈ I`,
`∫ Dφ(v) F(·, r) = −∫ φ G(·, r)`. -/
theorem ae_slice_identity {F G : 𝔼 × ℝ → ℝ} {v : 𝔼}
    (h : HasWeakLineDerivOn volume ⟨Ω ×ˢ I, hΩ.prod hI⟩ F G (v, 0)) (φ : 𝓓(⟨Ω, hΩ⟩, ℝ)) :
    ∀ᵐ r ∂(volume.restrict I),
      ∫ x, fderiv ℝ φ x v * F (x, r) = -∫ x, φ x * G (x, r) := by
  set ψ : 𝔼 → ℝ := fun x ↦ fderiv ℝ φ x v with hψdef
  have hψ : Continuous ψ :=
    (φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const
  have hψc : HasCompactSupport ψ := φ.hasCompactSupport.fderiv_apply (𝕜 := ℝ) v
  have hψs : tsupport ψ ⊆ Ω := (tsupport_fderiv_apply_subset ℝ v).trans φ.tsupport_subset
  set A : ℝ → ℝ := fun r ↦ (∫ x, ψ x * F (x, r)) + ∫ x, φ x * G (x, r) with hA
  have hFl := h.locallyIntegrableOn
  have hGl := h.locallyIntegrableOn_deriv
  have hAl : LocallyIntegrableOn A I := by
    rw [locallyIntegrableOn_iff hI.isLocallyClosed]
    intro J hJI hJ
    have := (integrableOn_slice_pairing hψ hψc hψs hFl hJ hJI).add
      (integrableOn_slice_pairing φ.continuous φ.hasCompactSupport φ.tsupport_subset
        hGl hJ hJI)
    refine this.congr_fun (fun r _ ↦ ?_) hJ.measurableSet
    simp only [hA, Pi.add_apply]
  have hzero := hI.ae_eq_zero_of_integral_contDiff_smul_eq_zero hAl ?_
  · filter_upwards [(ae_restrict_iff' hI.measurableSet).2 hzero] with r hr
    simp only [hA, hψdef] at hr
    linarith
  intro η hη hηc hηs
  set ηT : 𝓓(⟨I, hI⟩, ℝ) := ⟨η, hη, hηc, hηs⟩
  have hid := h.integral_lineDeriv_smul_eq_neg_integral_smul (prodTest hΩ hI φ ηT)
  simp only [lineDeriv_prodTest, prodTest_apply, smul_eq_mul] at hid
  obtain ⟨hi1, he1⟩ := integral_mul_mul_eq_integral hψ hψc hψs hη.continuous hηc hηs hFl
  obtain ⟨hi2, he2⟩ := integral_mul_mul_eq_integral φ.continuous φ.hasCompactSupport
    φ.tsupport_subset hη.continuous hηc hηs hGl
  have hc1 : ∫ X : 𝔼 × ℝ, fderiv ℝ φ X.1 v * η X.2 * F X =
      ∫ X : 𝔼 × ℝ, ψ X.1 * η X.2 * F X := rfl
  have hc2 : ∫ X : 𝔼 × ℝ, φ X.1 * η X.2 * G X = ∫ X : 𝔼 × ℝ, φ X.1 * η X.2 * G X := rfl
  have hηT : ∀ r, ηT r = η r := fun _ ↦ rfl
  simp only [hηT] at hid
  rw [hc1, he1, he2] at hid
  have hint1 : Integrable fun r ↦ η r * ∫ x, ψ x * F (x, r) := by
    rw [Measure.volume_eq_prod] at hi1
    refine hi1.integral_prod_right.congr (Eventually.of_forall fun r ↦ ?_)
    simp only
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp only; ring)
  have hint2 : Integrable fun r ↦ η r * ∫ x, φ x * G (x, r) := by
    rw [Measure.volume_eq_prod] at hi2
    refine hi2.integral_prod_right.congr (Eventually.of_forall fun r ↦ ?_)
    simp only
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp only; ring)
  calc ∫ r, η r • A r
      = ∫ r, ((η r * ∫ x, ψ x * F (x, r)) + η r * ∫ x, φ x * G (x, r)) :=
        integral_congr_ae (Eventually.of_forall fun r ↦ by simp only [hA, smul_eq_mul]; ring)
    _ = 0 := by rw [integral_add hint1 hint2, hid]; ring

end Fixed

/-! ### The slice lemma -/

/-- **Spatial slices of a weak spatial derivative.** Let `G` be the weak derivative of `F` on
`Ω × I` in the spatial direction `(v, 0)`, and let the slices `F(·, r)`, `G(·, r)` be locally
integrable on `Ω` for a.e. `r ∈ I`. Then for a.e. `r ∈ I`, `G(·, r)` is the weak derivative of
`F(·, r)` on `Ω` in the direction `v`. -/
theorem ae_hasWeakLineDerivOn_slice {Ω : Set 𝔼} (hΩ : IsOpen Ω) {I : Set ℝ} (hI : IsOpen I)
    {F G : 𝔼 × ℝ → ℝ} {v : 𝔼}
    (h : HasWeakLineDerivOn volume ⟨Ω ×ˢ I, hΩ.prod hI⟩ F G (v, 0))
    (hF : ∀ᵐ r ∂(volume.restrict I), LocallyIntegrableOn (fun x ↦ F (x, r)) Ω)
    (hG : ∀ᵐ r ∂(volume.restrict I), LocallyIntegrableOn (fun x ↦ G (x, r)) Ω) :
    ∀ᵐ r ∂(volume.restrict I),
      HasWeakLineDerivOn volume ⟨Ω, hΩ⟩ (fun x ↦ F (x, r)) (fun x ↦ G (x, r)) v := by
  have hfam : ∀ m : ℕ, ∃ D ⊆ {φ : 𝓓(⟨Ω, hΩ⟩, ℝ) | tsupport φ ⊆ sliceStage Ω m},
      D.Countable ∧ ∀ φ ∈ {φ : 𝓓(⟨Ω, hΩ⟩, ℝ) | tsupport φ ⊆ sliceStage Ω m},
        ∃ s : ℕ → 𝓓(⟨Ω, hΩ⟩, ℝ), (∀ k, s k ∈ D) ∧
          Tendsto (fun k ↦ testJet (s k)) atTop (𝓝 (testJet φ)) :=
    fun m ↦ exists_countable_seq_tendsto testJet _
  choose D hDsub hDc hDseq using hfam
  have hall : ∀ᵐ r ∂(volume.restrict I), ∀ φ ∈ ⋃ m, D m,
      ∫ x, fderiv ℝ φ x v * F (x, r) = -∫ x, φ x * G (x, r) :=
    (ae_ball_iff (countable_iUnion hDc)).2 fun φ _ ↦ ae_slice_identity hΩ hI h φ
  filter_upwards [hall, hF, hG] with r hr hFr hGr
  refine hasWeakLineDerivOn_iff_testFunction.2 ⟨inferInstance, hFr, hGr, fun φ ↦ ?_⟩
  obtain ⟨m, hm⟩ := exists_subset_sliceStage hΩ φ.hasCompactSupport φ.tsupport_subset
  obtain ⟨s, hsD, hslim⟩ := hDseq m φ hm
  set K := sliceStage Ω m
  have hK := isCompact_sliceStage Ω m
  have hss : ∀ k, tsupport (s k) ⊆ K := fun k ↦ hDsub m (hsD k)
  have hFK : Integrable (K.indicator fun x ↦ F (x, r)) :=
    (hFr.integrableOn_compact_subset (sliceStage_subset Ω m) hK).integrable_indicator
      hK.measurableSet
  have hGK : Integrable (K.indicator fun x ↦ G (x, r)) :=
    (hGr.integrableOn_compact_subset (sliceStage_subset Ω m) hK).integrable_indicator
      hK.measurableSet
  set ℓ₁ : (ℝ × (𝔼 →L[ℝ] ℝ)) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (𝔼 →L[ℝ] ℝ)
  set ℓ₂ : (ℝ × (𝔼 →L[ℝ] ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ v).comp (ContinuousLinearMap.snd ℝ ℝ (𝔼 →L[ℝ] ℝ))
  -- both sides through the jet, with the slices cut off to `K`
  have hL : ∀ ψ : 𝓓(⟨Ω, hΩ⟩, ℝ), tsupport ψ ⊆ K →
      ∫ x, lineDeriv ℝ ψ x v • F (x, r) =
        ∫ x, ℓ₂ (testJet ψ x) * K.indicator (fun x ↦ F (x, r)) x := by
    intro ψ hψ
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    have hd : Differentiable ℝ (ψ : 𝔼 → ℝ) := ψ.contDiff.differentiable (by simp)
    simp only [smul_eq_mul, (hd x).lineDeriv_eq_fderiv, ℓ₂, testJet_apply,
      ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.apply_apply]
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx, fderiv_of_notMem_tsupport ℝ fun h ↦ hx (hψ h)]
      simp
  have hR : ∀ ψ : 𝓓(⟨Ω, hΩ⟩, ℝ), tsupport ψ ⊆ K →
      ∫ x, ψ x • G (x, r) = ∫ x, ℓ₁ (testJet ψ x) * K.indicator (fun x ↦ G (x, r)) x := by
    intro ψ hψ
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp only [smul_eq_mul, ℓ₁, testJet_apply, ContinuousLinearMap.coe_fst']
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport fun h ↦ hx (hψ h)]
      simp
  have hk : ∀ k, ∫ x, ℓ₂ (testJet (s k) x) * K.indicator (fun x ↦ F (x, r)) x =
      -∫ x, ℓ₁ (testJet (s k) x) * K.indicator (fun x ↦ G (x, r)) x := by
    intro k
    rw [← hL _ (hss k), ← hR _ (hss k)]
    have := hr (s k) (mem_iUnion.2 ⟨m, hsD k⟩)
    have hd : Differentiable ℝ (s k : 𝔼 → ℝ) := (s k).contDiff.differentiable (by simp)
    simpa only [smul_eq_mul, (hd _).lineDeriv_eq_fderiv] using this
  have t1 := tendsto_integral_testJet hK hss hm hslim ℓ₂ hFK
  have t2 := (tendsto_integral_testJet hK hss hm hslim ℓ₁ hGK).neg
  rw [hL φ hm, hR φ hm]
  exact tendsto_nhds_unique t1 (t2.congr fun k ↦ (hk k).symm)

end Dockery.Internal.Linf
