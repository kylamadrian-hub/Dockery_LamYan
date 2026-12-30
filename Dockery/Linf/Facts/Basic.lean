/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.Frozen.Linf.Defs.IsStrongSolution
public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import ReactionDiffusionLib.LamLou.Internal.GenMaxPrinciple.SmoothBall

/-!
# Basic tools for strong solutions with bounded measurable `m`

Facts 1–3 below and in the other `Dockery/Linf` modules are: (1) nonnegativity and a uniform
bound, (2) strict positivity up to the boundary at positive times, (3) precompactness of time
translates (`LinfCompactness`).

Elementary facts used to apply the Lam–Lou layer of ReactionDiffusionLib (Húska's Lemma 3.2 and
the weak maximum principle) to the strong solutions of `Dockery.Linf.IsStrongSolution`:

* a.e. statements on `Ω` lift to a.e. statements on cylinders `Ω × I`;
* the truncation of `m` at level `|K|`, a bounded representative of an essentially bounded `m`;
* restriction of a strong solution to a smaller set and a smaller exponent;
* every open set with compact closure in `Ω × (0, T)` lies in a window `Ω × (τ, T')`, `τ > 0`;
* the inward unit normal of a smooth bounded domain has norm one, is continuous on `∂Ω` and has a
  modulus of continuity.

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, revision of 29 December 2026 (bounded measurable `m`), §1, §3.1.
-/

public section

namespace Dockery.Internal.Linf

open Set Filter Topology MeasureTheory TauCeti.PDE ReactionDiffusionLib.LamLou
open ReactionDiffusionLib.ParabolicEmbedding

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)

/-! ### Cylinders -/

/-- An a.e. statement on `Ω` holds a.e. on every cylinder `Ω × I`. -/
theorem ae_restrict_prod_fst {Ω : Set 𝔼} {P : 𝔼 → Prop} (h : ∀ᵐ x ∂(volume.restrict Ω), P x)
    (I : Set ℝ) : ∀ᵐ X ∂(volume.restrict (Ω ×ˢ I)), P X.1 := by
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  exact Measure.quasiMeasurePreserving_fst.ae h

/-- A function a.e. strongly measurable on `Ω` is a.e. strongly measurable on `Ω × I`, as a
function of `(x, t)`. -/
theorem aestronglyMeasurable_comp_fst {Ω : Set 𝔼} {g : 𝔼 → ℝ}
    (hg : AEStronglyMeasurable g (volume.restrict Ω)) (I : Set ℝ) :
    AEStronglyMeasurable (fun X : 𝔼 × ℝ ↦ g X.1) (volume.restrict (Ω ×ˢ I)) := by
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  exact hg.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst

/-! ### Truncation of `m` -/

/-- The truncation `max(−|K|, min(m, |K|))` of `m` at level `|K|`. -/
def truncate (K : ℝ) (m : 𝔼 → ℝ) : 𝔼 → ℝ := fun x ↦ max (-|K|) (min (m x) |K|)

theorem abs_truncate_le (K : ℝ) (m : 𝔼 → ℝ) (x : 𝔼) : |truncate K m x| ≤ |K| := by
  unfold truncate
  rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith [abs_nonneg K]) (min_le_right _ _)⟩

theorem truncate_eq {K : ℝ} {m : 𝔼 → ℝ} {x : 𝔼} (h : |m x| ≤ K) : truncate K m x = m x := by
  have hK := le_abs_self K
  rw [abs_le] at h
  unfold truncate
  rw [min_eq_left (by linarith), max_eq_right (by linarith)]

theorem truncate_le {K : ℝ} {m : 𝔼 → ℝ} {x : 𝔼} : truncate K m x ≤ |K| :=
  (le_abs_self _).trans (abs_truncate_le K m x)

theorem aestronglyMeasurable_truncate {μ : Measure 𝔼} {K : ℝ} {m : 𝔼 → ℝ}
    (hm : AEStronglyMeasurable m μ) : AEStronglyMeasurable (truncate K m) μ :=
  (by fun_prop : Continuous fun y : ℝ ↦ max (-|K|) (min y |K|)).comp_aestronglyMeasurable hm

/-! ### Restriction of strong solutions -/

/-- A strong solution stays one if the zero-order coefficient is changed on a null set. -/
theorem IsParabolicStrongSolution.congr_ae_c {q : ℝ} {Q : Set (𝔼 × ℝ)}
    {a : 𝔼 × ℝ → Matrix (Fin n) (Fin n) ℝ} {b : 𝔼 × ℝ → 𝔼} {c c' f u : 𝔼 × ℝ → ℝ}
    (h : IsParabolicStrongSolution q Q a b c f u)
    (hc : ∀ᵐ X ∂(volume.restrict Q), c X = c' X) :
    IsParabolicStrongSolution q Q a b c' f u := by
  obtain ⟨ut, ux, uxx, hW, heq⟩ := h
  refine ⟨ut, ux, uxx, hW, ?_⟩
  filter_upwards [heq, hc] with X h1 h2
  rw [← h2]
  exact h1

/-- `W^{2,1}_q(Q)` restricts to `W^{2,1}_p(Q')` for `Q' ⊆ Q` of finite measure and `p ≤ q`. -/
theorem isW21pSobolev_restrict {p q : ℝ} {Q Q' : Set (𝔼 × ℝ)} (hQQ : Q' ⊆ Q)
    (hQ' : volume Q' ≠ ⊤) (hpq : p ≤ q) {u ut : 𝔼 × ℝ → ℂ} {ux : Fin n → 𝔼 × ℝ → ℂ}
    {uxx : Fin n → Fin n → 𝔼 × ℝ → ℂ} (h : IsW21pSobolev q Q u ut ux uxx) :
    IsW21pSobolev p Q' u ut ux uxx := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  have : IsFiniteMeasure (volume.restrict Q') := isFiniteMeasure_restrict.mpr hQ'
  have hr : volume.restrict Q' ≤ volume.restrict Q := Measure.restrict_mono hQQ le_rfl
  have hle : ENNReal.ofReal p ≤ ENNReal.ofReal q := ENNReal.ofReal_le_ofReal hpq
  have hi : (⟨interior Q', isOpen_interior⟩ : TopologicalSpace.Opens (𝔼 × ℝ)) ≤
      ⟨interior Q, isOpen_interior⟩ := interior_mono hQQ
  exact ⟨(h1.mono_measure hr).mono_exponent hle,
    fun i ↦ ((h2 i).mono_measure hr).mono_exponent hle,
    fun i j ↦ ((h3 i j).mono_measure hr).mono_exponent hle,
    (h4.mono_measure hr).mono_exponent hle, fun i ↦ (h5 i).mono hi, fun i j ↦ (h6 i j).mono hi,
    h7.mono hi⟩

/-- A strong solution on `Q` in `W^{2,1}_q` is one on `Q' ⊆ Q` (finite measure) in `W^{2,1}_p`,
`p ≤ q`. -/
theorem IsParabolicStrongSolution.restrict {p q : ℝ} {Q Q' : Set (𝔼 × ℝ)} (hQQ : Q' ⊆ Q)
    (hQ' : volume Q' ≠ ⊤) (hpq : p ≤ q) {a : 𝔼 × ℝ → Matrix (Fin n) (Fin n) ℝ}
    {b : 𝔼 × ℝ → 𝔼} {c f u : 𝔼 × ℝ → ℝ} (h : IsParabolicStrongSolution q Q a b c f u) :
    IsParabolicStrongSolution p Q' a b c f u := by
  obtain ⟨ut, ux, uxx, hW, heq⟩ := h
  exact ⟨ut, ux, uxx, isW21pSobolev_restrict hQQ hQ' hpq hW,
    ae_restrict_of_ae_restrict_of_subset hQQ heq⟩

/-- An open set with compact closure inside `Ω × (0, T)` lies in a window `Ω × (τ, T')` with
`0 < τ < T'`. -/
theorem exists_window {Ω : Set 𝔼} {T : ℝ} {Q' : Set (𝔼 × ℝ)} (hQc : IsCompact (closure Q'))
    (hQs : closure Q' ⊆ Ω ×ˢ Ioo 0 T) : ∃ τ T', 0 < τ ∧ τ < T' ∧ Q' ⊆ Ω ×ˢ Ioo τ T' := by
  rcases (closure Q').eq_empty_or_nonempty with he | hne
  · exact ⟨1, 2, one_pos, one_lt_two, by rw [(closure_empty_iff _).1 he]; exact empty_subset _⟩
  obtain ⟨X₀, hX₀, hmin⟩ := hQc.exists_isMinOn hne continuous_snd.continuousOn
  have h₀ := (hQs hX₀).2
  refine ⟨X₀.2 / 2, T, half_pos h₀.1, by linarith [h₀.1, h₀.2], fun X hX ↦ ?_⟩
  have hXc := subset_closure hX
  have hXm : X₀.2 ≤ X.2 := hmin hXc
  exact ⟨(hQs hXc).1, by linarith [h₀.1], (hQs hXc).2.2⟩

/-- The interior strong-solution hypothesis of Húska's lemmas (exponent `n + 1`, every open set
with compact closure in `Ω × (0, T)`) from strong solutions on all windows `Ω × (τ, T')`. -/
theorem strongSolution_of_windows {q : ℝ} {Ω : Set 𝔼} {a : 𝔼 × ℝ → Matrix (Fin n) (Fin n) ℝ}
    {b : 𝔼 × ℝ → 𝔼} {c f u : 𝔼 × ℝ → ℝ} (hq : (n : ℝ) + 1 ≤ q)
    (hw : ∀ τ T, 0 < τ → τ < T → IsParabolicStrongSolution q (Ω ×ˢ Ioo τ T) a b c f u) (T : ℝ)
    (Q' : Set (𝔼 × ℝ)) (hQc : IsCompact (closure Q')) (hQs : closure Q' ⊆ Ω ×ˢ Ioo 0 T) :
    IsParabolicStrongSolution ((n : ℝ) + 1) Q' a b c f u := by
  obtain ⟨τ, T', hτ, hτT, hsub⟩ := exists_window hQc hQs
  exact IsParabolicStrongSolution.restrict hsub
    ((measure_mono subset_closure).trans_lt hQc.measure_lt_top).ne hq (hw τ T' hτ hτT)

/-- The classical boundary subsolution class restricts to smaller time sets. -/
theorem IsParabolicClassicalBoundarySubsolution.mono {Ω : Set 𝔼} {I J I' J' : Set ℝ}
    {p : 𝔼 × ℝ → 𝔼} {p0 g u : 𝔼 × ℝ → ℝ}
    (h : IsParabolicClassicalBoundarySubsolution Ω I J p p0 g u) (hI : I' ⊆ I) (hJ : J' ⊆ J) :
    IsParabolicClassicalBoundarySubsolution Ω I' J' p p0 g u := by
  obtain ⟨hu, Du, hDc, hDd, hB⟩ := h
  exact ⟨hu.mono (prod_mono (Subset.refl _) hI), Du, hDc.mono (prod_mono (Subset.refl _) hI),
    fun X hX ↦ hDd X ⟨hX.1, hI hX.2⟩, fun X hX ↦ hB X ⟨hX.1, hJ hX.2⟩⟩

/-- The classical boundary supersolution class restricts to smaller time sets. -/
theorem IsParabolicClassicalBoundarySupersolution.mono {Ω : Set 𝔼} {I J I' J' : Set ℝ}
    {p : 𝔼 × ℝ → 𝔼} {p0 g u : 𝔼 × ℝ → ℝ}
    (h : IsParabolicClassicalBoundarySupersolution Ω I J p p0 g u) (hI : I' ⊆ I) (hJ : J' ⊆ J) :
    IsParabolicClassicalBoundarySupersolution Ω I' J' p p0 g u := by
  obtain ⟨hu, Du, hDc, hDd, hB⟩ := h
  exact ⟨hu.mono (prod_mono (Subset.refl _) hI), Du, hDc.mono (prod_mono (Subset.refl _) hI),
    fun X hX ↦ hDd X ⟨hX.1, hI hX.2⟩, fun X hX ↦ hB X ⟨hX.1, hJ hX.2⟩⟩

/-! ### The coefficient `dᵢ I` -/

/-- The quadratic form of `d I`. -/
theorem smul_one_quadratic (d : ℝ) (ξ : 𝔼) :
    ∑ k, ∑ l, (d • (1 : Matrix (Fin n) (Fin n) ℝ)) k l * ξ k * ξ l = d * ‖ξ‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
    ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  ring

/-- The entries of `d I` are bounded by `|d|`. -/
theorem abs_smul_one_apply_le (d : ℝ) (k l : Fin n) :
    |(d • (1 : Matrix (Fin n) (Fin n) ℝ)) k l| ≤ |d| := by
  by_cases h : k = l
  · simp [h]
  · simp [h]

/-! ### The normal of a smooth bounded domain -/

/-- The inward unit normal of a smooth bounded domain has norm one on `∂Ω`. -/
theorem norm_inwardUnitNormal_of_isSmoothBoundedDomain {Ω : Set 𝔼} (hΩ : IsSmoothBoundedDomain Ω)
    {z : 𝔼} (hz : z ∈ frontier Ω) : ‖inwardUnitNormal Ω z‖ = 1 :=
  (Internal.exists_ball_subset_of_isSmoothBoundedDomain hΩ hz).1

/-- The inward unit normal of a smooth bounded domain is continuous on `∂Ω`. -/
theorem continuousOn_inwardUnitNormal_of_isSmoothBoundedDomain {Ω : Set 𝔼}
    (hΩ : IsSmoothBoundedDomain Ω) : ContinuousOn (inwardUnitNormal Ω) (frontier Ω) := by
  intro z hz
  obtain ⟨U, ψ, hU, hzU, hψ, hmem, hfr, hg⟩ :=
    Internal.exists_localDefining_of_isSmoothBoundedDomain hΩ hz
  have hgc : Continuous (gradient ψ) :=
    (InnerProductSpace.toDual ℝ _).symm.continuous.comp (hψ.continuous_fderiv two_ne_zero)
  have hcont : ContinuousAt (fun y ↦ ‖gradient ψ y‖⁻¹ • gradient ψ y) z :=
    (hgc.norm.continuousAt.inv₀ (norm_ne_zero_iff.2 (hg z hzU))).smul hgc.continuousAt
  refine hcont.continuousWithinAt.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [inter_mem_nhdsWithin (frontier Ω) (hU.mem_nhds hzU)] with y hy
    exact (Internal.exists_ball_subset_of_localDefining hU hy.2 hψ.contDiffOn hmem hfr
      ((hfr y hy.2).1 hy.1) (hg y hy.2)).1
  · exact (Internal.exists_ball_subset_of_localDefining hU hzU hψ.contDiffOn hmem hfr
      ((hfr z hzU).1 hz) (hg z hzU)).1

/-- A uniformly continuous function with bounded oscillation has a modulus of continuity `ω`,
`ω(r) → 0` as `r → 0⁺`. -/
theorem exists_modulus_of_uniformContinuousOn {α β : Type*} [PseudoMetricSpace α]
    [PseudoMetricSpace β] {f : α → β} {s : Set α} (hf : UniformContinuousOn f s) {B : ℝ}
    (hB : ∀ x ∈ s, ∀ y ∈ s, dist (f x) (f y) ≤ B) :
    ∃ ω : ℝ → ℝ, Tendsto ω (𝓝[>] 0) (𝓝 0) ∧
      ∀ x ∈ s, ∀ y ∈ s, dist (f x) (f y) ≤ ω (dist x y) := by
  let A : ℝ → Set ℝ := fun r ↦ {e | ∃ x ∈ s, ∃ y ∈ s, dist x y ≤ r ∧ e = dist (f x) (f y)}
  have hbdd : ∀ r, BddAbove (A r) := fun r ↦
    ⟨B, by rintro _ ⟨x, hx, y, hy, -, rfl⟩; exact hB x hx y hy⟩
  refine ⟨fun r ↦ sSup (A r), ?_, fun x hx y hy ↦ le_csSup (hbdd _) ⟨x, hx, y, hy, le_rfl, rfl⟩⟩
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hfδ⟩ := Metric.uniformContinuousOn_iff.1 hf (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun r hr hrδ ↦ ?_⟩
  have hr0 : (0 : ℝ) < r := hr
  rw [Real.dist_eq, sub_zero, abs_of_pos hr0] at hrδ
  have hle : sSup (A r) ≤ ε / 2 := Real.sSup_le (by
      rintro _ ⟨x, hx, y, hy, hxy, rfl⟩
      exact (hfδ x hx y hy (lt_of_le_of_lt hxy hrδ)).le) (by linarith)
  have hge : 0 ≤ sSup (A r) :=
    Real.sSup_nonneg (by rintro _ ⟨x, hx, y, hy, -, rfl⟩; exact dist_nonneg)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hge]
  linarith

/-- **Modulus of the normal** in the form of the hypothesis `hmod` of Húska's lemmas, for the
Neumann condition `p = ν = -inwardUnitNormal Ω`, `p⁰ = 0`. -/
theorem exists_normal_modulus {Ω : Set 𝔼} (hΩ : IsSmoothBoundedDomain Ω) (T : ℝ) :
    ∃ ω : ℝ → ℝ, Tendsto ω (𝓝[>] 0) (𝓝 0) ∧
      ∀ X ∈ frontier Ω ×ˢ Ioc 0 T, ∀ Y ∈ frontier Ω ×ˢ Ioc 0 T,
        ‖-inwardUnitNormal Ω X.1 - -inwardUnitNormal Ω Y.1‖ ≤ ω (dist X Y) ∧
          |(0 : ℝ) - 0| ≤ ω (dist X Y) := by
  have hK : IsCompact (frontier Ω) :=
    hΩ.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hUC := hK.uniformContinuousOn_of_continuous
    (continuousOn_inwardUnitNormal_of_isSmoothBoundedDomain hΩ)
  have hUC' : UniformContinuousOn (fun X : 𝔼 × ℝ ↦ -inwardUnitNormal Ω X.1)
      (frontier Ω ×ˢ Ioc 0 T) := by
    rw [Metric.uniformContinuousOn_iff] at hUC ⊢
    intro ε hε
    obtain ⟨δ, hδ, h⟩ := hUC ε hε
    refine ⟨δ, hδ, fun X hX Y hY hXY ↦ ?_⟩
    rw [dist_neg_neg]
    rw [Prod.dist_eq] at hXY
    exact h X.1 hX.1 Y.1 hY.1 (lt_of_le_of_lt (le_max_left _ _) hXY)
  obtain ⟨ω, hω, hle⟩ := exists_modulus_of_uniformContinuousOn (B := 2) hUC'
      fun (X : 𝔼 × ℝ) hX (Y : 𝔼 × ℝ) hY ↦ by
        rw [dist_eq_norm]
        refine (norm_sub_le _ _).trans_eq ?_
        rw [norm_neg, norm_neg, norm_inwardUnitNormal_of_isSmoothBoundedDomain hΩ hX.1,
          norm_inwardUnitNormal_of_isSmoothBoundedDomain hΩ hY.1]
        norm_num
  refine ⟨ω, hω, fun X hX Y hY ↦ ⟨?_, ?_⟩⟩
  · rw [← dist_eq_norm]
    exact hle X hX Y hY
  · rw [sub_self, abs_zero]
    exact dist_nonneg.trans (hle X hX Y hY)

end Dockery.Internal.Linf
