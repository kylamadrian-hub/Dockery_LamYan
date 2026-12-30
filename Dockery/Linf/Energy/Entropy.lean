/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.Linf.Energy.ChainRule
public import Dockery.NestedGroups.Entropy.Derivative

/-!
# The entropy along a function with weak time derivative

The cumulative entropy of the joint paper, (3.1.11),
`ℰ(t) = ∫_Ω (S − ∑ᵢ fᵢ log Uᵢ)`, `Uᵢ = ∑_{j ≤ i} wⱼ uⱼ` (`Dockery.Proof.cumEntropy`), along a
function `u` with weak time derivatives `utⱼ ∈ L¹(Ω × (a, b))`, jointly continuous on `J × Ω̄`
(`J ⊇ [a, b]` open) with `δ ≤ uⱼ ≤ C` on `[a, b] × Ω̄` (`δ > 0`), satisfies
`ℰ(t) = ℰ(a) + ∫_a^t ∫_Ω ℰ̇(r)` for `t ∈ [a, b]`, where the integrand is the classical rate
`Dockery.Proof.entropyRate w f (u r) (ut(·, r))` (`∑ⱼ ∂ₜuⱼ − ∑ᵢ fᵢ (∑_{j≤i} wⱼ ∂ₜuⱼ)/Uᵢ`).
So `ℰ` is absolutely continuous on `[a, b]` and `ℰ'(t)` is the classical expression for almost
every `t`. No continuity of `∂ₜu` is used.

## Main statements

* `Dockery.Internal.Linf.entropyFn`, `Dockery.Internal.Linf.entropyFn'`: the entropy density as
  a function of the values `v ∈ ℝᴺ`, and its derivative.
* `Dockery.Internal.Linf.cumEntropy_eq_add_integral`: the integrated identity.
* `Dockery.Internal.Linf.absolutelyContinuousOnInterval_cumEntropy`,
  `Dockery.Internal.Linf.ae_hasDerivAt_cumEntropy`.

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, revision of 29 December 2026 (bounded measurable `m`), §3.1, (3.1.11).
-/

public section

namespace Dockery.Internal.Linf

open Set Filter Topology MeasureTheory TauCeti Dockery.Proof

variable {n N : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)

/-! ### The entropy density as a function of the values -/

/-- The partial weighted mass `v ↦ ∑_{j ≤ i} wⱼ(x) vⱼ` as a continuous linear map. -/
noncomputable def cumL (w : Fin N → 𝔼 → ℝ) (x : 𝔼) (i : Fin N) : (Fin N → ℝ) →L[ℝ] ℝ :=
  ∑ j ∈ Finset.Iic i, w j x • ContinuousLinearMap.proj j

theorem cumL_apply (w : Fin N → 𝔼 → ℝ) (x : 𝔼) (i : Fin N) (v : Fin N → ℝ) :
    cumL w x i v = ∑ j ∈ Finset.Iic i, w j x * v j := by
  simp [cumL]

/-- The entropy density `v ↦ ∑ⱼ vⱼ − ∑ᵢ fᵢ(x) log (∑_{j ≤ i} wⱼ(x) vⱼ)`. -/
noncomputable def entropyFn (w f : Fin N → 𝔼 → ℝ) (x : 𝔼) (v : Fin N → ℝ) : ℝ :=
  ∑ j, v j - ∑ i, f i x * Real.log (∑ j ∈ Finset.Iic i, w j x * v j)

/-- The derivative of `entropyFn` in `v`. -/
noncomputable def entropyFn' (w f : Fin N → 𝔼 → ℝ) (x : 𝔼) (v : Fin N → ℝ) :
    (Fin N → ℝ) →L[ℝ] ℝ :=
  (∑ j, ContinuousLinearMap.proj j) - ∑ i, f i x • ((cumL w x i v)⁻¹ • cumL w x i)

theorem entropyFn'_apply (w f : Fin N → 𝔼 → ℝ) (x : 𝔼) (v vt : Fin N → ℝ) :
    entropyFn' w f x v vt = ∑ j, vt j - ∑ i, f i x *
      ((∑ j ∈ Finset.Iic i, w j x * vt j) / ∑ j ∈ Finset.Iic i, w j x * v j) := by
  simp [entropyFn', cumL_apply, div_eq_inv_mul]

theorem entropyDensity_eq_entropyFn (w f : Fin N → 𝔼 → ℝ) (v : Fin N → 𝔼 → ℝ) (x : 𝔼) :
    entropyDensity w f v x = entropyFn w f x (fun j ↦ v j x) := by
  simp only [entropyDensity, entropyFn, cumMassFn]

theorem entropyRate_eq_entropyFn' (w f v vt : Fin N → 𝔼 → ℝ) (x : 𝔼) :
    entropyRate w f v vt x = entropyFn' w f x (fun j ↦ v j x) (fun j ↦ vt j x) := by
  rw [entropyFn'_apply]
  rfl

/-- `entropyFn` has the derivative `entropyFn'` where all partial masses are nonzero. -/
theorem hasFDerivAt_entropyFn (w f : Fin N → 𝔼 → ℝ) (x : 𝔼) {v : Fin N → ℝ}
    (hv : ∀ i, cumL w x i v ≠ 0) : HasFDerivAt (entropyFn w f x) (entropyFn' w f x v) v := by
  have h1 : HasFDerivAt (fun v : Fin N → ℝ ↦ ∑ j, v j)
      (∑ j : Fin N, (ContinuousLinearMap.proj j : (Fin N → ℝ) →L[ℝ] ℝ)) v :=
    HasFDerivAt.fun_sum fun j _ ↦ hasFDerivAt_apply j v
  have h2 : ∀ i ∈ (Finset.univ : Finset (Fin N)),
      HasFDerivAt (fun v : Fin N → ℝ ↦ f i x * Real.log (∑ j ∈ Finset.Iic i, w j x * v j))
        (f i x • ((cumL w x i v)⁻¹ • cumL w x i)) v := by
    intro i _
    have hl := ((cumL w x i).hasFDerivAt (x := v)).log (hv i)
    have := hl.const_mul (f i x)
    simpa only [cumL_apply] using this
  exact h1.sub (HasFDerivAt.fun_sum h2)

theorem contDiffAt_entropyFn (w f : Fin N → 𝔼 → ℝ) (x : 𝔼) {v : Fin N → ℝ}
    (hv : ∀ i, cumL w x i v ≠ 0) : ContDiffAt ℝ 1 (entropyFn w f x) v := by
  unfold entropyFn
  refine (ContDiffAt.sum fun j _ ↦ (contDiff_apply ℝ (fun _ : Fin N ↦ ℝ) j).contDiffAt).sub
    (ContDiffAt.sum fun i _ ↦ contDiffAt_const.mul (ContDiffAt.log ?_ ?_))
  · exact ContDiffAt.sum fun j _ ↦
      contDiffAt_const.mul (contDiff_apply ℝ (fun _ : Fin N ↦ ℝ) j).contDiffAt
  · simpa only [cumL_apply] using hv i

/-! ### The box of values -/

/-- The box `[δ, C]ᴺ`. -/
def valueBox (N : ℕ) (δ C : ℝ) : Set (Fin N → ℝ) := Set.univ.pi fun _ ↦ Icc δ C

theorem cumL_pos {w : Fin N → 𝔼 → ℝ} {x : 𝔼} (hw : ∀ j, 0 < w j x) {δ C : ℝ} (hδ : 0 < δ)
    {v : Fin N → ℝ} (hv : v ∈ valueBox N δ C) (i : Fin N) : 0 < cumL w x i v := by
  rw [cumL_apply]
  exact Finset.sum_pos (fun j _ ↦ mul_pos (hw j)
    (hδ.trans_le ((mem_univ_pi.1 hv) j).1)) ⟨i, Finset.mem_Iic.2 le_rfl⟩

theorem exists_lipschitzOnWith_entropyFn {w f : Fin N → 𝔼 → ℝ} {x : 𝔼} (hw : ∀ j, 0 < w j x)
    {δ C : ℝ} (hδ : 0 < δ) : ∃ L, LipschitzOnWith L (entropyFn w f x) (valueBox N δ C) := by
  have hcd : ContDiffOn ℝ 1 (entropyFn w f x) (valueBox N δ C) := fun v hv ↦
    (contDiffAt_entropyFn w f x fun i ↦ (cumL_pos hw hδ hv i).ne').contDiffWithinAt
  exact hcd.exists_lipschitzOnWith one_ne_zero (convex_pi fun _ _ ↦ convex_Icc δ C)
    (isCompact_univ_pi fun _ ↦ isCompact_Icc)

/-! ### The entropy identity -/

section Cylinder

variable {Ω : Set (EuclideanSpace ℝ (Fin n))} {J : Set ℝ} {a b : ℝ}

/-- A function continuous on `[a, b] × Ω̄` times an integrable function is integrable on the
cylinder `Ω × (a, b)`. -/
theorem integrableOn_coeff_mul (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {c : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hc : ContinuousOn (fun q : ℝ × 𝔼 ↦ c q.1 q.2) (Icc a b ×ˢ closure Ω))
    {h : 𝔼 × ℝ → ℝ} (hh : IntegrableOn h (Ω ×ˢ Ioo a b)) :
    IntegrableOn (fun X : 𝔼 × ℝ ↦ c X.2 X.1 * h X) (Ω ×ˢ Ioo a b) := by
  obtain ⟨Cc, hCc⟩ := exists_bound_of_continuousOn_prod hΩb isCompact_Icc hc
  refine hh.bdd_mul ((continuousOn_swap_of_continuousOn_prod Ioo_subset_Icc_self hc
    ).aestronglyMeasurable (hΩ.prod isOpen_Ioo).measurableSet) (c := Cc) ?_
  exact (ae_restrict_iff' (hΩ.prod isOpen_Ioo).measurableSet).2 (Eventually.of_forall
    fun X hX ↦ hCc X.2 (Ioo_subset_Icc_self hX.2) X.1 (subset_closure hX.1))

variable {u : Fin N → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
  {ut : Fin N → EuclideanSpace ℝ (Fin n) × ℝ → ℝ} {w f : Fin N → EuclideanSpace ℝ (Fin n) → ℝ}
  {δ C : ℝ}

/-- The rate integrand is integrable on the cylinder. -/
theorem integrableOn_entropyFn' (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (habJ : Icc a b ⊆ J)
    (hu : ∀ j, ContinuousOn (fun q : ℝ × 𝔼 ↦ u j q.1 q.2) (J ×ˢ closure Ω))
    (hut : ∀ j, IntegrableOn (ut j) (Ω ×ˢ Ioo a b))
    (hwc : ∀ j, ContinuousOn (w j) (closure Ω)) (hwp : ∀ j, ∀ x ∈ closure Ω, 0 < w j x)
    (hf : ∀ i, ContinuousOn (f i) (closure Ω))
    (hpos : ∀ j, ∀ t ∈ Icc a b, ∀ x ∈ closure Ω, 0 < u j t x) :
    IntegrableOn (fun X : 𝔼 × ℝ ↦ entropyFn' w f X.1 (fun j ↦ u j X.2 X.1) (fun j ↦ ut j X))
      (Ω ×ˢ Ioo a b) := by
  have hsnd : ∀ {g : 𝔼 → ℝ}, ContinuousOn g (closure Ω) →
      ContinuousOn (fun q : ℝ × 𝔼 ↦ g q.2) (Icc a b ×ˢ closure Ω) := fun hg ↦
    hg.comp continuous_snd.continuousOn fun _ hq ↦ (mem_prod.1 hq).2
  have huc : ∀ j, ContinuousOn (fun q : ℝ × 𝔼 ↦ u j q.1 q.2) (Icc a b ×ˢ closure Ω) :=
    fun j ↦ (hu j).mono (prod_mono habJ subset_rfl)
  have hUpos : ∀ i, ∀ q ∈ Icc a b ×ˢ closure Ω,
      0 < ∑ k ∈ Finset.Iic i, w k q.2 * u k q.1 q.2 := fun i q hq ↦
    Finset.sum_pos (fun k _ ↦ mul_pos (hwp k q.2 hq.2) (hpos k q.1 hq.1 q.2 hq.2))
      ⟨i, Finset.mem_Iic.2 le_rfl⟩
  have hcoef : ∀ i j, ContinuousOn (fun q : ℝ × 𝔼 ↦
      f i q.2 * (∑ k ∈ Finset.Iic i, w k q.2 * u k q.1 q.2)⁻¹ * w j q.2)
      (Icc a b ×ˢ closure Ω) := fun i j ↦
    ((hsnd (hf i)).mul ((continuousOn_finsetSum _ fun k _ ↦ (hsnd (hwc k)).mul (huc k)).inv₀
      fun q hq ↦ (hUpos i q hq).ne')).mul (hsnd (hwc j))
  have hint := (integrable_finsetSum Finset.univ fun j _ ↦ hut j).sub
    (integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum (Finset.Iic i)
      fun j _ ↦ integrableOn_coeff_mul hΩ hΩb
        (c := fun t x ↦ f i x * (∑ k ∈ Finset.Iic i, w k x * u k t x)⁻¹ * w j x)
        (hcoef i j) (hut j))
  refine IntegrableOn.congr_fun hint (fun X _ ↦ ?_) (hΩ.prod isOpen_Ioo).measurableSet
  simp only [entropyFn'_apply, Pi.sub_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [div_eq_inv_mul, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- **The entropy identity a.e. in time.** For `u` jointly continuous on `J × Ω̄` with weak
time derivatives `utⱼ ∈ L¹(Ω × (a, b))`, `[a, b] ⊆ J`, and `δ ≤ uⱼ ≤ C` on `[a, b] × Ω̄`
(`δ > 0`), weights `w > 0` and coefficients `f` continuous on `Ω̄`:
`ℰ(t) = ℰ(a) + ∫_a^t ∫_Ω entropyRate w f (u r) (ut(·, r))` for every `t ∈ [a, b]`. -/
theorem cumEntropy_eq_add_integral (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hJ : IsOpen J) (habJ : Icc a b ⊆ J)
    (hu : ∀ j, ContinuousOn (fun q : ℝ × 𝔼 ↦ u j q.1 q.2) (J ×ˢ closure Ω))
    (hut : ∀ j, IntegrableOn (ut j) (Ω ×ˢ Ioo a b))
    (hw : ∀ j, HasWeakLineDerivOn volume ⟨Ω ×ˢ Ioo a b, hΩ.prod isOpen_Ioo⟩
      (fun X ↦ u j X.2 X.1) (ut j) ((0 : 𝔼), (1 : ℝ)))
    (hwc : ∀ j, ContinuousOn (w j) (closure Ω)) (hwp : ∀ j, ∀ x ∈ closure Ω, 0 < w j x)
    (hf : ∀ i, ContinuousOn (f i) (closure Ω)) (hδ : 0 < δ)
    (hbox : ∀ j, ∀ t ∈ Icc a b, ∀ x ∈ closure Ω, δ ≤ u j t x ∧ u j t x ≤ C) :
    ∀ t ∈ Icc a b, cumEntropy Ω w f u t = cumEntropy Ω w f u a +
      ∫ r in a..t, ∫ x in Ω, entropyRate w f (fun j ↦ u j r) (fun j x ↦ ut j (x, r)) x := by
  have hK : ∀ t ∈ Icc a b, ∀ x ∈ closure Ω, (fun j ↦ u j t x) ∈ valueBox N δ C :=
    fun t ht x hx ↦ mem_univ_pi.2 fun j ↦ hbox j t ht x hx
  have hpos : ∀ j, ∀ t ∈ Icc a b, ∀ x ∈ closure Ω, 0 < u j t x := fun j t ht x hx ↦
    hδ.trans_le (hbox j t ht x hx).1
  have hi : ∀ t ∈ Icc a b, IntegrableOn (fun x ↦ entropyFn w f x (fun j ↦ u j t x)) Ω := by
    intro t ht
    have hut0 : ∀ j, ContinuousOn (u j t) (closure Ω) := fun j ↦
      continuousOn_slice_of_continuousOn_prod (hu j) (habJ ht)
    refine integrableOn_of_continuousOn_closure hΩb ?_
    unfold entropyFn
    refine (continuousOn_finsetSum _ fun j _ ↦ hut0 j).sub
      (continuousOn_finsetSum _ fun i _ ↦ (hf i).mul ?_)
    refine ContinuousOn.log (continuousOn_finsetSum _ fun j _ ↦ (hwc j).mul (hut0 j))
      fun x hx ↦ ?_
    exact (Finset.sum_pos (fun k _ ↦ mul_pos (hwp k x hx) (hpos k t ht x hx))
      ⟨i, Finset.mem_Iic.2 le_rfl⟩).ne'
  have h := integral_comp_eq_add_integral hΩ hΩb hJ habJ hu hut hw
    (fun t ht x hx ↦ hK t ht x (subset_closure hx))
    (fun x hx v hv ↦ hasFDerivAt_entropyFn w f x fun i ↦
      (cumL_pos (fun j ↦ hwp j x (subset_closure hx)) hδ hv i).ne')
    (fun x hx ↦ exists_lipschitzOnWith_entropyFn (fun j ↦ hwp j x (subset_closure hx)) hδ) hi
    (integrableOn_entropyFn' hΩ hΩb habJ hu hut hwc hwp hf hpos)
  intro t ht
  simp only [cumEntropy, entropyDensity_eq_entropyFn, entropyRate_eq_entropyFn']
  exact h t ht

/-- The entropy rate `r ↦ ∫_Ω entropyRate w f (u r) (ut(·, r))` is integrable on `(a, b)`. -/
theorem integrableOn_entropyRate (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (habJ : Icc a b ⊆ J)
    (hu : ∀ j, ContinuousOn (fun q : ℝ × 𝔼 ↦ u j q.1 q.2) (J ×ˢ closure Ω))
    (hut : ∀ j, IntegrableOn (ut j) (Ω ×ˢ Ioo a b))
    (hwc : ∀ j, ContinuousOn (w j) (closure Ω)) (hwp : ∀ j, ∀ x ∈ closure Ω, 0 < w j x)
    (hf : ∀ i, ContinuousOn (f i) (closure Ω))
    (hpos : ∀ j, ∀ t ∈ Icc a b, ∀ x ∈ closure Ω, 0 < u j t x) :
    IntegrableOn (fun r ↦ ∫ x in Ω, entropyRate w f (fun j ↦ u j r) (fun j x ↦ ut j (x, r)) x)
      (Ioo a b) := by
  simp only [entropyRate_eq_entropyFn']
  exact integrableOn_integral_fderiv
    (integrableOn_entropyFn' hΩ hΩb habJ hu hut hwc hwp hf hpos)

/-- **Absolute continuity of the entropy** on `[a, b]`, under the hypotheses of
`cumEntropy_eq_add_integral`. -/
theorem absolutelyContinuousOnInterval_cumEntropy (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hJ : IsOpen J) (habJ : Icc a b ⊆ J) (hab : a ≤ b)
    (hu : ∀ j, ContinuousOn (fun q : ℝ × 𝔼 ↦ u j q.1 q.2) (J ×ˢ closure Ω))
    (hut : ∀ j, IntegrableOn (ut j) (Ω ×ˢ Ioo a b))
    (hw : ∀ j, HasWeakLineDerivOn volume ⟨Ω ×ˢ Ioo a b, hΩ.prod isOpen_Ioo⟩
      (fun X ↦ u j X.2 X.1) (ut j) ((0 : 𝔼), (1 : ℝ)))
    (hwc : ∀ j, ContinuousOn (w j) (closure Ω)) (hwp : ∀ j, ∀ x ∈ closure Ω, 0 < w j x)
    (hf : ∀ i, ContinuousOn (f i) (closure Ω)) (hδ : 0 < δ)
    (hbox : ∀ j, ∀ t ∈ Icc a b, ∀ x ∈ closure Ω, δ ≤ u j t x ∧ u j t x ≤ C) :
    AbsolutelyContinuousOnInterval (cumEntropy Ω w f u) a b :=
  absolutelyContinuousOnInterval_of_eq_add_integral hab
    (integrableOn_entropyRate hΩ hΩb habJ hu hut hwc hwp hf fun j t ht x hx ↦
      hδ.trans_le (hbox j t ht x hx).1)
    (cumEntropy_eq_add_integral hΩ hΩb hJ habJ hu hut hw hwc hwp hf hδ hbox)

/-- **The entropy derivative a.e.** Under the hypotheses of `cumEntropy_eq_add_integral`, for
almost every `t ∈ (a, b)`, `ℰ'(t) = ∫_Ω entropyRate w f (u t) (ut(·, t))`. -/
theorem ae_hasDerivAt_cumEntropy (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hJ : IsOpen J) (habJ : Icc a b ⊆ J) (hab : a ≤ b)
    (hu : ∀ j, ContinuousOn (fun q : ℝ × 𝔼 ↦ u j q.1 q.2) (J ×ˢ closure Ω))
    (hut : ∀ j, IntegrableOn (ut j) (Ω ×ˢ Ioo a b))
    (hw : ∀ j, HasWeakLineDerivOn volume ⟨Ω ×ˢ Ioo a b, hΩ.prod isOpen_Ioo⟩
      (fun X ↦ u j X.2 X.1) (ut j) ((0 : 𝔼), (1 : ℝ)))
    (hwc : ∀ j, ContinuousOn (w j) (closure Ω)) (hwp : ∀ j, ∀ x ∈ closure Ω, 0 < w j x)
    (hf : ∀ i, ContinuousOn (f i) (closure Ω)) (hδ : 0 < δ)
    (hbox : ∀ j, ∀ t ∈ Icc a b, ∀ x ∈ closure Ω, δ ≤ u j t x ∧ u j t x ≤ C) :
    ∀ᵐ t, t ∈ Ioo a b → HasDerivAt (cumEntropy Ω w f u)
      (∫ x in Ω, entropyRate w f (fun j ↦ u j t) (fun j x ↦ ut j (x, t)) x) t :=
  ae_hasDerivAt_of_eq_add_integral hab
    (integrableOn_entropyRate hΩ hΩb habJ hu hut hwc hwp hf fun j t ht x hx ↦
      hδ.trans_le (hbox j t ht x hx).1)
    (cumEntropy_eq_add_integral hΩ hΩb hJ habJ hu hut hw hwc hwp hf hδ hbox)

end Cylinder

end Dockery.Internal.Linf
