/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.Linf.Energy.TimeSlice
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
public import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# Time derivative of an integral functional along a function with weak time derivative

Let `u = (u₁, …, u_N)` be jointly continuous on `J × Ω̄` with weak time derivatives
`utⱼ ∈ L¹(Ω × (a, b))`, `[a, b] ⊆ J`. For a density `Φ(x, v)` that is differentiable in `v`, with
derivative `Φ'(x, v)`, and Lipschitz in `v` on a set `K` containing the values of `u`, the
functional `Ψ(t) = ∫_Ω Φ(x, u(t, x)) dx` satisfies
`Ψ(t) = Ψ(a) + ∫_a^t ∫_Ω Φ'(x, u(r, x)) (ut(x, r)) dx dr` for `t ∈ [a, b]`.
Hence `Ψ` is absolutely continuous on `[a, b]` and `Ψ'(t) = ∫_Ω Φ'(x, u(t, x)) (ut(x, t)) dx` for
almost every `t`.

The proof applies, for almost every `x`, the chain rule for absolutely continuous curves to
`t ↦ Φ(x, u(t, x))` (the slice is absolutely continuous by
`Dockery.Internal.Linf.ae_eq_add_integral_of_hasWeakLineDerivOn`), and then Fubini.

## Main statements

* `Dockery.Internal.Linf.sub_eq_integral_fderiv_comp`: the chain rule for a curve that is the
  primitive of an integrable function, composed with a function differentiable and Lipschitz on
  a set containing the curve.
* `Dockery.Internal.Linf.integral_comp_sub_eq_integral`: the integrated identity on `[a, b]`.
* `Dockery.Internal.Linf.integral_comp_eq_add_integral`: the identity for all `t ∈ [a, b]`.
* `Dockery.Internal.Linf.absolutelyContinuousOnInterval_of_eq_add_integral`,
  `Dockery.Internal.Linf.ae_hasDerivAt_of_eq_add_integral`: absolute continuity and the a.e.
  derivative of a constant plus a primitive.

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, revision of 29 December 2026 (bounded measurable `m`), §3.1 (the time derivative
  of the entropy, (3.1.11)).
-/

public section

namespace Dockery.Internal.Linf

open Set Filter Topology MeasureTheory TauCeti

variable {n N : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)

/-! ### The chain rule along an absolutely continuous curve -/

/-- **Chain rule for an integral curve.** Let `γ(t) = γ(a) + ∫_a^t γ'` on `[a, b]` with `γ'`
integrable on `(a, b)`, valued in a finite-dimensional space. If `Φ` has derivative `Φ' v` at
every `v ∈ K`, is Lipschitz on `K`, and `γ([a, b]) ⊆ K`, then
`Φ(γ(b)) − Φ(γ(a)) = ∫_a^b Φ'(γ(r)) (γ'(r)) dr`. -/
theorem sub_eq_integral_fderiv_comp {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {a b : ℝ} (hab : a ≤ b) {γ γ' : ℝ → V}
    (hγ' : IntegrableOn γ' (Ioo a b)) (hγ : ∀ t ∈ Icc a b, γ t = γ a + ∫ r in a..t, γ' r)
    {K : Set V} (hK : MapsTo γ (Icc a b) K) {Φ : V → ℝ} {Φ' : V → V →L[ℝ] ℝ}
    (hΦ : ∀ v ∈ K, HasFDerivAt Φ (Φ' v) v) {L : NNReal} (hL : LipschitzOnWith L Φ K) :
    Φ (γ b) - Φ (γ a) = ∫ r in a..b, Φ' (γ r) (γ' r) := by
  -- `γ` agrees with the primitive, which has weak derivative `γ'`
  have hw : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
      (fun t ↦ γ a + ∫ r in a..t, γ' r) γ' 1 := by
    have h := (hasWeakLineDerivOn_const (μ := volume) (Ω := ⟨Ioo a b, isOpen_Ioo⟩) (v := 1)
      (γ a)).add (hasWeakLineDerivOn_intervalIntegral_left hγ')
    exact h.congr_ae_deriv (EventuallyEq.of_eq (zero_add _))
  have hii : IntervalIntegrable γ' volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).2 hγ'
  have hγc : ContinuousOn γ (Icc a b) := by
    have h := intervalIntegral.continuousOn_primitive_interval' hii left_mem_uIcc
    rw [uIcc_of_le hab] at h
    exact (continuousOn_const.add h).congr hγ
  have hae : (fun t ↦ γ a + ∫ r in a..t, γ' r) =ᵐ[volume.restrict (Ioo a b)] γ :=
    (ae_restrict_iff' measurableSet_Ioo).2
      (Eventually.of_forall fun t ht ↦ (hγ t (Ioo_subset_Icc_self ht)).symm)
  have hac : AbsolutelyContinuousOnInterval γ a b :=
    hw.absolutelyContinuousOnInterval hγ' hγc hae hab
  have hK' : MapsTo γ (uIcc a b) K := by rwa [uIcc_of_le hab]
  have hacΦ : AbsolutelyContinuousOnInterval (Φ ∘ γ) a b :=
    hL.comp_absolutelyContinuousOnInterval hK' hac
  have hderiv := hw.ae_hasDerivAt (hγc.mono Ioo_subset_Icc_self) hae hab
  have hftc := hacΦ.integral_deriv_eq_sub
  simp only [Function.comp_apply] at hftc
  rw [← hftc]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [hderiv] with t ht htI
  have htI' : t ∈ Icc a b := by
    rw [uIoc_of_le hab] at htI
    exact Ioc_subset_Icc_self htI
  exact ((hΦ _ (hK htI')).comp_hasDerivAt t (ht htI)).deriv

/-- Componentwise evaluation of an interval integral of a function valued in `Fin N → ℝ`. -/
theorem intervalIntegral_pi_apply {f : ℝ → Fin N → ℝ} {a t : ℝ} (hat : a ≤ t)
    (hf : ∀ j, IntervalIntegrable (fun r ↦ f r j) volume a t) (j : Fin N) :
    (∫ r in a..t, f r) j = ∫ r in a..t, f r j := by
  rw [intervalIntegral.integral_of_le hat, intervalIntegral.integral_of_le hat]
  exact eval_integral (fun j ↦ (hf j).1) j

/-! ### The integrated energy identity on a cylinder -/

section Cylinder

variable {Ω : Set (EuclideanSpace ℝ (Fin n))} {J : Set ℝ} {a b : ℝ}
  {u : Fin N → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
  {ut : Fin N → EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
  {Φ : EuclideanSpace ℝ (Fin n) → (Fin N → ℝ) → ℝ}
  {Φ' : EuclideanSpace ℝ (Fin n) → (Fin N → ℝ) → (Fin N → ℝ) →L[ℝ] ℝ} {K : Set (Fin N → ℝ)}

/-- **Integrated energy identity.** Under the hypotheses of the slice lemma for every species,
if `Φ(x, ·)` has derivative `Φ'(x, v)` at every `v ∈ K`, is Lipschitz on `K` for `x ∈ Ω`, the
values `u(t, x)` lie in `K`, `x ↦ Φ(x, u(t, x))` is integrable for `t = a, b`, and
`Φ'(x, u(t, x)) (ut(x, t))` is integrable on `Ω × (a, b)`, then
`∫_Ω Φ(x, u(b, x)) − ∫_Ω Φ(x, u(a, x)) = ∫_a^b ∫_Ω Φ'(x, u(r, x)) (ut(x, r)) dx dr`. -/
theorem integral_comp_sub_eq_integral (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hJ : IsOpen J) (habJ : Icc a b ⊆ J) (hab : a < b)
    (hu : ∀ j, ContinuousOn (fun q : ℝ × 𝔼 ↦ u j q.1 q.2) (J ×ˢ closure Ω))
    (hut : ∀ j, IntegrableOn (ut j) (Ω ×ˢ Ioo a b))
    (hw : ∀ j, HasWeakLineDerivOn volume ⟨Ω ×ˢ Ioo a b, hΩ.prod isOpen_Ioo⟩
      (fun X ↦ u j X.2 X.1) (ut j) ((0 : 𝔼), (1 : ℝ)))
    (hK : ∀ t ∈ Icc a b, ∀ x ∈ Ω, (fun j ↦ u j t x) ∈ K)
    (hΦ : ∀ x ∈ Ω, ∀ v ∈ K, HasFDerivAt (Φ x) (Φ' x v) v)
    (hL : ∀ x ∈ Ω, ∃ L, LipschitzOnWith L (Φ x) K)
    (hia : IntegrableOn (fun x ↦ Φ x (fun j ↦ u j a x)) Ω)
    (hib : IntegrableOn (fun x ↦ Φ x (fun j ↦ u j b x)) Ω)
    (hD : IntegrableOn (fun X : 𝔼 × ℝ ↦ Φ' X.1 (fun j ↦ u j X.2 X.1) (fun j ↦ ut j X))
      (Ω ×ˢ Ioo a b)) :
    (∫ x in Ω, Φ x (fun j ↦ u j b x)) - ∫ x in Ω, Φ x (fun j ↦ u j a x) =
      ∫ r in a..b, ∫ x in Ω, Φ' x (fun j ↦ u j r x) (fun j ↦ ut j (x, r)) := by
  have hsl : ∀ᵐ x ∂(volume.restrict Ω), ∀ j, IntegrableOn (fun r ↦ ut j (x, r)) (Ioo a b) ∧
      ∀ t ∈ Icc a b, u j t x = u j a x + ∫ r in a..t, ut j (x, r) :=
    ae_all_iff.2 fun j ↦ ae_eq_add_integral_of_hasWeakLineDerivOn hΩ hΩb hJ habJ (hu j)
      (hut j) hab (hw j)
  -- the pointwise identity
  have hpt : ∀ᵐ x ∂(volume.restrict Ω),
      Φ x (fun j ↦ u j b x) - Φ x (fun j ↦ u j a x) =
        ∫ r in a..b, Φ' x (fun j ↦ u j r x) (fun j ↦ ut j (x, r)) := by
    filter_upwards [hsl, ae_restrict_mem hΩ.measurableSet] with x hx hxΩ
    obtain ⟨L, hLx⟩ := hL x hxΩ
    have hγ' : IntegrableOn (fun r ↦ fun j ↦ ut j (x, r)) (Ioo a b) :=
      Integrable.of_eval fun j ↦ (hx j).1
    refine sub_eq_integral_fderiv_comp hab.le hγ' (fun t ht ↦ ?_) (fun t ht ↦ hK t ht x hxΩ)
      (hΦ x hxΩ) hLx
    funext j
    have hii : ∀ j, IntervalIntegrable (fun r ↦ ut j (x, r)) volume a t := fun j ↦
      (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1).2
        ((hx j).1.mono_set (Ioo_subset_Ioo_right ht.2))
    rw [Pi.add_apply, intervalIntegral_pi_apply ht.1 hii j]
    exact (hx j).2 t ht
  -- Fubini
  have hD' : Integrable (fun X : 𝔼 × ℝ ↦ Φ' X.1 (fun j ↦ u j X.2 X.1) (fun j ↦ ut j X))
      ((volume.restrict Ω).prod (volume.restrict (Ioo a b))) := by
    rw [← volume_restrict_prod]; exact hD
  rw [← integral_sub hib hia, integral_congr_ae hpt]
  have hI : ∀ x, ∫ r in a..b, Φ' x (fun j ↦ u j r x) (fun j ↦ ut j (x, r)) =
      ∫ r in Ioo a b, Φ' x (fun j ↦ u j r x) (fun j ↦ ut j (x, r)) := fun x ↦ by
    rw [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo]
  simp only [hI]
  rw [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo]
  exact integral_integral_swap
    (f := fun x r ↦ Φ' x (fun j ↦ u j r x) (fun j ↦ ut j (x, r))) hD'

/-- **The energy identity for all times of the window.** With the hypotheses of
`integral_comp_sub_eq_integral` and `x ↦ Φ(x, u(t, x))` integrable for every `t ∈ [a, b]`,
`Ψ(t) = Ψ(a) + ∫_a^t ∫_Ω Φ'(x, u(r, x)) (ut(x, r)) dx dr` for every `t ∈ [a, b]`, where
`Ψ(t) = ∫_Ω Φ(x, u(t, x)) dx`. -/
theorem integral_comp_eq_add_integral (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hJ : IsOpen J) (habJ : Icc a b ⊆ J)
    (hu : ∀ j, ContinuousOn (fun q : ℝ × 𝔼 ↦ u j q.1 q.2) (J ×ˢ closure Ω))
    (hut : ∀ j, IntegrableOn (ut j) (Ω ×ˢ Ioo a b))
    (hw : ∀ j, HasWeakLineDerivOn volume ⟨Ω ×ˢ Ioo a b, hΩ.prod isOpen_Ioo⟩
      (fun X ↦ u j X.2 X.1) (ut j) ((0 : 𝔼), (1 : ℝ)))
    (hK : ∀ t ∈ Icc a b, ∀ x ∈ Ω, (fun j ↦ u j t x) ∈ K)
    (hΦ : ∀ x ∈ Ω, ∀ v ∈ K, HasFDerivAt (Φ x) (Φ' x v) v)
    (hL : ∀ x ∈ Ω, ∃ L, LipschitzOnWith L (Φ x) K)
    (hi : ∀ t ∈ Icc a b, IntegrableOn (fun x ↦ Φ x (fun j ↦ u j t x)) Ω)
    (hD : IntegrableOn (fun X : 𝔼 × ℝ ↦ Φ' X.1 (fun j ↦ u j X.2 X.1) (fun j ↦ ut j X))
      (Ω ×ˢ Ioo a b)) :
    ∀ t ∈ Icc a b, ∫ x in Ω, Φ x (fun j ↦ u j t x) = (∫ x in Ω, Φ x (fun j ↦ u j a x)) +
      ∫ r in a..t, ∫ x in Ω, Φ' x (fun j ↦ u j r x) (fun j ↦ ut j (x, r)) := by
  intro t ht
  rcases ht.1.eq_or_lt with hat | hat
  · subst hat; simp
  have hsub : Ω ×ˢ Ioo a t ⊆ Ω ×ˢ Ioo a b := prod_mono subset_rfl (Ioo_subset_Ioo_right ht.2)
  have hIcc : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
  have h := integral_comp_sub_eq_integral hΩ hΩb hJ (hIcc.trans habJ) hat hu
    (fun j ↦ (hut j).mono_set hsub)
    (fun j ↦ (hw j).mono (Ω' := ⟨Ω ×ˢ Ioo a t, hΩ.prod isOpen_Ioo⟩) hsub)
    (fun s hs ↦ hK s (hIcc hs)) hΦ hL (hi a ⟨le_rfl, hat.le.trans ht.2⟩) (hi t ht)
    (hD.mono_set hsub)
  linarith

/-- The time integrand `r ↦ ∫_Ω Φ'(x, u(r, x)) (ut(x, r)) dx` is integrable on `(a, b)`. -/
theorem integrableOn_integral_fderiv
    (hD : IntegrableOn (fun X : 𝔼 × ℝ ↦ Φ' X.1 (fun j ↦ u j X.2 X.1) (fun j ↦ ut j X))
      (Ω ×ˢ Ioo a b)) :
    IntegrableOn (fun r ↦ ∫ x in Ω, Φ' x (fun j ↦ u j r x) (fun j ↦ ut j (x, r))) (Ioo a b) := by
  rw [IntegrableOn, volume_restrict_prod] at hD
  exact hD.integral_prod_right

/-- **Absolute continuity in time.** A function given on `[a, b]` by a constant plus the primitive
of a function integrable on `(a, b)` is absolutely continuous on `[a, b]`. -/
theorem absolutelyContinuousOnInterval_of_eq_add_integral {Ψ D : ℝ → ℝ} (hab : a ≤ b)
    (hD : IntegrableOn D (Ioo a b)) (hΨ : ∀ t ∈ Icc a b, Ψ t = Ψ a + ∫ r in a..t, D r) :
    AbsolutelyContinuousOnInterval Ψ a b := by
  have hii : IntervalIntegrable D volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).2 hD
  have h := ((LipschitzWith.const (Ψ a)).lipschitzOnWith (s := uIcc a b)
    ).absolutelyContinuousOnInterval.add
    (hii.absolutelyContinuousOnInterval_intervalIntegral (c := a) left_mem_uIcc)
  refine h.congr fun t ht ↦ ?_
  rw [uIcc_of_le hab] at ht
  exact (hΨ t ht).symm

/-- **The a.e. derivative.** If `Ψ(t) = Ψ(a) + ∫_a^t D` on `[a, b]` with `D` integrable on
`(a, b)`, then `Ψ'(t) = D(t)` for almost every `t ∈ (a, b)`. -/
theorem ae_hasDerivAt_of_eq_add_integral {Ψ D : ℝ → ℝ} (hab : a ≤ b)
    (hD : IntegrableOn D (Ioo a b)) (hΨ : ∀ t ∈ Icc a b, Ψ t = Ψ a + ∫ r in a..t, D r) :
    ∀ᵐ t, t ∈ Ioo a b → HasDerivAt Ψ (D t) t := by
  have hii : IntervalIntegrable D volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).2 hD
  filter_upwards [hii.ae_hasDerivAt_integral] with t ht htI
  have htI' : t ∈ uIcc a b := by
    rw [uIcc_of_le hab]; exact Ioo_subset_Icc_self htI
  have h := (ht htI' a left_mem_uIcc).const_add (Ψ a)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [Icc_mem_nhds htI.1 htI.2] with s hs
  exact hΨ s hs

end Cylinder

end Dockery.Internal.Linf
