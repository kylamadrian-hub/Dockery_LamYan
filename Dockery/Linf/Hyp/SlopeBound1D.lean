/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.Linf.Hyp.SteadyState
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Topology.Order.IntermediateValue
import ReactionDiffusionLib.GilbargTrudinger.Internal.Ch09.W2nBridge
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.Analysis.Sobolev.WeakDeriv.MeasurePreserving

/-!
# The slope bound in one space dimension for bounded measurable `m` (Lemma 3.5.1)

"Let `d > 0` and `m ∈ L^∞(Ω)` with `m ≥ 0`, and let `θ > 0` solve `dθ'' + θ(m − θ) = 0` in `Ω`,
`θ' = 0` at both endpoints. Then at every `x ∈ Ω`, `d θ'(x)² ≤ (2/3)(θ(x)³ − θ♭³)`."

Proof as in the paper: on the monotone piece ending at `x` the function
`G = (d/2) θ'² − θ³/3` is monotone, since `G' = −m θ θ'` and `m ≥ 0`. For the strong solution
`θ ∈ W^{2,p}` the derivative `θ'` is absolutely continuous with `θ'' = D²θ` a.e., so
`G(t) − G(s) = ∫_s^t θ' (d θ'' − θ²)` (fundamental theorem of calculus for absolutely continuous
functions); the integrand is `−m θ θ'` a.e. The monotone piece ending at `x` is `(a', x)` with
`a'` the last zero of `θ'` before `x` (or the first zero after `x`).

## Main statements

* `Dockery.Internal.Linf.slope_bound_real_ae`: the statement on an interval of `ℝ`.
* `Dockery.Internal.Linf.slope_bound_linf`: for a positive strong steady state (H5) on an
  interval `Ω = (a, b) ⊆ ℝ¹`: `d ‖Dθ(x)‖² ≤ (2/3)(θ(x)³ − c³)` for `0 ≤ c ≤ θ` on `Ω̄`.

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, revision of 29 December 2026 (bounded measurable `m`), §3.5, Lemma 3.5.1.
-/

public section

namespace Dockery.Internal.Linf

open Set Filter Topology MeasureTheory TauCeti TauCeti.PDE ReactionDiffusionLib.GilbargTrudinger
open scoped Interval

/-! ### On an interval of `ℝ` -/

section Real

variable {p q : ℝ → ℝ} {s t : ℝ}

/-- A primitive is differentiable a.e. with derivative the integrand. -/
theorem ae_hasDerivAt_of_primitive (hst : s ≤ t) (hq : IntervalIntegrable q volume s t)
    (hp : ∀ r ∈ Icc s t, p r = p s + ∫ v in s..r, q v) :
    ∀ᵐ x, x ∈ Ioo s t → HasDerivAt p (q x) x := by
  filter_upwards [hq.ae_hasDerivAt_integral] with x hx hxst
  have hxI : x ∈ uIcc s t := by rw [uIcc_of_le hst]; exact Ioo_subset_Icc_self hxst
  have h := (hx hxI s left_mem_uIcc).const_add (p s)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hxst.1 hxst.2] with y hy
  exact hp y (Ioo_subset_Icc_self hy)

/-- A primitive is absolutely continuous. -/
theorem absolutelyContinuousOnInterval_of_primitive (hst : s ≤ t)
    (hq : IntervalIntegrable q volume s t) (hp : ∀ r ∈ Icc s t, p r = p s + ∫ v in s..r, q v) :
    AbsolutelyContinuousOnInterval p s t := by
  have h1 : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ p s) s t :=
    (LipschitzWith.const (p s)).lipschitzOnWith.absolutelyContinuousOnInterval
  refine (h1.add (hq.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)).congr ?_
  intro r hr
  rw [uIcc_of_le hst] at hr
  exact (hp r hr).symm

/-- `p(t)² − p(s)² = ∫_s^t 2 p p'` for a primitive `p` of `q`. -/
theorem sq_sub_sq_eq_integral (hst : s ≤ t) (hq : IntervalIntegrable q volume s t)
    (hp : ∀ r ∈ Icc s t, p r = p s + ∫ v in s..r, q v) :
    p t ^ 2 - p s ^ 2 = ∫ r in s..t, 2 * (p r * q r) := by
  have hac := absolutelyContinuousOnInterval_of_primitive hst hq hp
  have h := hac.integral_deriv_mul_eq_sub hac
  have hd := ae_hasDerivAt_of_primitive hst hq hp
  rw [show p t ^ 2 - p s ^ 2 = p t * p t - p s * p s by ring, ← h]
  refine intervalIntegral.integral_congr_ae ?_
  have ht : ∀ᵐ x : ℝ, x ≠ t := by simp [ae_iff, measure_singleton]
  filter_upwards [hd, ht] with x hx hxt hxI
  rw [uIoc_of_le hst] at hxI
  rw [(hx ⟨hxI.1, lt_of_le_of_ne hxI.2 hxt⟩).deriv]
  ring

variable {a b : ℝ} {f m : ℝ → ℝ} {d : ℝ}

/-- **The energy identity.** With `G = (d/2) p² − f³/3`, `f' = p`, `p' = q`:
`G(t) − G(s) = ∫_s^t p (d q − f²)` for `a ≤ s ≤ t ≤ b`. -/
theorem energy_sub_eq_integral (hfc : ContinuousOn f (Icc a b))
    (hpc : ContinuousOn p (Icc a b)) (hf : ∀ y ∈ Ioo a b, HasDerivAt f (p y) y)
    (hq : IntegrableOn q (Ioo a b))
    (hpq : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, p t - p s = ∫ r in s..t, q r)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t) :
    (d / 2 * p t ^ 2 - f t ^ 3 / 3) - (d / 2 * p s ^ 2 - f s ^ 3 / 3) =
      ∫ r in s..t, p r * (d * q r - f r ^ 2) := by
  have hsub : Icc s t ⊆ Icc a b := Icc_subset_Icc hs.1 ht.2
  have hsubo : Ioo s t ⊆ Ioo a b := Ioo_subset_Ioo hs.1 ht.2
  have hqi : IntervalIntegrable q volume s t := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hst]
    exact hq.mono_set hsubo
  have hp : ∀ r ∈ Icc s t, p r = p s + ∫ v in s..r, q v := fun r hr ↦ by
    rw [← hpq s hs r (hsub hr)]
    ring
  have h1 := sq_sub_sq_eq_integral hst hqi hp
  have hpc' : ContinuousOn p (uIcc s t) := by rw [uIcc_of_le hst]; exact hpc.mono hsub
  have hfc' : ContinuousOn f (uIcc s t) := by rw [uIcc_of_le hst]; exact hfc.mono hsub
  have h2 : f t * f t * f t - f s * f s * f s =
      ∫ r in s..t, ((p r * f r + f r * p r) * f r + f r * f r * p r) := by
    refine (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hst
      (((hfc.mono hsub).mul (hfc.mono hsub)).mul (hfc.mono hsub)) (fun y hy ↦ ?_)
      (ContinuousOn.intervalIntegrable ?_)).symm
    · have hy' := hf y (hsubo hy)
      exact (hy'.mul hy').mul hy'
    · exact ((hpc'.mul hfc').add (hfc'.mul hpc')).mul hfc' |>.add ((hfc'.mul hfc').mul hpc')
  have hpq_i : IntervalIntegrable (fun r ↦ p r * q r) volume s t := hqi.continuousOn_mul hpc'
  have hff_i : IntervalIntegrable (fun r ↦ (p r * f r + f r * p r) * f r + f r * f r * p r)
      volume s t := ContinuousOn.intervalIntegrable
    ((((hpc'.mul hfc').add (hfc'.mul hpc')).mul hfc').add ((hfc'.mul hfc').mul hpc'))
  have e : ∫ r in s..t, p r * (d * q r - f r ^ 2) =
      d / 2 * (∫ r in s..t, 2 * (p r * q r)) -
        1 / 3 * ∫ r in s..t, ((p r * f r + f r * p r) * f r + f r * f r * p r) := by
    rw [← intervalIntegral.integral_const_mul (d / 2),
      ← intervalIntegral.integral_const_mul (1 / 3),
      ← intervalIntegral.integral_sub ((hpq_i.const_mul 2).const_mul (d / 2))
        (hff_i.const_mul (1 / 3))]
    congr 1
    ext r
    ring
  rw [e]
  linear_combination (d / 2) * h1 - (1 / 3) * h2

/-- The monotone piece to the left of a point where `p > 0`: the last zero `a'` of `p` in
`[a, x]` satisfies `p(a') = 0` and `p > 0` on `(a', x]`. -/
theorem exists_last_zero (hpc : ContinuousOn p (Icc a b)) (hpa : p a = 0) {x : ℝ}
    (hx : x ∈ Ioo a b) (hpx : 0 < p x) :
    ∃ a' ∈ Icc a x, p a' = 0 ∧ a' < x ∧ ∀ y ∈ Ioo a' x, 0 < p y := by
  set Z := Icc a x ∩ p ⁻¹' {0}
  have hsub : Icc a x ⊆ Icc a b := Icc_subset_Icc le_rfl hx.2.le
  have hZc : IsClosed Z := (hpc.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc
    isClosed_singleton
  have hZne : Z.Nonempty := ⟨a, ⟨⟨le_rfl, hx.1.le⟩, hpa⟩⟩
  have hZb : BddAbove Z := ⟨x, fun y hy ↦ hy.1.2⟩
  have hmem := hZc.csSup_mem hZne hZb
  set a' := sSup Z
  have hne : a' ≠ x := fun h ↦ by
    have := hmem.2
    rw [h] at this
    exact hpx.ne' this
  refine ⟨a', hmem.1, hmem.2, lt_of_le_of_ne hmem.1.2 hne, fun y hy ↦ ?_⟩
  by_contra hle
  push Not at hle
  have hyx : y ≤ x := hy.2.le
  have hsy : Icc y x ⊆ Icc a b := Icc_subset_Icc (hmem.1.1.trans hy.1.le) hx.2.le
  obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc hyx (hpc.mono hsy) ⟨hle, hpx.le⟩
  have hzZ : z ∈ Z := ⟨⟨hmem.1.1.trans (hy.1.le.trans hz.1), hz.2⟩, hz0⟩
  have := le_csSup hZb hzZ
  linarith [hy.1, hz.1]

/-- The monotone piece to the right of a point where `p < 0`: the first zero `b'` of `p` in
`[x, b]` satisfies `p(b') = 0` and `p < 0` on `[x, b')`. -/
theorem exists_first_zero (hpc : ContinuousOn p (Icc a b)) (hpb : p b = 0) {x : ℝ}
    (hx : x ∈ Ioo a b) (hpx : p x < 0) :
    ∃ b' ∈ Icc x b, p b' = 0 ∧ x < b' ∧ ∀ y ∈ Ioo x b', p y < 0 := by
  set Z := Icc x b ∩ p ⁻¹' {0}
  have hsub : Icc x b ⊆ Icc a b := Icc_subset_Icc hx.1.le le_rfl
  have hZc : IsClosed Z := (hpc.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc
    isClosed_singleton
  have hZne : Z.Nonempty := ⟨b, ⟨⟨hx.2.le, le_rfl⟩, hpb⟩⟩
  have hZb : BddBelow Z := ⟨x, fun y hy ↦ hy.1.1⟩
  have hmem := hZc.csInf_mem hZne hZb
  set b' := sInf Z
  have hne : x ≠ b' := fun h ↦ by
    have := hmem.2
    rw [← h] at this
    exact hpx.ne this
  refine ⟨b', hmem.1, hmem.2, lt_of_le_of_ne hmem.1.1 hne, fun y hy ↦ ?_⟩
  by_contra hle
  push Not at hle
  have hxy : x ≤ y := hy.1.le
  have hsy : Icc x y ⊆ Icc a b := Icc_subset_Icc hx.1.le (hy.2.le.trans hmem.1.2)
  obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc hxy (hpc.mono hsy) ⟨hpx.le, hle⟩
  have hzZ : z ∈ Z := ⟨⟨hz.1, (hz.2.trans hy.2.le).trans hmem.1.2⟩, hz0⟩
  have := csInf_le hZb hzZ
  linarith [hy.2, hz.2]

/-- **Lemma 3.5.1 on an interval of `ℝ`.** Let `f, p` be continuous on `[a, b]` with `f' = p`
in `(a, b)`, `p(t) − p(s) = ∫_s^t q` with `q` integrable, `d q = f (f − m)` and `m ≥ 0` a.e.,
`f > 0` in `(a, b)`, `p(a) = p(b) = 0`, and `0 ≤ c ≤ f` on `[a, b]`. Then
`d p(x)² ≤ (2/3)(f(x)³ − c³)` for `x ∈ (a, b)`. -/
theorem slope_bound_real_ae {c : ℝ} (hfc : ContinuousOn f (Icc a b))
    (hpc : ContinuousOn p (Icc a b)) (hpa : p a = 0) (hpb : p b = 0)
    (hf : ∀ y ∈ Ioo a b, HasDerivAt f (p y) y) (hq : IntegrableOn q (Ioo a b))
    (hpq : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, p t - p s = ∫ r in s..t, q r)
    (heq : ∀ᵐ y ∂(volume.restrict (Ioo a b)), d * q y = f y * (f y - m y))
    (hm : ∀ᵐ y ∂(volume.restrict (Ioo a b)), 0 ≤ m y) (hfpos : ∀ y ∈ Ioo a b, 0 < f y)
    (hc0 : 0 ≤ c) (hc : ∀ y ∈ Icc a b, c ≤ f y) {x : ℝ} (hx : x ∈ Ioo a b) :
    d * p x ^ 2 ≤ 2 / 3 * (f x ^ 3 - c ^ 3) := by
  have hxI : x ∈ Icc a b := Ioo_subset_Icc_self hx
  have hcx : c ^ 3 ≤ f x ^ 3 := pow_le_pow_left₀ hc0 (hc x hxI) 3
  have key : ∀ a₀ ∈ Icc a b, p a₀ = 0 →
      d / 2 * p x ^ 2 - f x ^ 3 / 3 ≤ d / 2 * p a₀ ^ 2 - f a₀ ^ 3 / 3 →
      d * p x ^ 2 ≤ 2 / 3 * (f x ^ 3 - c ^ 3) := fun a₀ ha hpa₀ hle ↦ by
    have hca : c ^ 3 ≤ f a₀ ^ 3 := pow_le_pow_left₀ hc0 (hc a₀ ha) 3
    rw [hpa₀] at hle
    nlinarith
  -- the integrand `p (d q − f²) = −m f p` a.e.
  have hint : ∀ᵐ y ∂(volume.restrict (Ioo a b)),
      p y * (d * q y - f y ^ 2) = -(m y * f y * p y) := by
    filter_upwards [heq] with y hy
    rw [hy]
    ring
  have hpt : ∀ {s t : ℝ}, a ≤ s → t ≤ b →
      ∀ᵐ y ∂(volume.restrict (Icc s t)), y ∈ Ioo s t ∧
        p y * (d * q y - f y ^ 2) = -(m y * f y * p y) ∧ 0 ≤ m y := by
    intro s t hs ht
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo hs ht) (hint.and hm)] with y hy h'
    exact ⟨hy, h'⟩
  rcases lt_trichotomy (p x) 0 with h | h | h
  · obtain ⟨b', hb', hpb', hxb', hneg⟩ := exists_first_zero hpc hpb hx h
    have hb'I : b' ∈ Icc a b := ⟨hx.1.le.trans hb'.1, hb'.2⟩
    have hE := energy_sub_eq_integral (d := d) hfc hpc hf hq hpq hxI hb'I hb'.1
    have hnn : 0 ≤ ∫ r in x..b', p r * (d * q r - f r ^ 2) := by
      refine intervalIntegral.integral_nonneg_of_ae_restrict hb'.1 ?_
      filter_upwards [hpt hx.1.le hb'.2] with y hy
      obtain ⟨hyI, he, hm0⟩ := hy
      rw [Pi.zero_apply, he]
      have hfy := hfpos y (Ioo_subset_Ioo hx.1.le hb'.2 hyI)
      have := hneg y hyI
      have : m y * f y * p y ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hm0 hfy.le) this.le
      linarith
    exact key b' hb'I hpb' (by linarith)
  · rw [h]
    nlinarith
  · obtain ⟨a', ha', hpa', ha'x, hposy⟩ := exists_last_zero hpc hpa hx h
    have ha'I : a' ∈ Icc a b := ⟨ha'.1, ha'.2.trans hx.2.le⟩
    have hE := energy_sub_eq_integral (d := d) hfc hpc hf hq hpq ha'I hxI ha'.2
    have hnp : ∫ r in a'..x, p r * (d * q r - f r ^ 2) ≤ 0 := by
      have : 0 ≤ ∫ r in a'..x, -(p r * (d * q r - f r ^ 2)) := by
        refine intervalIntegral.integral_nonneg_of_ae_restrict ha'.2 ?_
        filter_upwards [hpt ha'.1 hx.2.le] with y hy
        obtain ⟨hyI, he, hm0⟩ := hy
        rw [Pi.zero_apply, he, neg_neg]
        have hfy := hfpos y (Ioo_subset_Ioo ha'.1 hx.2.le hyI)
        exact mul_nonneg (mul_nonneg hm0 hfy.le) (hposy y hyI).le
      rw [intervalIntegral.integral_neg] at this
      linarith
    exact key a' ha'I hpa' (by linarith)

end Real

/-! ### On an interval of `ℝ¹` -/

section Line

local notation "E₁" => EuclideanSpace ℝ (Fin 1)

/-- The coordinate line `ℝ ≃ ℝ¹`, `t ↦ (t)`. -/
@[expose] noncomputable def line1 : ℝ ≃L[ℝ] E₁ :=
  (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).symm.trans (EuclideanSpace.equiv (Fin 1) ℝ).symm

theorem line1_apply (t : ℝ) (j : Fin 1) : line1 t j = t := rfl

theorem line1_coord (x : E₁) : line1 (x 0) = x := by
  ext j
  rw [Subsingleton.elim j 0]
  rfl

theorem measurePreserving_line1 : MeasurePreserving line1 := by
  have h := (PiLp.volume_preserving_toLp (Fin 1)).comp
    (volume_preserving_funUnique (Fin 1) ℝ).symm
  convert h using 1
  funext t
  rfl

/-- In `ℝ¹`, the norm of a linear form `D` is `|D e₁|`. -/
theorem norm_eq_abs_apply_single (D : E₁ →L[ℝ] ℝ) : ‖D‖ = |D (EuclideanSpace.single 0 1)| := by
  have hv : ∀ v : E₁, v = v 0 • EuclideanSpace.single 0 1 := fun v ↦ by
    ext j
    rw [Subsingleton.elim j 0]
    simp
  have hn : ∀ v : E₁, ‖v‖ = |v 0| := fun v ↦ by
    rw [EuclideanSpace.norm_eq]
    simp [Real.sqrt_sq_eq_abs]
  refine le_antisymm (D.opNorm_le_bound (abs_nonneg _) fun v ↦ ?_) ?_
  · conv_lhs => rw [hv v]
    rw [map_smul, smul_eq_mul, Real.norm_eq_abs, abs_mul, hn v, mul_comm]
  · have h := D.le_opNorm (EuclideanSpace.single 0 1)
    have h1 : ‖(EuclideanSpace.single 0 (1 : ℝ) : E₁)‖ = 1 := by simp
    rwa [Real.norm_eq_abs, h1, mul_one] at h

/-- **Lemma 3.5.1** (joint paper, §3.5) for bounded measurable `m`: let `θ > 0` satisfy (H5)
on the interval `Ω = (a, b) ⊆ ℝ¹`, with `m ≥ 0` a.e. and `0 ≤ c ≤ θ` on `Ω̄`. Then
`d ‖Dθ(x)‖² ≤ (2/3)(θ(x)³ − c³)` for `x ∈ Ω`. Same conclusion as the classical
`Dockery.Internal.ThmC.slope_bound_one`. -/
theorem slope_bound_linf {Ω : Set E₁} {a b : ℝ} (hab : a < b)
    (hΩ : Ω = {x | a < x 0 ∧ x 0 < b}) {m θ : E₁ → ℝ} {d : ℝ} (hθ : IsSteadyLinf Ω m d θ)
    (hpos : ∀ x ∈ closure Ω, 0 < θ x) (hm : ∀ᵐ x ∂(volume.restrict Ω), 0 ≤ m x) {c : ℝ}
    (hc0 : 0 ≤ c) (hc : ∀ x ∈ closure Ω, c ≤ θ x) {x : E₁} (hx : x ∈ Ω) :
    d * ‖fderiv ℝ θ x‖ ^ 2 ≤ 2 / 3 * (θ x ^ 3 - c ^ 3) := by
  subst hΩ
  set Ω : Set E₁ := {x | a < x 0 ∧ x 0 < b} with hΩdef
  set L := line1
  have hΩo : IsOpen Ω :=
    (isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin 1)).continuous).inter
      (isOpen_lt (EuclideanSpace.proj (0 : Fin 1)).continuous continuous_const)
  have hpre : L ⁻¹' Ω = Ioo a b := by
    ext t
    exact Iff.rfl
  have himg : L '' Ioo a b ⊆ Ω := by
    rintro _ ⟨t, ht, rfl⟩
    exact ht
  have hmemcl : ∀ t ∈ Icc a b, L t ∈ closure Ω := fun t ht ↦
    closure_mono himg (image_closure_subset_closure_image L.continuous
      ⟨t, by rwa [closure_Ioo hab.ne], rfl⟩)
  have hfrA : L a ∈ frontier Ω :=
    ⟨hmemcl a ⟨le_rfl, hab.le⟩, by rw [hΩo.interior_eq]; exact fun h ↦ lt_irrefl a h.1⟩
  have hfrB : L b ∈ frontier Ω :=
    ⟨hmemcl b ⟨hab.le, le_rfl⟩, by rw [hΩo.interior_eq]; exact fun h ↦ lt_irrefl b h.2⟩
  have hmp := measurePreserving_line1
  have hme : MeasurableEmbedding L := L.toHomeomorph.measurableEmbedding
  have hmp' := hmp.restrict_preimage hΩo.measurableSet
  rw [hpre] at hmp'
  have hvol : volume Ω < ⊤ := by
    rw [← hmp.measure_preimage hΩo.measurableSet.nullMeasurableSet, hpre]
    exact measure_Ioo_lt_top
  have hfin : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.2 hvol.ne
  obtain ⟨Dθ, D2θ, hW, hDc, -, hF, hD, hL, hB⟩ := hθ.data hΩo
  have hW2 := hW 2 (by norm_num) (by norm_num)
  set f : ℝ → ℝ := fun t ↦ θ (L t)
  set p : ℝ → ℝ := fun t ↦ Dθ 0 (L t)
  set q : ℝ → ℝ := fun t ↦ D2θ 0 0 (L t)
  have hfc : ContinuousOn f (Icc a b) := hθ.1.comp L.continuous.continuousOn hmemcl
  have hpc : ContinuousOn p (Icc a b) := (hDc 0).comp L.continuous.continuousOn hmemcl
  have hpa : p a = 0 := by
    have h := hB (L a) hfrA
    rw [Fin.sum_univ_one, inwardUnitNormal_slab_of_eq_left 0 hab (line1_apply a 0)] at h
    simpa using h
  have hpb : p b = 0 := by
    have h := hB (L b) hfrB
    rw [Fin.sum_univ_one, inwardUnitNormal_slab_of_eq_right 0 hab (line1_apply b 0)] at h
    simpa using h
  have hf : ∀ y ∈ Ioo a b, HasDerivAt f (p y) y := fun y hy ↦ by
    have h := (hF (L y) hy).comp_hasDerivAt y (L : ℝ →L[ℝ] E₁).hasDerivAt
    have h1 : (∑ i, Dθ i (L y) • EuclideanSpace.proj (𝕜 := ℝ) i) ((L : ℝ →L[ℝ] E₁) 1) =
        p y := by
      simp only [Fin.sum_univ_one, smul_apply, smul_eq_mul]
      exact mul_one _
    exact h.congr_deriv h1
  have hq : IntegrableOn q (Ioo a b) := by
    rw [← hpre]
    exact (hmp.integrableOn_comp_preimage hme).2 ((hW2.2.2.2.1 0 0).integrable (by norm_num))
  have hpq : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, p t - p s = ∫ r in s..t, q r := by
    set O : TopologicalSpace.Opens E₁ := ⟨Ω, hΩo⟩
    have hW' : HasW2pWeakDerivs (O : Set E₁) 2 θ Dθ D2θ := hW2
    have h1 := hasWeakLineDerivOn_D2u hW' 0 0
    set U : E₁ → E₁ →L[ℝ] ℝ := fun x ↦ D2θ 0 0 x • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
    have hFw : HasWeakFDerivOn volume O (Dθ 0) U := by
      refine (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.hasWeakFDerivOn_of_forall
        h1.locallyIntegrableOn fun i ↦ ?_
      obtain rfl := Subsingleton.elim i 0
      simp only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
      exact h1.congr_ae_deriv (Eventually.of_forall fun x ↦ by simp [U])
    have hG := hFw.comp_continuousLinearEquiv (U := ⟨Ioo a b, isOpen_Ioo⟩) L hmp
      (fun t ht ↦ ht)
    have hG1 : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ p q 1 :=
      (hG.hasWeakLineDerivOn 1).congr_ae_deriv
        (Eventually.of_forall fun t ↦ by simp [U, L, q, line1_apply])
    intro s hs t ht
    exact (hG1.integral_eq_sub hq hpc EventuallyEq.rfl hs ht).symm
  have heq : ∀ᵐ y ∂(volume.restrict (Ioo a b)), d * q y = f y * (f y - m (L y)) := by
    filter_upwards [hmp'.quasiMeasurePreserving.ae hL] with y hy
    rw [Fin.sum_univ_one] at hy
    simp only [q, f]
    linarith
  have hm' : ∀ᵐ y ∂(volume.restrict (Ioo a b)), 0 ≤ m (L y) :=
    hmp'.quasiMeasurePreserving.ae hm
  have key := slope_bound_real_ae (m := fun y ↦ m (L y)) hfc hpc hpa hpb hf hq hpq heq hm'
    (fun y hy ↦ hpos _ (subset_closure hy)) hc0 (fun y hy ↦ hc _ (hmemcl y hy))
    (x := x 0) hx
  simp only [f, p, L, line1_coord] at key
  rw [norm_eq_abs_apply_single, sq_abs, hD x hx 0]
  exact key

end Line

end Dockery.Internal.Linf
