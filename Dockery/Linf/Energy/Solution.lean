/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.Linf.Energy.Entropy
public import Dockery.Frozen.Linf.Defs.IsStrongSolution
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# The entropy identity for strong solutions with bounded measurable `m`

For a strong solution of (1.1) in the sense of `Dockery.Linf.IsStrongSolution` (on each window
`Ω × (a, b)`, `0 < a < b`, `uᵢ ∈ W^{2,1}_q` with the equation a.e.), this file supplies the time
derivative `utᵢ` of the window together with the facts consumed by the energy layer: `utᵢ` is a
real weak time derivative of `uᵢ` and is integrable on the window. With positivity of `u` at
positive times (fact 2), the cumulative entropy satisfies
`ℰ(t) = ℰ(a) + ∫_a^t ∫_Ω entropyRate w f (u r) (ut(·, r))` on `[a, b]`.

The last statement replaces, for the a.e.-in-time route, the use of `HasDerivAt ℰ` at every
time in the integrability step of the convergence argument (joint paper (3.4.1)–(3.4.2)): an
entropy given by a primitive, bounded below, whose rate is a.e. at most `−g` with `g ≥ 0`
continuous, makes `g` integrable on `(c, ∞)`.

## Main statements

* `Dockery.Internal.Linf.exists_timeDeriv_of_isStrongSolution`: the window time derivative.
* `Dockery.Internal.Linf.exists_box_of_pos`: uniform bounds `δ ≤ uⱼ ≤ C` on `[a, b] × Ω̄`.
* `Dockery.Internal.Linf.exists_cumEntropy_eq_add_integral`: the entropy identity on a window.
* `Dockery.Internal.Linf.integrableOn_Ioi_of_eq_add_integral_le`: integrability in time from
  the integrated entropy inequality.

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, revision of 29 December 2026 (bounded measurable `m`), §1 (H), §3.1 (3.1.11),
  Proposition 3.4.1.
-/

public section

namespace Dockery.Internal.Linf

open Set Filter Topology MeasureTheory TauCeti Dockery.Proof
open ReactionDiffusionLib.LamLou ReactionDiffusionLib.ParabolicEmbedding

variable {n N : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)

/-! ### The window time derivative -/

/-- **The time derivative of a strong solution on a window.** For `0 < a < b`, each species has
a function `utⱼ` that is a real weak time derivative of `uⱼ` on `Ω × (a, b)`, is integrable
there, and is the time derivative in the strong form of (1.1) on the window: there are `ux`,
`uxx` with `uⱼ ∈ W^{2,1}_q(Ω × (a, b))` (`IsW21pSobolev`, derivatives `ut`, `ux`, `uxx`) and
`utⱼ − dⱼ Δuⱼ − (m − S) uⱼ = 0` a.e. on the window. -/
theorem exists_timeDeriv_of_isStrongSolution {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) {m : EuclideanSpace ℝ (Fin n) → ℝ}
    {d : Fin N → ℝ} {u₀ : Fin N → EuclideanSpace ℝ (Fin n) → ℝ}
    {u : Fin N → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : Dockery.Linf.IsStrongSolution Ω m d u₀ u) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ ut : Fin N → 𝔼 × ℝ → ℝ, ∀ j,
      IntegrableOn (ut j) (Ω ×ˢ Ioo a b) ∧
      HasWeakLineDerivOn volume ⟨Ω ×ˢ Ioo a b, hΩ.prod isOpen_Ioo⟩
        (fun X ↦ u j X.2 X.1) (ut j) ((0 : 𝔼), (1 : ℝ)) ∧
      ∃ (q : ℝ) (ux : Fin n → 𝔼 × ℝ → ℝ) (uxx : Fin n → Fin n → 𝔼 × ℝ → ℝ),
        (n : ℝ) + 2 < q ∧
        IsW21pSobolev q (Ω ×ˢ Ioo a b) (fun X ↦ (u j X.2 X.1 : ℂ)) (fun X ↦ (ut j X : ℂ))
          (fun i X ↦ (ux i X : ℂ)) (fun i k X ↦ (uxx i k X : ℂ)) ∧
        ∀ᵐ X ∂(volume.restrict (Ω ×ˢ Ioo a b)),
          ut j X - ∑ i, ∑ k, (d j • (1 : Matrix (Fin n) (Fin n) ℝ)) i k * uxx i k X -
            ∑ i, (0 : 𝔼) i * ux i X - (m X.1 - ∑ l, u l X.2 X.1) * u j X.2 X.1 = 0 := by
  have hQ : IsOpen (Ω ×ˢ Ioo a b) := hΩ.prod isOpen_Ioo
  have hfin : IsFiniteMeasure (volume.restrict (Ω ×ˢ Ioo a b)) := by
    rw [volume_restrict_prod]
    have : IsFiniteMeasure (volume.restrict Ω) :=
      isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
    infer_instance
  have key : ∀ j, ∃ utj : 𝔼 × ℝ → ℝ,
      IntegrableOn utj (Ω ×ˢ Ioo a b) ∧
      HasWeakLineDerivOn volume ⟨Ω ×ˢ Ioo a b, hQ⟩
        (fun X ↦ u j X.2 X.1) utj ((0 : 𝔼), (1 : ℝ)) ∧
      ∃ (q : ℝ) (ux : Fin n → 𝔼 × ℝ → ℝ) (uxx : Fin n → Fin n → 𝔼 × ℝ → ℝ),
        (n : ℝ) + 2 < q ∧
        IsW21pSobolev q (Ω ×ˢ Ioo a b) (fun X ↦ (u j X.2 X.1 : ℂ)) (fun X ↦ (utj X : ℂ))
          (fun i X ↦ (ux i X : ℂ)) (fun i k X ↦ (uxx i k X : ℂ)) ∧
        ∀ᵐ X ∂(volume.restrict (Ω ×ˢ Ioo a b)),
          utj X - ∑ i, ∑ k, (d j • (1 : Matrix (Fin n) (Fin n) ℝ)) i k * uxx i k X -
            ∑ i, (0 : 𝔼) i * ux i X - (m X.1 - ∑ l, u l X.2 X.1) * u j X.2 X.1 = 0 := by
    intro j
    obtain ⟨q, hq, hsol⟩ := (hu j).2.2.1
    obtain ⟨utj, ux, uxx, hW, heq⟩ := hsol a b ha hab
    have hq1 : (1 : ENNReal) ≤ ENNReal.ofReal q := by
      rw [ENNReal.one_le_ofReal]
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    have hint : IntegrableOn utj (Ω ×ˢ Ioo a b) := by
      have h : Integrable (fun x ↦ utj x) (volume.restrict (Ω ×ˢ Ioo a b)) := by
        simpa using (hW.2.2.2.1.integrable hq1).re
      exact h
    have hle : (⟨Ω ×ˢ Ioo a b, hQ⟩ : TopologicalSpace.Opens (𝔼 × ℝ)) ≤
        ⟨interior (Ω ×ˢ Ioo a b), isOpen_interior⟩ :=
      show Ω ×ˢ Ioo a b ⊆ interior (Ω ×ˢ Ioo a b) from hQ.interior_eq.ge
    exact ⟨utj, hint, hasWeakLineDerivOn_of_ofReal (hW.2.2.2.2.2.2.mono hle), q, ux, uxx, hq,
      hW, heq⟩
  choose ut hut using key
  exact ⟨ut, hut⟩

/-! ### Uniform bounds on compact time intervals -/

/-- **Uniform bounds on `[a, b] × Ω̄`.** If each `uⱼ` is continuous on `J × Ω̄` (`[a, b] ⊆ J`,
`Ω` bounded) and positive on `[a, b] × Ω̄`, there are `δ > 0` and `C` with
`δ ≤ uⱼ ≤ C` on `[a, b] × Ω̄`. -/
theorem exists_box_of_pos {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩb : Bornology.IsBounded Ω)
    {J : Set ℝ} {a b : ℝ} (habJ : Icc a b ⊆ J) {u : Fin N → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ∀ j, ContinuousOn (fun q : ℝ × 𝔼 ↦ u j q.1 q.2) (J ×ˢ closure Ω))
    (hpos : ∀ j, ∀ t ∈ Icc a b, ∀ x ∈ closure Ω, 0 < u j t x) :
    ∃ δ C : ℝ, 0 < δ ∧ ∀ j, ∀ t ∈ Icc a b, ∀ x ∈ closure Ω, δ ≤ u j t x ∧ u j t x ≤ C := by
  have hcpt : IsCompact (Icc a b ×ˢ closure Ω) := isCompact_Icc.prod hΩb.isCompact_closure
  have huc : ∀ j, ContinuousOn (fun q : ℝ × 𝔼 ↦ u j q.1 q.2) (Icc a b ×ˢ closure Ω) :=
    fun j ↦ (hu j).mono (prod_mono habJ subset_rfl)
  have hlow : ∀ j, ∃ δ > 0, ∀ q ∈ Icc a b ×ˢ closure Ω, δ ≤ u j q.1 q.2 := by
    intro j
    rcases (Icc a b ×ˢ closure Ω).eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun q hq ↦ by simp [he] at hq⟩
    obtain ⟨q₀, hq₀, hmin⟩ := hcpt.exists_isMinOn hne (huc j)
    exact ⟨u j q₀.1 q₀.2, hpos j _ hq₀.1 _ hq₀.2, fun q hq ↦ hmin hq⟩
  choose δ hδ hδle using hlow
  choose Cj hCj using fun j ↦ hcpt.exists_bound_of_continuousOn (huc j)
  refine ⟨(∑ j, (δ j)⁻¹ + 1)⁻¹, ∑ j, |Cj j|, ?_, fun j t ht x hx ↦ ⟨?_, ?_⟩⟩
  · have : 0 ≤ ∑ j, (δ j)⁻¹ := Finset.sum_nonneg fun j _ ↦ (inv_pos.2 (hδ j)).le
    positivity
  · have hle : (δ j)⁻¹ ≤ ∑ k, (δ k)⁻¹ + 1 := by
      have := Finset.single_le_sum (f := fun k ↦ (δ k)⁻¹)
        (fun k _ ↦ (inv_pos.2 (hδ k)).le) (Finset.mem_univ j)
      linarith
    calc (∑ k, (δ k)⁻¹ + 1)⁻¹ ≤ ((δ j)⁻¹)⁻¹ :=
          inv_anti₀ (inv_pos.2 (hδ j)) hle
      _ = δ j := inv_inv _
      _ ≤ u j t x := hδle j (t, x) ⟨ht, hx⟩
  · calc u j t x ≤ ‖u j t x‖ := Real.le_norm_self _
      _ ≤ Cj j := hCj j (t, x) ⟨ht, hx⟩
      _ ≤ |Cj j| := le_abs_self _
      _ ≤ ∑ k, |Cj k| := Finset.single_le_sum (f := fun k ↦ |Cj k|)
          (fun k _ ↦ abs_nonneg _) (Finset.mem_univ j)

/-! ### The entropy identity for strong solutions -/

/-- **The entropy identity for a strong solution on a window.** Let `u` be a strong solution
(`Dockery.Linf.IsStrongSolution`) on a bounded open `Ω`, positive on `(0, ∞) × Ω̄` (fact 2), and
let `w > 0`, `f` be continuous on `Ω̄`. For `0 < a < b` there is the window time derivative `ut`
of `exists_timeDeriv_of_isStrongSolution` such that, for every `t ∈ [a, b]`,
`ℰ(t) = ℰ(a) + ∫_a^t ∫_Ω entropyRate w f (u r) (ut(·, r))`, the rate is integrable on `(a, b)`,
and `ut` is the time derivative in the strong form of (1.1) on `Ω × (a, b)`. -/
theorem exists_cumEntropy_eq_add_integral {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) {m : EuclideanSpace ℝ (Fin n) → ℝ}
    {d : Fin N → ℝ} {u₀ : Fin N → EuclideanSpace ℝ (Fin n) → ℝ}
    {u : Fin N → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : Dockery.Linf.IsStrongSolution Ω m d u₀ u)
    (hpos : ∀ j, ∀ t > (0 : ℝ), ∀ x ∈ closure Ω, 0 < u j t x)
    {w f : Fin N → EuclideanSpace ℝ (Fin n) → ℝ} (hwc : ∀ j, ContinuousOn (w j) (closure Ω))
    (hwp : ∀ j, ∀ x ∈ closure Ω, 0 < w j x) (hf : ∀ i, ContinuousOn (f i) (closure Ω))
    {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ ut : Fin N → 𝔼 × ℝ → ℝ,
      (∀ j, ∃ (q : ℝ) (ux : Fin n → 𝔼 × ℝ → ℝ) (uxx : Fin n → Fin n → 𝔼 × ℝ → ℝ),
        (n : ℝ) + 2 < q ∧
        IsW21pSobolev q (Ω ×ˢ Ioo a b) (fun X ↦ (u j X.2 X.1 : ℂ)) (fun X ↦ (ut j X : ℂ))
          (fun i X ↦ (ux i X : ℂ)) (fun i k X ↦ (uxx i k X : ℂ)) ∧
        ∀ᵐ X ∂(volume.restrict (Ω ×ˢ Ioo a b)),
          ut j X - ∑ i, ∑ k, (d j • (1 : Matrix (Fin n) (Fin n) ℝ)) i k * uxx i k X -
            ∑ i, (0 : 𝔼) i * ux i X - (m X.1 - ∑ l, u l X.2 X.1) * u j X.2 X.1 = 0) ∧
      IntegrableOn
        (fun r ↦ ∫ x in Ω, entropyRate w f (fun j ↦ u j r) (fun j x ↦ ut j (x, r)) x)
        (Ioo a b) ∧
      ∀ t ∈ Icc a b, cumEntropy Ω w f u t = cumEntropy Ω w f u a +
        ∫ r in a..t, ∫ x in Ω, entropyRate w f (fun j ↦ u j r) (fun j x ↦ ut j (x, r)) x := by
  obtain ⟨ut, hut⟩ := exists_timeDeriv_of_isStrongSolution hΩ hΩb hu ha hab
  have hJ : Icc a b ⊆ Ioi 0 := fun t ht ↦ ha.trans_le ht.1
  have hcont : ∀ j, ContinuousOn (fun q : ℝ × 𝔼 ↦ u j q.1 q.2) (Ioi 0 ×ˢ closure Ω) :=
    fun j ↦ (hu j).1.mono (prod_mono Ioi_subset_Ici_self subset_rfl)
  have hpos' : ∀ j, ∀ t ∈ Icc a b, ∀ x ∈ closure Ω, 0 < u j t x := fun j t ht x hx ↦
    hpos j t (hJ ht) x hx
  obtain ⟨δ, C, hδ, hbox⟩ := exists_box_of_pos hΩb hJ hcont hpos'
  exact ⟨ut, fun j ↦ (hut j).2.2,
    integrableOn_entropyRate hΩ hΩb hJ hcont (fun j ↦ (hut j).1) hwc hwp hf hpos',
    cumEntropy_eq_add_integral hΩ hΩb isOpen_Ioi hJ hcont (fun j ↦ (hut j).1)
      (fun j ↦ (hut j).2.1) hwc hwp hf hδ hbox⟩

/-! ### Integrability in time from the integrated entropy inequality -/

/-- **Integrability in time from an integrated dissipation inequality** (the a.e. form of joint
paper (3.4.2)). If `ℰ(T) = ℰ(c) + ∫_c^T D` for `T ≥ c` with `D` interval integrable, `ℰ ≥ B` on
`[c, ∞)`, and `0 ≤ g ≤ −D` a.e. on `(c, ∞)` with `g` continuous on `[c, ∞)`, then `g` is
integrable on `(c, ∞)`. -/
theorem integrableOn_Ioi_of_eq_add_integral_le {ℰ D g : ℝ → ℝ} {c B : ℝ}
    (hℰ : ∀ T ∈ Ici c, ℰ T = ℰ c + ∫ s in c..T, D s)
    (hD : ∀ T ∈ Ici c, IntervalIntegrable D volume c T) (hlow : ∀ t ∈ Ici c, B ≤ ℰ t)
    (hg_cont : ContinuousOn g (Ici c)) (hg_nonneg : ∀ t ∈ Ici c, 0 ≤ g t)
    (hle : ∀ᵐ t, t ∈ Ioi c → g t ≤ -D t) : IntegrableOn g (Ioi c) := by
  have hgi : ∀ T, c ≤ T → IntervalIntegrable g volume c T := fun T hcT ↦
    (hg_cont.mono (by rw [uIcc_of_le hcT]; exact Icc_subset_Ici_self)).intervalIntegrable
  have hbound : ∀ T, c ≤ T → ∫ s in c..T, g s ≤ ℰ c - B := by
    intro T hcT
    have hmono : ∫ s in c..T, g s ≤ ∫ s in c..T, -D s := by
      refine intervalIntegral.integral_mono_ae_restrict hcT (hgi T hcT) (hD T hcT).neg ?_
      have hIoo : ∀ᵐ s ∂(volume.restrict (Icc c T)), s ∈ Ioo c T := by
        rw [ae_restrict_iff' measurableSet_Icc]
        have h1 : ∀ᵐ s ∂volume, s ≠ c := by rw [ae_iff]; simp
        have h2 : ∀ᵐ s ∂volume, s ≠ T := by rw [ae_iff]; simp
        filter_upwards [h1, h2] with s hs1 hs2 hs
        exact ⟨lt_of_le_of_ne hs.1 (Ne.symm hs1), lt_of_le_of_ne hs.2 hs2⟩
      filter_upwards [ae_restrict_of_ae hle, hIoo] with s hs hsI
      exact hs hsI.1
    rw [intervalIntegral.integral_neg] at hmono
    have := hℰ T hcT
    linarith [hlow T hcT]
  refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (ℰ c - B) c (b := id) ?_
    tendsto_id ?_
  · intro T
    dsimp only [id]
    rcases le_or_gt c T with hcT | hcT
    · exact ((hg_cont.mono Icc_subset_Ici_self).integrableOn_Icc).mono_set Ioc_subset_Icc_self
    · rw [Ioc_eq_empty (not_lt.2 hcT.le)]
      exact integrableOn_empty
  · filter_upwards [eventually_ge_atTop c] with T hcT
    dsimp only [id]
    refine le_trans (le_of_eq ?_) (hbound T hcT)
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le hcT] at hs
    exact Real.norm_of_nonneg (hg_nonneg s hs.1)

end Dockery.Internal.Linf
