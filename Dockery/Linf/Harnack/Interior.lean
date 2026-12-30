/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.Linf.ThmC.Steps
public import Dockery.Linf.Facts.Basic
import Dockery.Linf.Facts.Bound
import ReactionDiffusionLib.LamLou.Internal.Ch01Huska.Harnack
import ReactionDiffusionLib.LamLou.Internal.Ch01Huska.Translate

/-!
# Interior Harnack inequality for strong solutions, uniform in time

Each species `uᵢ ≥ 0` of a strong solution of (1.1) solves the linear equation
`∂ₜv = dᵢ Δv + c v`, `c = m − S`. After replacing `m` by its truncation (a representative bounded
at every point), `c` is bounded on `Ω × (0, ∞)` by `|K| + N M` (fact 1, `0 ≤ uⱼ ≤ M`). The
interior Harnack inequality `Ch01Huska.harnack_meas` of ReactionDiffusionLib, whose constant
depends only on `Ω`, the compact set, the times and the bounds of the coefficients, applied on the
windows `Ω × (t − 1, t + 1)` translated to `Ω × (0, 2)`, gives a constant uniform in `t ≥ 1`.

## Main statements

* `Dockery.Internal.Linf.IsParabolicStrongSolution.comp_add_right`: translation of strong
  solutions.
* `Dockery.Internal.Linf.harnack_species`: the inequality for one species.
* `Dockery.Internal.Linf.harnack_linf`: `LinfHarnack`.

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, revision of 29 December 2026 (bounded measurable `m`), §4.5, proof of Theorem C.
* J. Húska, *Harnack inequality and exponential separation for oblique derivative problems on
  Lipschitz domains*, J. Differential Equations 226 (2006), Proposition 3.7, p. 553.
-/

public section

namespace Dockery.Internal.Linf

open Set Filter Topology MeasureTheory TauCeti.PDE ReactionDiffusionLib.LamLou
open ReactionDiffusionLib.LamLou.Internal.Ch01Huska

variable {n N : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)

/-- **Translation of strong solutions.** -/
theorem IsParabolicStrongSolution.comp_add_right {q : ℝ} {Q : Set (𝔼 × ℝ)}
    (hQ : MeasurableSet Q) (h : 𝔼 × ℝ) {a : 𝔼 × ℝ → Matrix (Fin n) (Fin n) ℝ}
    {b : 𝔼 × ℝ → 𝔼} {c f u : 𝔼 × ℝ → ℝ} (hu : IsParabolicStrongSolution q Q a b c f u) :
    IsParabolicStrongSolution q ((· + h) ⁻¹' Q) (fun X ↦ a (X + h)) (fun X ↦ b (X + h))
      (fun X ↦ c (X + h)) (fun X ↦ f (X + h)) (fun X ↦ u (X + h)) := by
  obtain ⟨ut, ux, uxx, hW, heq⟩ := hu
  exact ⟨fun X ↦ ut (X + h), fun i X ↦ ux i (X + h), fun i j X ↦ uxx i j (X + h),
    isW21pSobolev_comp_add_right hQ h hW,
    (measurePreserving_add_right_restrict hQ h).quasiMeasurePreserving.ae heq⟩

/-- The preimage of a window under a time translation. -/
theorem preimage_add_time_prod (Ω : Set 𝔼) (s α β : ℝ) :
    (· + ((0 : 𝔼), s)) ⁻¹' (Ω ×ˢ Ioo (α + s) (β + s)) = Ω ×ˢ Ioo α β := by
  ext X
  simp only [mem_preimage, mem_prod, Prod.fst_add, Prod.snd_add, add_zero, mem_Ioo]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, by linarith, by linarith⟩

variable {Ω : Set (EuclideanSpace ℝ (Fin n))} {m : EuclideanSpace ℝ (Fin n) → ℝ} {d : Fin N → ℝ}
  {u₀ : Fin N → EuclideanSpace ℝ (Fin n) → ℝ} {u : Fin N → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}

/-- A species translated in time by `s ≥ 0` is continuous on `Ω̄ × [0, T]`. -/
theorem continuousOn_species_shift (hu : Dockery.Linf.IsStrongSolution Ω m d u₀ u) (j : Fin N)
    {s : ℝ} (hs : 0 ≤ s) (T : ℝ) :
    ContinuousOn (fun X : 𝔼 × ℝ ↦ u j (X.2 + s) X.1) (closure Ω ×ˢ Icc 0 T) :=
  (hu j).1.comp (by fun_prop : Continuous fun X : 𝔼 × ℝ ↦ (X.2 + s, X.1)).continuousOn
    fun (X : 𝔼 × ℝ) (hX : X ∈ closure Ω ×ˢ Icc 0 T) ↦
    show X.2 + s ∈ Ici 0 ∧ X.1 ∈ closure Ω from ⟨mem_Ici.2 (by linarith [hX.2.1]), hX.1⟩

/-- **Interior Harnack inequality for one species, uniform in time.** -/
theorem harnack_species (hn : 0 < n) (hΩ : IsSmoothConnectedDomain Ω)
    (hm_meas : AEStronglyMeasurable m (volume.restrict Ω)) {Km : ℝ}
    (hmK : ∀ᵐ x ∂(volume.restrict Ω), |m x| ≤ Km) (hd : ∀ i, 0 < d i)
    (hu : Dockery.Linf.IsStrongSolution Ω m d u₀ u) {M : ℝ}
    (hM : ∀ i, ∀ t, 0 ≤ t → ∀ x ∈ closure Ω, 0 ≤ u i t x ∧ u i t x ≤ M)
    {K : Set 𝔼} (hK : IsCompact K) (hKΩ : K ⊆ Ω) (i : Fin N) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 1 ≤ t → ∀ x ∈ K, ∀ y ∈ K, u i t x ≤ C * u i (t + 1) y := by
  have hΩb := hΩ.isSmoothBoundedDomain
  obtain ⟨-, -, ⟨q, hq, hwin⟩, -, -⟩ := hu i
  set Λ : ℝ := |d i| + |Km| + N * |M| with hΛ
  have hΛ0 : 0 ≤ Λ := by positivity
  have hdΛ : |d i| ≤ Λ := by
    have : (0 : ℝ) ≤ N * |M| := by positivity
    linarith [abs_nonneg Km]
  obtain ⟨C, hC0, hH⟩ := harnack_meas hn hΩb.isOpen hΩ.isConnected.isPreconnected K hK hKΩ 1
    one_pos 2 (d i) Λ (hd i)
  refine ⟨C, hC0, fun t ht x hx y hy ↦ ?_⟩
  have ht0 : 0 ≤ t - 1 := by linarith
  set c0 : 𝔼 × ℝ → ℝ := fun X ↦ truncate Km m X.1 - ∑ j, u j X.2 X.1 with hc0
  set c : 𝔼 × ℝ → ℝ := fun X ↦ c0 (X + ((0 : 𝔼), t - 1)) with hc
  set v : 𝔼 × ℝ → ℝ := fun X ↦ u i (X + ((0 : 𝔼), t - 1)).2 (X + ((0 : 𝔼), t - 1)).1 with hv
  have hcform : c = fun X ↦ truncate Km m X.1 - ∑ j, u j (X.2 + (t - 1)) X.1 := by
    funext X
    simp only [hc, hc0, Prod.fst_add, Prod.snd_add, add_zero]
  have hvform : v = fun X ↦ u i (X.2 + (t - 1)) X.1 := by
    funext X
    simp only [hv, Prod.fst_add, Prod.snd_add, add_zero]
  have hS : ∀ s, 0 ≤ s → ∀ z ∈ closure Ω, |∑ j, u j s z| ≤ N * |M| := by
    intro s hs z hz
    calc |∑ j, u j s z| ≤ ∑ j, |u j s z| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin N, |M| := Finset.sum_le_sum fun j _ ↦ by
          rw [abs_of_nonneg (hM j s hs z hz).1]
          exact (hM j s hs z hz).2.trans (le_abs_self M)
      _ = N * |M| := by simp
  have hell : ∀ X ∈ Ω ×ˢ Ioo (0 : ℝ) 2, ∀ ξ : 𝔼,
      d i * ‖ξ‖ ^ 2 ≤ ∑ k, ∑ l, (d i • (1 : Matrix (Fin n) (Fin n) ℝ)) k l * ξ k * ξ l :=
    fun _ _ ξ ↦ (smul_one_quadratic (d i) ξ).ge
  have hbd : ∀ X ∈ Ω ×ˢ Ioo (0 : ℝ) 2,
      (∀ k l, |(d i • (1 : Matrix (Fin n) (Fin n) ℝ)) k l| ≤ Λ) ∧ ‖(0 : 𝔼)‖ ≤ Λ ∧
        |c X| ≤ Λ := by
    intro X hX
    refine ⟨fun k l ↦ (abs_smul_one_apply_le _ k l).trans hdΛ,
      by rw [norm_zero]; exact hΛ0, ?_⟩
    rw [hcform]
    have h1 := hS (X.2 + (t - 1)) (by linarith [hX.2.1]) X.1 (subset_closure hX.1)
    have h2 := abs_truncate_le Km m X.1
    calc |truncate Km m X.1 - ∑ j, u j (X.2 + (t - 1)) X.1|
        ≤ |truncate Km m X.1| + |∑ j, u j (X.2 + (t - 1)) X.1| := abs_sub _ _
      _ ≤ Λ := by linarith [abs_nonneg (d i)]
  have hcm : AEStronglyMeasurable c (volume.restrict (Ω ×ˢ Ioo (0 : ℝ) 2)) := by
    rw [hcform]
    exact (aestronglyMeasurable_comp_fst (aestronglyMeasurable_truncate hm_meas) _).sub
      ((continuousOn_finsetSum _ fun j _ ↦ (continuousOn_species_shift hu j ht0 2).mono
        (prod_mono subset_closure Ioo_subset_Icc_self)).aestronglyMeasurable
        (hΩb.isOpen.measurableSet.prod measurableSet_Ioo))
  have hvc : ContinuousOn v (closure Ω ×ˢ Icc (0 : ℝ) 2) := by
    rw [hvform]
    exact continuousOn_species_shift hu i ht0 2
  have hwin' : ∀ τ T', 0 < τ → τ < T' → IsParabolicStrongSolution q (Ω ×ˢ Ioo τ T')
      (fun _ ↦ d i • (1 : Matrix (Fin n) (Fin n) ℝ)) (fun _ ↦ 0) c0 (fun _ ↦ 0)
      (fun X ↦ u i X.2 X.1) := fun τ T' hτ hτT ↦
    IsParabolicStrongSolution.congr_ae_c (hwin τ T' hτ hτT) <|
      (ae_restrict_prod_fst (hmK.mono fun x hx ↦ truncate_eq hx) _).mono fun X hX ↦ by
        simp only [hc0, hX]
  have hsol : ∀ Q' : Set (𝔼 × ℝ), IsOpen Q' → IsCompact (closure Q') →
      closure Q' ⊆ Ω ×ˢ Ioo 0 2 →
      IsParabolicStrongSolution ((n : ℝ) + 1) Q' (fun _ ↦ d i • (1 : Matrix (Fin n) (Fin n) ℝ))
        (fun _ ↦ 0) c (fun _ ↦ 0) v := by
    intro Q' _ hQc hQs
    obtain ⟨τ, T', hτ, hτT, hsub⟩ := exists_window hQc hQs
    have hw := IsParabolicStrongSolution.comp_add_right
      (hΩb.isOpen.measurableSet.prod measurableSet_Ioo) ((0 : 𝔼), t - 1)
      (hwin' (τ + (t - 1)) (T' + (t - 1)) (by linarith) (by linarith))
    rw [preimage_add_time_prod] at hw
    exact IsParabolicStrongSolution.restrict hsub
      ((measure_mono subset_closure).trans_lt hQc.measure_lt_top).ne (by linarith) hw
  have hpos : ∀ X ∈ Ω ×ˢ Ioc (0 : ℝ) 2, 0 ≤ v X := by
    intro X hX
    rw [hvform]
    exact (hM i _ (by linarith [hX.2.1]) X.1 (subset_closure hX.1)).1
  have key := hH (fun _ ↦ d i • (1 : Matrix (Fin n) (Fin n) ℝ)) (fun _ ↦ 0) c hell hbd
    (fun _ _ ↦ aestronglyMeasurable_const) (fun _ ↦ aestronglyMeasurable_const) hcm v hvc hsol
    hpos 1 2 le_rfl (by norm_num) le_rfl x hx y hy
  rw [hvform] at key
  have e1 : (1 : ℝ) + (t - 1) = t := by ring
  have e2 : (2 : ℝ) + (t - 1) = t + 1 := by ring
  simpa only [e1, e2] using key

/-- **`LinfHarnack`: interior Harnack inequality with a constant uniform in time.** -/
theorem harnack_linf : LinfHarnack := by
  intro n N hn Ω hΩ m hm_meas hm_bdd d hd u₀ hu₀c hu₀ u hu K hK hKΩ
  obtain ⟨M, hM⟩ := exists_bound_of_isStrongSolution hn hΩ hm_meas hm_bdd hd hu hu₀c hu₀
  obtain ⟨Km, hKm⟩ := hm_bdd
  choose C hC0 hC using fun i ↦ harnack_species hn hΩ hm_meas hKm hd hu hM hK hKΩ i
  refine ⟨∑ i, C i, fun i t ht x hx y hy ↦ ?_⟩
  have hy0 : 0 ≤ u i (t + 1) y := (hM i (t + 1) (by linarith) y (subset_closure (hKΩ hy))).1
  calc u i t x ≤ C i * u i (t + 1) y := hC i t ht x hx y hy
    _ ≤ (∑ j, C j) * u i (t + 1) y := mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (fun j _ ↦ (hC0 j).le) (Finset.mem_univ i)) hy0

end Dockery.Internal.Linf
