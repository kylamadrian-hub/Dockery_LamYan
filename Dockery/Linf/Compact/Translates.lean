/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.Linf.ThmC.Steps
public import ReactionDiffusionLib.ParabolicEmbedding.Defs.ParabolicDist
import Dockery.Linf.Compact.Holder
import Dockery.Linf.Facts.Bound
import Dockery.WellPosedness.Compactness.ArzelaAscoli

/-!
# Compactness of time translates for strong solutions (fact 3)

For a strong solution of (1.1) with bounded measurable `m` on a smooth bounded connected domain
and times `t_k → ∞`, a subsequence of `uᵢ(t_k + ·)` converges uniformly on every `[a, b] × Ω̄`
to a function continuous and nonnegative on `ℝ × Ω̄` (`LinfCompactness`).

Proof: the uniform Hölder modulus on unit windows (`exists_holder_window_linf`) and the bound
`0 ≤ uᵢ ≤ M` (fact 1) give, on `[-j, j] × Ω̄` and for `t_k ≥ j + 1`, the modulus
`b(r) = (C + 2M) r^{1/3}` (points at distance `r ≤ 1` lie in a common window
`Ω̄ × [s, s + 1]`, and `δ(X, Y)^{2/3} ≤ r^{1/3}` there); the diagonal Arzelà–Ascoli lemma
`Dockery.Internal.A3.exists_subseq_tendstoUniformlyOn_of_modulus` gives the subsequence.

## Main statements

* `Dockery.Internal.Linf.linfCompactness_holds`

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, revision of 29 December 2026 (bounded measurable `m`), §4.5, proof of Theorem C.
-/

public section

namespace Dockery.Internal.Linf

open Set Filter Topology MeasureTheory TauCeti.PDE ReactionDiffusionLib.LamLou
open ReactionDiffusionLib.ParabolicEmbedding

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)

local notation "pdist" => ReactionDiffusionLib.ParabolicEmbedding.parabolicDist

/-- The parabolic distance to the power `2/3` is at most `r^{1/3}` for points at distance
`r ≤ 1` in the product metric. -/
theorem parabolicDist_rpow_le {X Y : 𝔼 × ℝ} (h : dist (X.2, X.1) (Y.2, Y.1) ≤ 1) :
    pdist X Y ^ (2 / 3 : ℝ) ≤ dist (X.2, X.1) (Y.2, Y.1) ^ (1 / 3 : ℝ) := by
  set r := dist (X.2, X.1) (Y.2, Y.1) with hr
  have hr0 : 0 ≤ r := dist_nonneg
  have hx : ‖X.1 - Y.1‖ ≤ r := by
    rw [← dist_eq_norm, hr, Prod.dist_eq]
    exact le_max_right _ _
  have ht : |X.2 - Y.2| ≤ r := by
    rw [← Real.dist_eq, hr, Prod.dist_eq]
    exact le_max_left _ _
  have hsq : r ≤ Real.sqrt r := by
    rw [Real.le_sqrt hr0 hr0]
    nlinarith
  have hpd : pdist X Y ≤ Real.sqrt r :=
    max_le (hx.trans hsq) (Real.sqrt_le_sqrt ht)
  have hpd0 : 0 ≤ pdist X Y := le_max_of_le_left (norm_nonneg _)
  calc pdist X Y ^ (2 / 3 : ℝ) ≤ Real.sqrt r ^ (2 / 3 : ℝ) :=
        Real.rpow_le_rpow hpd0 hpd (by norm_num)
    _ = r ^ (1 / 3 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hr0]
        norm_num

variable {N : ℕ}

/-- **`LinfCompactness` (fact 3): precompactness of time translates.** -/
theorem linfCompactness_holds : LinfCompactness := by
  intro n N hn Ω hΩ m hm_meas hm_bdd d hd u₀ hu₀c hu₀ u hu tk htk
  have hcl : IsCompact (closure Ω) := hΩ.isSmoothBoundedDomain.isCompact_closure
  obtain ⟨M, hM⟩ := exists_bound_of_isStrongSolution hn hΩ hm_meas hm_bdd hd hu hu₀c hu₀
  obtain ⟨C, hC0, hC⟩ := exists_holder_window_linf hn hΩ hm_meas hm_bdd hd hu₀c hu₀ hu
  set K : ℕ → Set (ℝ × EuclideanSpace ℝ (Fin n)) := fun j ↦ Icc (-(j : ℝ)) j ×ˢ closure Ω
    with hK
  set g : ℕ → ℝ × EuclideanSpace ℝ (Fin n) → (Fin N → ℝ) :=
    fun k p i ↦ u i (tk k + p.1) p.2 with hg
  have hKc : ∀ j, IsCompact (K j) := fun j ↦ isCompact_Icc.prod hcl
  set C1 : ℝ := C + 2 * |M| with hC1
  have hC10 : 0 ≤ C1 := by positivity
  have hb : Tendsto (fun r : ℝ ↦ C1 * |r| ^ (1 / 3 : ℝ)) (𝓝 0) (𝓝 0) := by
    have hc : Continuous fun r : ℝ ↦ C1 * |r| ^ (1 / 3 : ℝ) :=
      continuous_const.mul (continuous_abs.rpow_const fun _ ↦ Or.inr (by norm_num))
    simpa using hc.tendsto 0
  -- the estimate on `K j` for `t_k ≥ j + 1`
  have hest : ∀ j : ℕ, ∀ k, (j : ℝ) + 1 ≤ tk k → ∀ p ∈ K j, ∀ q ∈ K j,
      ‖g k p‖ ≤ |M| ∧ ‖g k p - g k q‖ ≤ C1 * |dist p q| ^ (1 / 3 : ℝ) := by
    intro j k hk p hp q hq
    have hpt : 1 ≤ tk k + p.1 := by linarith [hp.1.1]
    have hqt : 1 ≤ tk k + q.1 := by linarith [hq.1.1]
    have hu1 : ∀ i, ∀ t, 1 ≤ t → ∀ x ∈ closure Ω, |u i t x| ≤ |M| := fun i t ht x hx ↦ by
      have h := hM i t (by linarith) x hx
      rw [abs_of_nonneg h.1]
      exact h.2.trans (le_abs_self M)
    refine ⟨(pi_norm_le_iff_of_nonneg (abs_nonneg M)).2 fun i ↦ ?_,
      (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_⟩
    · rw [Real.norm_eq_abs]
      exact hu1 i _ hpt p.2 hp.2
    · rw [Real.norm_eq_abs, abs_of_nonneg (dist_nonneg : 0 ≤ dist p q)]
      simp only [hg, Pi.sub_apply]
      set r := dist p q with hr
      by_cases hr1 : r ≤ 1
      · -- a common window `[s, s + 1]`
        set s := min (tk k + p.1) (tk k + q.1) with hs
        have hs1 : 1 ≤ s := le_min hpt hqt
        have hdt : |p.1 - q.1| ≤ r := by
          rw [← Real.dist_eq, hr, Prod.dist_eq]
          exact le_max_left _ _
        have hab := abs_le.1 hdt
        have hP : (p.2, tk k + p.1) ∈ closure Ω ×ˢ Icc s (s + 1) :=
          ⟨hp.2, min_le_left _ _, by
            rcases min_choice (tk k + p.1) (tk k + q.1) with h | h <;> rw [hs, h] <;>
              linarith⟩
        have hQ : (q.2, tk k + q.1) ∈ closure Ω ×ˢ Icc s (s + 1) :=
          ⟨hq.2, min_le_right _ _, by
            rcases min_choice (tk k + p.1) (tk k + q.1) with h | h <;> rw [hs, h] <;>
              linarith⟩
        have h1 := hC i s hs1 _ hP _ hQ
        have hd : dist ((p.2, tk k + p.1).2, (p.2, tk k + p.1).1)
            ((q.2, tk k + q.1).2, (q.2, tk k + q.1).1) = r := by
          simp only [hr, Prod.dist_eq, Real.dist_eq]
          congr 1
          congr 1
          ring
        have h2 := parabolicDist_rpow_le (X := (p.2, tk k + p.1)) (Y := (q.2, tk k + q.1))
          (by rw [hd]; exact hr1)
        rw [hd] at h2
        have hr3 : 0 ≤ r ^ (1 / 3 : ℝ) := Real.rpow_nonneg dist_nonneg _
        calc |u i (tk k + p.1) p.2 - u i (tk k + q.1) q.2|
            ≤ C * pdist (p.2, tk k + p.1) (q.2, tk k + q.1) ^ (2 / 3 : ℝ) := h1
          _ ≤ C * r ^ (1 / 3 : ℝ) := by gcongr
          _ ≤ C1 * r ^ (1 / 3 : ℝ) := by gcongr; linarith [abs_nonneg M]
      · -- far apart: the sup bound
        have h1 : 1 ≤ r ^ (1 / 3 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
        calc |u i (tk k + p.1) p.2 - u i (tk k + q.1) q.2|
            ≤ |u i (tk k + p.1) p.2| + |u i (tk k + q.1) q.2| := abs_sub _ _
          _ ≤ 2 * |M| := by linarith [hu1 i _ hpt p.2 hp.2, hu1 i _ hqt q.2 hq.2]
          _ ≤ 2 * |M| * r ^ (1 / 3 : ℝ) := le_mul_of_one_le_right (by positivity) h1
          _ ≤ C1 * r ^ (1 / 3 : ℝ) := by gcongr; linarith
  have hev : ∀ j : ℕ, ∀ᶠ k in atTop, (j : ℝ) + 1 ≤ tk k := fun j ↦
    htk.eventually (eventually_ge_atTop _)
  obtain ⟨φ, hφ, Gl, hGl⟩ := Dockery.Internal.A3.exists_subseq_tendstoUniformlyOn_of_modulus hKc g
    fun j ↦ ⟨|M|, fun r ↦ C1 * |r| ^ (1 / 3 : ℝ), hb, (hev j).mono fun k hk ↦ hest j k hk⟩
  have hφt : Tendsto (fun k ↦ tk (φ k)) atTop atTop := htk.comp hφ.tendsto_atTop
  have hmemK : ∀ s : ℝ, ∀ x ∈ closure Ω, ∃ j : ℕ, (s, x) ∈ K j ∧ |s| + 1 ≤ j := by
    intro s x hx
    obtain ⟨j, hj⟩ := exists_nat_ge (|s| + 1)
    refine ⟨j, ⟨⟨?_, ?_⟩, hx⟩, hj⟩ <;> linarith [neg_abs_le s, le_abs_self s]
  -- continuity of the limit
  have hcont : ContinuousOn Gl (univ ×ˢ closure Ω) := by
    rintro ⟨s, x⟩ ⟨-, hx⟩
    obtain ⟨j, -, hj⟩ := hmemK s x hx
    have hKj : ContinuousOn Gl (K j) := by
      refine (hGl j).continuousOn (Eventually.frequently ?_)
      filter_upwards [hφt.eventually (eventually_ge_atTop ((j : ℝ) + 1))] with k hk
      refine continuousOn_pi.2 fun i ↦ ?_
      change ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ u i (tk (φ k) + p.1) p.2) (K j)
      refine (hu i).1.comp (f := fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ (tk (φ k) + p.1, p.2))
        (by fun_prop) fun p hp ↦ ⟨?_, hp.2⟩
      exact mem_Ici.2 (by linarith [hp.1.1])
    have hin : (s, x) ∈ K j := ⟨⟨by linarith [neg_abs_le s], by linarith [le_abs_self s]⟩, hx⟩
    refine (hKj _ hin).mono_of_mem_nhdsWithin ?_
    refine mem_nhdsWithin.2 ⟨Ioo (-(j : ℝ)) j ×ˢ univ, isOpen_Ioo.prod isOpen_univ,
      ⟨⟨by linarith [neg_abs_le s], by linarith [le_abs_self s]⟩, mem_univ _⟩,
      fun p hp ↦ ⟨Ioo_subset_Icc_self hp.1.1, hp.2.2⟩⟩
  refine ⟨φ, hφ, fun i s x ↦ Gl (s, x) i, fun i ↦ ?_, fun i s x hx ↦ ?_, fun a b ε hε ↦ ?_⟩
  · exact (continuous_apply i).comp_continuousOn hcont
  · obtain ⟨j, hj, -⟩ := hmemK s x hx
    have ht := ((continuous_apply i).tendsto _).comp ((hGl j).tendsto_at hj)
    refine ge_of_tendsto ht ?_
    filter_upwards [hφt.eventually (eventually_ge_atTop (-s))] with k hk
    exact (hM i _ (by linarith) x hx).1
  · obtain ⟨j, hj⟩ := exists_nat_ge (max |a| |b|)
    have hU := Metric.tendstoUniformlyOn_iff.1 (hGl j) ε hε
    filter_upwards [hU] with k hk i s hs x hx
    have hsK : (s, x) ∈ K j := ⟨⟨by linarith [neg_abs_le a, le_max_left |a| |b|, hs.1],
      by linarith [le_abs_self b, le_max_right |a| |b|, hs.2]⟩, hx⟩
    have h := hk _ hsK
    rw [dist_comm] at h
    calc |u i (tk (φ k) + s) x - Gl (s, x) i| = dist (g (φ k) (s, x) i) (Gl (s, x) i) :=
          (Real.dist_eq _ _).symm
      _ ≤ dist (g (φ k) (s, x)) (Gl (s, x)) := dist_le_pi_dist _ _ i
      _ < ε := h

end Dockery.Internal.Linf
