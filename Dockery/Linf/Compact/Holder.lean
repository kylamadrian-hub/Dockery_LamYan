/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.Linf.Facts.Basic
public import ReactionDiffusionLib.ParabolicEmbedding.Defs.ParabolicDist
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicObliqueSetting
public import ReactionDiffusionLib.LamLou.Internal.Ch02Eig.Coeff
import Dockery.Linf.Facts.Bound
import Dockery.Linf.Harnack.Interior
import ReactionDiffusionLib.LamLou.Internal.Ch03Per.HolderSrcMeas
import ReactionDiffusionLib.LamLou.Internal.Ch03Per2.SrcTimeMul
import ReactionDiffusionLib.LamLou.Internal.Ch02Eig.Translate
import ReactionDiffusionLib.LamLou.Internal.DiffusionDependence.BoundaryLipschitz
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# A uniform Hölder modulus for strong solutions (fact 3, first half)

For a strong solution of (1.1) with bounded measurable `m` (`Dockery.Linf.IsStrongSolution`) on a
smooth bounded connected domain, each `uᵢ` is `2/3`-Hölder in the parabolic distance on
`Ω̄ × [s, s + 1]`, with a constant independent of `s ≥ 1`.

## Route

Fix the constant-coefficient Neumann operator `∂ₜ − dᵢ Δ` and one `EvolSetting` for it on
`(0, 2)` (`Ch02Eig.exists_evolSetting` of ReactionDiffusionLib); its constants do not depend on
the solution. For `s ≥ 1` and `σ = s − 1`, the window `v(x, t) = uᵢ(x, σ + t)` is a source
solution of this operator with source `(m − S) v` (`IsSrcSol`), and `w = ζ(t) v`
(`ζ = Real.smoothTransition`) is one with source `F = ζ (m − S) v + ζ' v`, `|F| ≤ G` a.e. with
`G` independent of `s` (fact 1), and `w(·, 0) = 0`. The zero-initial source solution `z` of the
same source satisfies a space-time Hölder bound with a constant chosen before the source
(`Ch03Per.exists_isSrcSol_zero_holder_spacetime_meas`), and `z = w` by uniqueness
(`Ch03Per.IsSrcSol.eqOn`). On `[1, 2]`, `w = v`.

## Main statements

* `Dockery.Internal.Linf.exists_holder_window_linf`

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, revision of 29 December 2026 (bounded measurable `m`), §4.5, proof of Theorem C.
-/

public section

namespace Dockery.Internal.Linf

open Set Filter Topology MeasureTheory TauCeti.PDE ReactionDiffusionLib.LamLou
open ReactionDiffusionLib.ParabolicEmbedding
open ReactionDiffusionLib.LamLou.Internal.Ch02Eig ReactionDiffusionLib.LamLou.Internal.Ch03Per
open ReactionDiffusionLib.LamLou.Internal
open scoped ContDiff

variable {n N : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)

local notation "pdist" => ReactionDiffusionLib.ParabolicEmbedding.parabolicDist

/-- A zero-order term moves into the source. -/
theorem IsParabolicStrongSolution.c_to_src {q : ℝ} {Q : Set (𝔼 × ℝ)}
    {a : 𝔼 × ℝ → Matrix (Fin n) (Fin n) ℝ} {b : 𝔼 × ℝ → 𝔼} {c u : 𝔼 × ℝ → ℝ}
    (h : IsParabolicStrongSolution q Q a b c (fun _ ↦ 0) u) :
    IsParabolicStrongSolution q Q a b (fun _ ↦ 0) (fun X ↦ c X * u X) u := by
  obtain ⟨ut, ux, uxx, hW, heq⟩ := h
  refine ⟨ut, ux, uxx, hW, heq.mono fun X hX ↦ ?_⟩
  simp only [zero_mul, sub_zero] at hX ⊢
  linarith

/-- The symmetric part of `d I` is `d I`. -/
theorem symmT_smul_one (d : ℝ) :
    symmT (fun _ : 𝔼 × ℝ ↦ d • (1 : Matrix (Fin n) (Fin n) ℝ)) =
      fun _ ↦ d • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  funext X
  ext k l
  rw [symmT_apply]
  by_cases h : k = l
  · subst h
    ring
  · have h' : l ≠ k := fun e ↦ h e.symm
    simp [h, h']

/-- The two spatial gradients of the classical boundary sub- and supersolution clauses agree on
`Ω̄ × (0, ∞)`. -/
theorem eqOn_grad_of_hasFDerivAt {Ω : Set 𝔼} {u : 𝔼 × ℝ → ℝ}
    {D₁ D₂ : 𝔼 × ℝ → 𝔼 →L[ℝ] ℝ} (h₁ : ContinuousOn D₁ (closure Ω ×ˢ Ioi 0))
    (h₂ : ContinuousOn D₂ (closure Ω ×ˢ Ioi 0))
    (hd₁ : ∀ X ∈ Ω ×ˢ Ioi (0 : ℝ), HasFDerivAt (fun y ↦ u (y, X.2)) (D₁ X) X.1)
    (hd₂ : ∀ X ∈ Ω ×ˢ Ioi (0 : ℝ), HasFDerivAt (fun y ↦ u (y, X.2)) (D₂ X) X.1) :
    EqOn D₁ D₂ (closure Ω ×ˢ Ioi 0) := by
  refine Set.EqOn.of_subset_closure (s := Ω ×ˢ Ioi (0 : ℝ)) (fun X hX ↦ ?_) h₁ h₂
    (prod_mono subset_closure subset_rfl) ?_
  · exact (hd₁ X hX).unique (hd₂ X hX)
  · rw [closure_prod_eq]
    exact prod_mono subset_rfl subset_closure

/-- The Neumann setting `∂ₜ − d Δ`, `∂_ν = 0`, satisfies the hypotheses of Lam–Lou,
Theorem 2.1.1, on `(0, 2)`. -/
theorem isParabolicObliqueSetting_neumann {Ω : Set 𝔼} (hΩ : IsSmoothConnectedDomain Ω) {d : ℝ}
    (hd : 0 < d) :
    IsParabolicObliqueSetting Ω 2 (fun _ ↦ d • (1 : Matrix (Fin n) (Fin n) ℝ)) (fun _ ↦ 0)
      (fun _ ↦ 0) (fun X ↦ -inwardUnitNormal Ω X.1) (fun _ ↦ 0) := by
  refine ⟨⟨hΩ, two_pos, continuousOn_const, continuousOn_const, continuousOn_const, d, hd,
    fun _ _ ξ ↦ (smul_one_quadratic d ξ).ge⟩, fun X hX ↦ ?_, fun _ _ ↦ le_rfl⟩
  rw [real_inner_self_eq_norm_sq, norm_neg,
    norm_inwardUnitNormal_of_isSmoothBoundedDomain hΩ.isSmoothBoundedDomain hX.1]
  norm_num

/-- The Neumann boundary coefficients are Lipschitz on `∂Ω`, in the form of
`Ch02Eig.exists_evolSetting`. -/
theorem neumann_boundary_lipschitz {Ω : Set 𝔼} (hΩ : IsSmoothConnectedDomain Ω) :
    ∃ θ L : ℝ, 1 / 2 < θ ∧ θ ≤ 1 ∧ ∀ x ∈ frontier Ω, ∀ y ∈ frontier Ω, ∀ t s : ℝ,
      ‖(fun X : 𝔼 × ℝ ↦ -inwardUnitNormal Ω X.1) (x, t) -
          (fun X : 𝔼 × ℝ ↦ -inwardUnitNormal Ω X.1) (y, s)‖ ≤ L * (dist x y + |t - s| ^ θ) ∧
        |(fun _ : 𝔼 × ℝ ↦ (0 : ℝ)) (x, t) - (fun _ : 𝔼 × ℝ ↦ (0 : ℝ)) (y, s)| ≤
          L * (dist x y + |t - s| ^ θ) := by
  obtain ⟨L, hL⟩ := DiffusionDependence.exists_lipschitzOnWith_neg_inwardUnitNormal hΩ
  refine ⟨1, L, by norm_num, le_rfl, fun x hx y hy t s ↦ ?_⟩
  have h0 : (0 : ℝ) ≤ |t - s| ^ (1 : ℝ) := Real.rpow_nonneg (abs_nonneg _) _
  have hd := hL.dist_le_mul x hx y hy
  rw [dist_eq_norm] at hd
  have hL0 : (0 : ℝ) ≤ L := L.2
  refine ⟨?_, ?_⟩
  · calc _ ≤ L * dist x y := hd
      _ ≤ L * (dist x y + |t - s| ^ (1 : ℝ)) := by gcongr; linarith
  · simp only [sub_self, abs_zero]
    exact mul_nonneg hL0 (add_nonneg dist_nonneg h0)

variable {Ω : Set (EuclideanSpace ℝ (Fin n))} {m : EuclideanSpace ℝ (Fin n) → ℝ} {d : Fin N → ℝ}
  {u₀ : Fin N → EuclideanSpace ℝ (Fin n) → ℝ} {u : Fin N → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}

/-- **Uniform Hölder modulus on unit windows, one species.** -/
theorem exists_holder_window_species (hn : 0 < n) (hΩ : IsSmoothConnectedDomain Ω)
    (hm_meas : AEStronglyMeasurable m (volume.restrict Ω)) {Km : ℝ}
    (hmK : ∀ᵐ x ∂(volume.restrict Ω), |m x| ≤ Km) (hd : ∀ i, 0 < d i)
    (hu : Dockery.Linf.IsStrongSolution Ω m d u₀ u) {M : ℝ}
    (hM : ∀ i, ∀ t, 0 ≤ t → ∀ x ∈ closure Ω, 0 ≤ u i t x ∧ u i t x ≤ M) (i : Fin N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 1 ≤ s → ∀ X ∈ closure Ω ×ˢ Icc s (s + 1),
      ∀ Y ∈ closure Ω ×ˢ Icc s (s + 1),
        |u i X.2 X.1 - u i Y.2 Y.1| ≤ C * pdist X Y ^ (2 / 3 : ℝ) := by
  have hΩb := hΩ.isSmoothBoundedDomain
  have hmeasQ : MeasurableSet (Ω ×ˢ Ioo (0 : ℝ) 2) :=
    hΩb.isOpen.measurableSet.prod measurableSet_Ioo
  -- the fixed setting and the Hölder constant
  obtain ⟨κ, K, δ, θ, lam, Λ, k, β, γ, -, -, hβγ, hS⟩ := exists_evolSetting hn
    (isParabolicObliqueSetting_neumann hΩ (hd i)) (fun _ _ _ ↦ ⟨rfl, rfl, rfl⟩)
    (fun _ _ _ ↦ ⟨rfl, rfl⟩) (neumann_boundary_lipschitz hΩ)
  have S := hS ((n : ℝ) + 3) 2 (by linarith) two_pos
  obtain ⟨Kc, hKc⟩ := exists_isSrcSol_zero_holder_spacetime_meas S
  have hH := S.evol
  rw [symmT_smul_one] at hH hKc
  -- the cut-off
  set ζ : ℝ → ℝ := Real.smoothTransition with hζdef
  have hζ : ContDiff ℝ ∞ ζ := Real.smoothTransition.contDiff (n := ⊤)
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hζ.continuous_deriv (by simp)).continuousOn (s := Icc (0 : ℝ) 2))
  -- the bound of the source
  set A : ℝ := |Km| + N * |M| with hA
  set G : ℝ := A * |M| + |B| * |M| with hG
  have hG0 : 0 ≤ G := by positivity
  refine ⟨|Kc| * G, by positivity, fun s hs X hX Y hY ↦ ?_⟩
  set σ : ℝ := s - 1 with hσ
  have hσ0 : 0 ≤ σ := by linarith
  set v : 𝔼 × ℝ → ℝ := fun X ↦ u i (X.2 + σ) X.1 with hv
  set cm : 𝔼 × ℝ → ℝ := fun X ↦ m X.1 - ∑ j, u j (X.2 + σ) X.1 with hcm
  have hvM : ∀ X ∈ closure Ω ×ˢ Icc (0 : ℝ) 2, |v X| ≤ |M| := fun X hX ↦ by
    have h := hM i (X.2 + σ) (by linarith [hX.2.1]) X.1 hX.1
    rw [abs_of_nonneg h.1]
    exact h.2.trans (le_abs_self M)
  have hS0 : ∀ X ∈ closure Ω ×ˢ Icc (0 : ℝ) 2, |∑ j, u j (X.2 + σ) X.1| ≤ N * |M| := by
    intro X hX
    calc |∑ j, u j (X.2 + σ) X.1| ≤ ∑ j, |u j (X.2 + σ) X.1| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin N, |M| := Finset.sum_le_sum fun j _ ↦ by
          have h := hM j (X.2 + σ) (by linarith [hX.2.1]) X.1 hX.1
          rw [abs_of_nonneg h.1]
          exact h.2.trans (le_abs_self M)
      _ = N * |M| := by simp
  -- the window is a source solution
  obtain ⟨-, -, ⟨q, hq, hwin⟩, hsub, hsup⟩ := hu i
  obtain ⟨-, D₁, hD₁c, hD₁d, hB₁⟩ := hsub
  obtain ⟨-, D₂, hD₂c, hD₂d, hB₂⟩ := hsup
  have hD := eqOn_grad_of_hasFDerivAt (u := fun X ↦ u i X.2 X.1) hD₁c hD₂c hD₁d hD₂d
  have hvc : ContinuousOn v (closure Ω ×ˢ Icc (0 : ℝ) 2) := continuousOn_species_shift hu i hσ0 2
  have hv_src : IsSrcSol Ω (fun _ ↦ d i • (1 : Matrix (Fin n) (Fin n) ℝ)) (fun _ ↦ 0)
      (ptOf β) (fun _ ↦ 0) (p0Of γ) 0 2 (fun X ↦ cm X * v X) v := by
    refine ⟨hvc, fun Q' _ hQc hQs ↦ ?_, ⟨fun X ↦ D₁ (X.1, X.2 + σ), ?_, fun X hX ↦ ?_,
      fun X hX ↦ ?_⟩⟩
    · obtain ⟨τ, T', hτ, hτT, hsubQ⟩ := exists_window hQc hQs
      have hw := IsParabolicStrongSolution.comp_add_right
        (hΩb.isOpen.measurableSet.prod measurableSet_Ioo) ((0 : 𝔼), σ)
        (hwin (τ + σ) (T' + σ) (by linarith) (by linarith))
      rw [preimage_add_time_prod] at hw
      have hw' := IsParabolicStrongSolution.restrict (p := (n : ℝ) + 1) hsubQ
        ((measure_mono subset_closure).trans_lt hQc.measure_lt_top).ne (by linarith) hw
      simp only [Prod.fst_add, Prod.snd_add, add_zero] at hw'
      exact IsParabolicStrongSolution.c_to_src hw'
    · refine hD₁c.comp (by fun_prop) fun X hX ↦ ⟨hX.1, ?_⟩
      exact mem_Ioi.2 (by linarith [hX.2.1])
    · exact hD₁d (X.1, X.2 + σ) ⟨hX.1, mem_Ioi.2 (by linarith [hX.2.1])⟩
    · have hX' : (X.1, X.2 + σ) ∈ frontier Ω ×ˢ Ioi (0 : ℝ) :=
        ⟨hX.1, mem_Ioi.2 (by linarith [hX.2.1])⟩
      have h1 := hB₁ _ hX'
      have h2 := hB₂ _ hX'
      rw [← @hD (X.1, X.2 + σ) ⟨frontier_subset_closure hX.1, hX'.2⟩] at h2
      obtain ⟨hp, hp0⟩ := hβγ X ⟨hX.1, mem_univ _⟩
      simp only [zero_mul, add_zero] at h1 h2 ⊢
      rw [hp, hp0, zero_mul, add_zero]
      exact le_antisymm h1 h2
  -- the cut-off window
  have hw_src := Ch03Per2.src_timeMul hv_src hζ
  set F : 𝔼 × ℝ → ℝ := fun X ↦ ζ X.2 * (cm X * v X) + deriv ζ X.2 * v X with hF
  have hFm : AEStronglyMeasurable F (volume.restrict (Ω ×ˢ Ioo (0 : ℝ) 2)) := by
    have hζc : Continuous fun X : 𝔼 × ℝ ↦ ζ X.2 := hζ.continuous.comp continuous_snd
    have hζ'c : Continuous fun X : 𝔼 × ℝ ↦ deriv ζ X.2 :=
      (hζ.continuous_deriv (by simp)).comp continuous_snd
    have hvm : AEStronglyMeasurable v (volume.restrict (Ω ×ˢ Ioo (0 : ℝ) 2)) :=
      (hvc.mono (prod_mono subset_closure Ioo_subset_Icc_self)).aestronglyMeasurable hmeasQ
    have hSm : AEStronglyMeasurable (fun X : 𝔼 × ℝ ↦ ∑ j, u j (X.2 + σ) X.1)
        (volume.restrict (Ω ×ˢ Ioo (0 : ℝ) 2)) :=
      (continuousOn_finsetSum _ fun j _ ↦ (continuousOn_species_shift hu j hσ0 2).mono
        (prod_mono subset_closure Ioo_subset_Icc_self)).aestronglyMeasurable hmeasQ
    have hcmm : AEStronglyMeasurable cm (volume.restrict (Ω ×ˢ Ioo (0 : ℝ) 2)) :=
      (aestronglyMeasurable_comp_fst hm_meas _).sub hSm
    exact (hζc.aestronglyMeasurable.mul (hcmm.mul hvm)).add (hζ'c.aestronglyMeasurable.mul hvm)
  have hFG : ∀ᵐ X ∂(volume.restrict (Ω ×ˢ Ioo (0 : ℝ) 2)), |F X| ≤ G := by
    filter_upwards [ae_restrict_prod_fst hmK (Ioo (0 : ℝ) 2), ae_restrict_mem hmeasQ]
      with X hmX hX
    have hXc : X ∈ closure Ω ×ˢ Icc (0 : ℝ) 2 := ⟨subset_closure hX.1, Ioo_subset_Icc_self hX.2⟩
    have hζ1 : |ζ X.2| ≤ 1 := by
      rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
      exact Real.smoothTransition.le_one _
    have hζ' : |deriv ζ X.2| ≤ |B| := by
      have := hB X.2 (Ioo_subset_Icc_self hX.2)
      rw [Real.norm_eq_abs] at this
      exact this.trans (le_abs_self B)
    have hc : |cm X| ≤ A := by
      calc |cm X| ≤ |m X.1| + |∑ j, u j (X.2 + σ) X.1| := abs_sub _ _
        _ ≤ A := by linarith [hS0 X hXc, le_abs_self Km]
    have hvX := hvM X hXc
    have hA0 : 0 ≤ A := by positivity
    calc |F X| ≤ |ζ X.2| * (|cm X| * |v X|) + |deriv ζ X.2| * |v X| := by
          simp only [hF]
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul, abs_mul]
      _ ≤ 1 * (A * |M|) + |B| * |M| := by gcongr
      _ = G := by ring
  obtain ⟨z, hz, hz0, hzH⟩ := hKc F G hFm hG0 hFG
  have hzw := hz.eqOn hH hw_src fun x hx ↦ by
    rw [hz0 x hx, show ((x, (0 : ℝ)) : 𝔼 × ℝ).2 = 0 from rfl, hζdef, Real.smoothTransition.zero,
      zero_mul]
  -- back to the window `[s, s + 1]`
  have key : ∀ Z ∈ closure Ω ×ˢ Icc s (s + 1), (Z.1, Z.2 - σ) ∈ closure Ω ×ˢ Icc (0 : ℝ) 2 ∧
      z (Z.1, Z.2 - σ) = u i Z.2 Z.1 := by
    intro Z hZ
    have h1 : Z.2 - σ ∈ Icc (0 : ℝ) 2 := ⟨by linarith [hZ.2.1], by linarith [hZ.2.2]⟩
    refine ⟨⟨hZ.1, h1⟩, ?_⟩
    rw [hzw Z.1 hZ.1 _ h1]
    simp only [hv, hζdef]
    rw [Real.smoothTransition.one_of_one_le (by linarith [hZ.2.1]), one_mul, sub_add_cancel]
  obtain ⟨hX1, hX2⟩ := key X hX
  obtain ⟨hY1, hY2⟩ := key Y hY
  have hpd : pdist (X.1, X.2 - σ) (Y.1, Y.2 - σ) = pdist X Y := by
    simp only [ReactionDiffusionLib.ParabolicEmbedding.parabolicDist]
    congr 3
    ring
  have h := hzH _ hX1 _ hY1
  rw [hX2, hY2, hpd] at h
  refine h.trans ?_
  have hp : 0 ≤ pdist X Y ^ (2 / 3 : ℝ) :=
    Real.rpow_nonneg (le_max_of_le_left (norm_nonneg _)) _
  gcongr
  exact le_abs_self Kc

/-- **Uniform Hölder modulus on unit windows.** For a strong solution of (1.1) with bounded
measurable `m` and nonnegative continuous initial data on a smooth bounded connected domain,
there is `C` with `|uᵢ(X) − uᵢ(Y)| ≤ C δ(X, Y)^{2/3}` for `X, Y ∈ Ω̄ × [s, s + 1]`, `s ≥ 1`,
`δ` the parabolic distance. -/
theorem exists_holder_window_linf (hn : 0 < n) (hΩ : IsSmoothConnectedDomain Ω)
    (hm_meas : AEStronglyMeasurable m (volume.restrict Ω))
    (hm_bdd : ∃ K : ℝ, ∀ᵐ x ∂(volume.restrict Ω), |m x| ≤ K) (hd_pos : ∀ i, 0 < d i)
    (hu₀_cont : ∀ i, ContinuousOn (u₀ i) (closure Ω))
    (hu₀_nonneg : ∀ i, ∀ x ∈ closure Ω, 0 ≤ u₀ i x)
    (hu : Dockery.Linf.IsStrongSolution Ω m d u₀ u) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ∀ s : ℝ, 1 ≤ s → ∀ X ∈ closure Ω ×ˢ Icc s (s + 1),
      ∀ Y ∈ closure Ω ×ˢ Icc s (s + 1),
        |u i X.2 X.1 - u i Y.2 Y.1| ≤ C * pdist X Y ^ (2 / 3 : ℝ) := by
  obtain ⟨M, hM⟩ :=
    exists_bound_of_isStrongSolution hn hΩ hm_meas hm_bdd hd_pos hu hu₀_cont hu₀_nonneg
  obtain ⟨Km, hKm⟩ := hm_bdd
  choose C hC0 hC using fun i ↦ exists_holder_window_species hn hΩ hm_meas hKm hd_pos hu hM i
  refine ⟨∑ i, C i, Finset.sum_nonneg fun i _ ↦ hC0 i, fun i s hs X hX Y hY ↦ ?_⟩
  have hp : 0 ≤ pdist X Y ^ (2 / 3 : ℝ) :=
    Real.rpow_nonneg (le_max_of_le_left (norm_nonneg _)) _
  refine (hC i s hs X hX Y hY).trans ?_
  gcongr
  exact Finset.single_le_sum (fun j _ ↦ hC0 j) (Finset.mem_univ i)

end Dockery.Internal.Linf
