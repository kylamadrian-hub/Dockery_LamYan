/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.Linf.ThmAii.ExpSum
public import Dockery.Mixture.Dissipation.LowerBound
public import Dockery.Mixture.RateQ
public import Dockery.Mixture.VarianceCorrection.Lemma451Integrated

/-!
# A gradient-free consequence of the pointwise dissipation of the mixture functional

The convergence argument for strong solutions needs a dissipated quantity without derivatives of
the densities, since the limits of time translates are only continuous. The pointwise quantity
of (4.7.2), `θ²qLow + θ²R² + dθ|W|²`, controls `M(0)² |∇θ|²`
(`tiltMean_smul_sq_le_qLow`): with `B = δ_g M(0) + M(0)h`, `h = ∇θ/θ`, `qLow` controls
`|B + (L/f)W|²` and `∫₀^∞ |δ_g M(s)|² ds`, and the latter controls `|δ_g M(0)|²`
(`varVec_zero_sq_le_integral`). Since `M(0) ≥ κ uᵢ/S` for `i ≠ i₀`, it controls
`(S − θ)² + ∑_{i ≠ i₀} uᵢ² |∇θ|²` (`sq_add_sum_sq_le_mixAii`).

## Main statements

* `Dockery.Internal.Linf.tiltMean_smul_sq_le_qLow`.
* `Dockery.Internal.Linf.sq_add_sum_sq_le_mixAii`.

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, revision of 29 December 2026 (bounded measurable `m`), §4.7, Lemma 4.7.1, (4.7.2).
-/

public section

namespace Dockery.Internal.Linf

open Set Filter MeasureTheory Dockery.Proof Dockery.Internal.ALG2 Dockery.Internal.ALG7
  Dockery.Internal.MIX

section Algebra

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Bounds on `φ''` and on the coefficient `L/f` of (4.7.2). -/
private theorem phi_bounds_mixAii {β M c₀ q : ℝ} (hβ₀ : 1 / 2 ≤ β) (hβ₁ : β ≤ 1)
    (hM0 : 0 ≤ M) (hMq : M ≤ q) (hc₀ : 0 < c₀) :
    1 ≤ (1 + q) ^ 2 * phi2 β M ∧
      |(c₀ / β - phi1 β M) / phi2 β M| ≤ (2 * c₀ + q) * (1 + q) ^ 2 := by
  have hβ : 0 < β := by linarith
  have hq0 : 0 ≤ q := hM0.trans hMq
  have hβM : 0 ≤ β * M := mul_nonneg hβ.le hM0
  have hβMq : β * M ≤ q :=
    (mul_le_mul_of_nonneg_right hβ₁ hM0).trans (by rw [one_mul]; exact hMq)
  have hpos : 0 < 1 + β * M := by linarith
  have hf2pos : 0 < phi2 β M := by unfold phi2; positivity
  have hf2low : 1 ≤ (1 + q) ^ 2 * phi2 β M := by
    unfold phi2
    rw [mul_one_div, le_div_iff₀ (by positivity), one_mul]
    exact pow_le_pow_left₀ hpos.le (by linarith) 2
  refine ⟨hf2low, ?_⟩
  have hf1a : 0 ≤ phi1 β M := by unfold phi1; positivity
  have hf1b : phi1 β M ≤ q := by
    unfold phi1
    rw [div_le_iff₀ hpos]
    nlinarith [mul_nonneg hq0 hβM]
  have h1 : |c₀ / β - phi1 β M| ≤ 2 * c₀ + q := by
    have e1 : c₀ / β ≤ 2 * c₀ := by rw [div_le_iff₀ hβ]; nlinarith
    have e2 : 0 ≤ c₀ / β := by positivity
    rw [abs_le]; constructor <;> linarith
  have h2 : 1 / phi2 β M ≤ (1 + q) ^ 2 := by rw [div_le_iff₀ hf2pos]; linarith
  rw [abs_div, abs_of_pos hf2pos, div_eq_mul_one_div]
  exact mul_le_mul h1 h2 (by positivity) (by positivity)

/-- The vector inequality behind `tiltMean_smul_sq_le_qLow`. -/
private theorem norm_smul_sq_le_mixAii {f2 lam Λ q a b : ℝ} (hf2 : 0 < f2)
    (hf2low : 1 ≤ (1 + q) ^ 2 * f2) (hlam : |lam| ≤ Λ) (hb : 0 ≤ b)
    (V0 W h : E) (M : ℝ) (hV0 : ‖V0‖ ^ 2 ≤ a * b) (ha : 0 ≤ a) :
    ‖M • h‖ ^ 2 ≤ 3 * (2 * (1 + q) ^ 2 + a + Λ ^ 2) *
      (f2 / 2 * ‖V0 + M • h + lam • W‖ ^ 2 + b + ‖W‖ ^ 2) := by
  have hA : ‖V0 + M • h + lam • W‖ ^ 2 ≤
      2 * (1 + q) ^ 2 * (f2 / 2 * ‖V0 + M • h + lam • W‖ ^ 2) := by
    have := mul_le_mul_of_nonneg_right hf2low (sq_nonneg ‖V0 + M • h + lam • W‖)
    calc ‖V0 + M • h + lam • W‖ ^ 2 = 1 * ‖V0 + M • h + lam • W‖ ^ 2 := by ring
      _ ≤ (1 + q) ^ 2 * f2 * ‖V0 + M • h + lam • W‖ ^ 2 := this
      _ = 2 * (1 + q) ^ 2 * (f2 / 2 * ‖V0 + M • h + lam • W‖ ^ 2) := by ring
  have hW : lam ^ 2 * ‖W‖ ^ 2 ≤ Λ ^ 2 * ‖W‖ ^ 2 := by
    have : lam ^ 2 ≤ Λ ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hlam 2
    exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
  have htri : ‖M • h‖ ≤ ‖V0 + M • h + lam • W‖ + ‖V0‖ + |lam| * ‖W‖ := by
    calc ‖M • h‖ = ‖(V0 + M • h + lam • W) - V0 - lam • W‖ := by congr 1; abel
      _ ≤ ‖(V0 + M • h + lam • W) - V0‖ + ‖lam • W‖ := norm_sub_le _ _
      _ ≤ ‖V0 + M • h + lam • W‖ + ‖V0‖ + ‖lam • W‖ := by gcongr; exact norm_sub_le _ _
      _ = ‖V0 + M • h + lam • W‖ + ‖V0‖ + |lam| * ‖W‖ := by rw [norm_smul, Real.norm_eq_abs]
  have hgen3 : ∀ x y z : ℝ, (x + y + z) ^ 2 ≤ 3 * (x ^ 2 + y ^ 2 + z ^ 2) := fun x y z ↦ by
    nlinarith [sq_nonneg (x - y), sq_nonneg (x - z), sq_nonneg (y - z)]
  have h1 := pow_le_pow_left₀ (norm_nonneg _) htri 2
  have e : (|lam| * ‖W‖) ^ 2 = lam ^ 2 * ‖W‖ ^ 2 := by rw [mul_pow, sq_abs]
  have h2 := hgen3 ‖V0 + M • h + lam • W‖ ‖V0‖ (|lam| * ‖W‖)
  rw [e] at h2
  have hT1 : 0 ≤ f2 / 2 * ‖V0 + M • h + lam • W‖ ^ 2 := by positivity
  have hW2 : 0 ≤ ‖W‖ ^ 2 := sq_nonneg _
  have hq2 : 0 ≤ 2 * (1 + q) ^ 2 := by positivity
  have hL2 : 0 ≤ Λ ^ 2 := sq_nonneg _
  have hgen : ∀ x y z r s t : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ z → 0 ≤ r → 0 ≤ s → 0 ≤ t →
      x * r + y * s + z * t ≤ (x + y + z) * (r + s + t) := fun x y z r s t hx hy hz hr hs ht ↦ by
    nlinarith [mul_nonneg hx hs, mul_nonneg hx ht, mul_nonneg hy hr, mul_nonneg hy ht,
      mul_nonneg hz hr, mul_nonneg hz hs]
  have h3 := hgen _ _ _ _ _ _ hq2 ha hL2 hT1 hb hW2
  nlinarith

end Algebra

/-- **`M(0)² |h|²` is controlled by the dissipated quantity** `qLow` of (4.7.2) and `|W|²`,
uniformly for `β ∈ [1/2, 1]` and positive densities `v`. -/
theorem tiltMean_smul_sq_le_qLow {N : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {k : Fin N → ℝ} {κ : ℝ} {i₀ : Fin N}
    (hk : RateDataQ k κ i₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ β : ℝ, 1 / 2 ≤ β → β ≤ 1 → ∀ v : Fin N → ℝ, (∀ i, 0 < v i) →
      ∀ (g : Fin N → E) (h : E),
        ‖Internal.ALG2.tiltMean Finset.univ k v 0 • h‖ ^ 2 ≤
          C * (qLow k β Internal.ALG6.cZero v g h + ‖tiltVec Finset.univ k v g 0‖ ^ 2) := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := varVec_zero_sq_le_integral (E := E) k hk.nonneg
  have hc₀ : (0 : ℝ) < Internal.ALG6.cZero := by rw [Internal.ALG6.cZero]; norm_num
  refine ⟨3 * (2 * (1 + qMix) ^ 2 + 4000000 * C₁ +
    ((2 * Internal.ALG6.cZero + qMix) * (1 + qMix) ^ 2) ^ 2), ?_,
    fun β hβ₀ hβ₁ v hv g h ↦ ?_⟩
  · have : (0 : ℝ) ≤ qMix := by rw [qMix]; norm_num
    positivity
  have hT := hk.tiltData hv
  have hb := (hT.bounds 0).1
  have hInt := (integrable_l_i58_q g h hT hβ₀ hβ₁).1
  have hI0 : 0 ≤ ∫ s in Ioi 0, ‖varVec Finset.univ k v s g‖ ^ 2 :=
    setIntegral_nonneg measurableSet_Ioi fun s _ ↦ sq_nonneg _
  have h01 : ∫ s in (0 : ℝ)..1, ‖varVec Finset.univ k v s g‖ ^ 2 ≤
      ∫ s in Ioi 0, ‖varVec Finset.univ k v s g‖ ^ 2 := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    exact setIntegral_mono_set hInt (ae_of_all _ fun s ↦ sq_nonneg _)
      (Eventually.of_forall Ioc_subset_Ioi_self)
  have hV0 := (hC₁ v hv g).trans (mul_le_mul_of_nonneg_left h01 hC₁0)
  have hβ : 0 < β := by linarith
  have hb2 : β ^ 2 ≤ 1 := pow_le_one₀ hβ.le hβ₁
  have hV0' : ‖varVec Finset.univ k v 0 g‖ ^ 2 ≤ 4000000 * C₁ *
      ((∫ s in Ioi 0, ‖varVec Finset.univ k v s g‖ ^ 2) / 4000000 / β ^ 2) := by
    refine hV0.trans ?_
    rw [show 4000000 * C₁ * ((∫ s in Ioi 0, ‖varVec Finset.univ k v s g‖ ^ 2) / 4000000 /
      β ^ 2) = C₁ * ((∫ s in Ioi 0, ‖varVec Finset.univ k v s g‖ ^ 2) / β ^ 2) by ring]
    refine mul_le_mul_of_nonneg_left ?_ hC₁0
    exact (le_div_iff₀ (by positivity)).2 (mul_le_of_le_one_right hI0 hb2)
  obtain ⟨hf2low, hlam⟩ := phi_bounds_mixAii (c₀ := Internal.ALG6.cZero) hβ₀ hβ₁ hb.1 hb.2 hc₀
  have hf2 : 0 < phi2 β (Internal.ALG2.tiltMean Finset.univ k v 0) := by
    unfold phi2; have := mul_nonneg hβ.le hb.1; positivity
  have key := norm_smul_sq_le_mixAii hf2 hf2low hlam (by positivity)
    (varVec Finset.univ k v 0 g) (tiltVec Finset.univ k v g 0) h
    (Internal.ALG2.tiltMean Finset.univ k v 0) hV0' (by positivity)
  simpa only [qLow] using key

/-- **The gradient-free lower bound at a point.** Values at a point `x`: `θ = θ(x)` with
`m₊/2 ≤ θ ≤ m₊`, densities `0 < wᵢ ≤ C_w`, any gradients `G` (of `vᵢ = wᵢ/θ`) and `gθ` (of
`θ`). With `C₂` from `tiltMean_smul_sq_le_qLow`,
`(S − θ)² + ∑_{i ≠ i₀} wᵢ² |gθ|² ≤ (1 + N A₀)(θ² qLow + θ² R² + dθ|W|²)`. -/
theorem sq_add_sum_sq_le_mixAii {N : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {k : Fin N → ℝ} {κ : ℝ} {i₀ : Fin N} (hk : RateDataQ k κ i₀)
    {C₂ : ℝ} (hC₂0 : 0 ≤ C₂)
    (hC₂ : ∀ β : ℝ, 1 / 2 ≤ β → β ≤ 1 → ∀ v : Fin N → ℝ, (∀ i, 0 < v i) →
      ∀ (g : Fin N → E) (h : E),
        ‖Internal.ALG2.tiltMean Finset.univ k v 0 • h‖ ^ 2 ≤
          C₂ * (qLow k β Internal.ALG6.cZero v g h + ‖tiltVec Finset.univ k v g 0‖ ^ 2))
    {d mp Cw θx : ℝ} (hd : 0 < d) (hmp : 0 < mp) (hCw : 0 ≤ Cw) (hθlo : mp / 2 ≤ θx)
    (hθhi : θx ≤ mp) (wv : Fin N → ℝ) (hwv : ∀ i, 0 < wv i) (hwC : ∀ i, wv i ≤ Cw)
    (G : Fin N → E) (gθ : E) :
    (∑ j, wv j - θx) ^ 2 + ∑ i ∈ Finset.univ.erase i₀, wv i ^ 2 * ‖gθ‖ ^ 2 ≤
      (1 + N * ((N * Cw * mp / κ) ^ 2 * C₂ * (4 / mp ^ 2 + 2 / (d * mp)))) *
        (θx ^ 2 * qLow k (θx / mp) Internal.ALG6.cZero (fun i ↦ wv i / θx) G (θx⁻¹ • gθ) +
          θx ^ 2 * ((∑ j, wv j) / θx - 1) ^ 2 +
          d * θx * ‖tiltVec Finset.univ k (fun i ↦ wv i / θx) G 0‖ ^ 2) := by
  have hθx : 0 < θx := by linarith
  have hκ := hk.kappa_pos
  have hβ₀ : 1 / 2 ≤ θx / mp := by rw [le_div_iff₀ hmp]; linarith
  have hβ₁ : θx / mp ≤ 1 := by rw [div_le_one hmp]; exact hθhi
  have hvp : ∀ i, 0 < wv i / θx := fun i ↦ div_pos (hwv i) hθx
  have hMh := hC₂ (θx / mp) hβ₀ hβ₁ (fun i ↦ wv i / θx) hvp G (θx⁻¹ • gθ)
  have hq0 : 0 ≤ qLow k (θx / mp) Internal.ALG6.cZero (fun i ↦ wv i / θx) G (θx⁻¹ • gθ) :=
    qLow_nonneg hk.nonneg (div_pos hθx hmp) _ (fun i ↦ (hvp i).le) _ _
  have hT := hk.tiltData hvp
  have hM0 := ((hT.bounds 0).1).1
  obtain ⟨M, hMd⟩ : ∃ M, M = Internal.ALG2.tiltMean Finset.univ k (fun i ↦ wv i / θx) 0 :=
    ⟨_, rfl⟩
  have hMeq : M * ∑ j, wv j / θx = ∑ j, wv j / θx * k j := by
    have hUpos : 0 < ∑ j, wv j / θx :=
      Finset.sum_pos (fun j _ ↦ hvp j) ⟨i₀, Finset.mem_univ _⟩
    rw [hMd, Internal.ALG2.tiltMean, div_mul_eq_mul_div, div_eq_iff (by
      simpa [tiltU] using hUpos.ne')]
    simp [tiltZ, tiltU, mul_comm]
  rw [← hMd] at hMh hM0
  obtain ⟨qv, hqd⟩ :
      ∃ q, q = qLow k (θx / mp) Internal.ALG6.cZero (fun i ↦ wv i / θx) G (θx⁻¹ • gθ) :=
    ⟨_, rfl⟩
  obtain ⟨Wn, hWd⟩ : ∃ q, q = ‖tiltVec Finset.univ k (fun i ↦ wv i / θx) G 0‖ ^ 2 := ⟨_, rfl⟩
  rw [← hqd, ← hWd] at hMh ⊢
  rw [← hqd] at hq0
  have hW2 : 0 ≤ Wn := by rw [hWd]; exact sq_nonneg _
  set S := ∑ j, wv j with hSdef
  have hSv : S = θx * ∑ j, wv j / θx := by
    rw [hSdef, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by field_simp
  have hSle : S ≤ N * Cw := by
    calc S = ∑ j, wv j := rfl
      _ ≤ ∑ _j : Fin N, Cw := Finset.sum_le_sum fun j _ ↦ hwC j
      _ = N * Cw := by simp
  have hhn : ‖θx⁻¹ • gθ‖ = ‖gθ‖ / θx := by
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hθx]; field_simp
  have hMhn : ‖M • (θx⁻¹ • gθ)‖ = M * (‖gθ‖ / θx) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hM0, hhn]
  set A₀ := (N * Cw * mp / κ) ^ 2 * C₂ * (4 / mp ^ 2 + 2 / (d * mp)) with hA₀
  have hA₀0 : 0 ≤ A₀ := by positivity
  have hwi : ∀ i, i ≠ i₀ → wv i ^ 2 * ‖gθ‖ ^ 2 ≤ A₀ * (θx ^ 2 * qv + d * θx * Wn) := by
    intro i hi
    have hki : κ ≤ k i := hk.kappa_le i hi
    have h1 : κ * wv i ≤ M * S := by
      have e1 : wv i / θx * k i ≤ ∑ j, wv j / θx * k j :=
        Finset.single_le_sum (f := fun j ↦ wv j / θx * k j)
          (fun j _ ↦ mul_nonneg (hvp j).le (hk.nonneg j)) (Finset.mem_univ i)
      have e3 : κ * (wv i / θx) ≤ M * ∑ j, wv j / θx := by
        rw [hMeq]
        calc κ * (wv i / θx) ≤ k i * (wv i / θx) := mul_le_mul_of_nonneg_right hki (hvp i).le
          _ = wv i / θx * k i := mul_comm _ _
          _ ≤ _ := e1
      have h' := mul_le_mul_of_nonneg_left e3 hθx.le
      calc κ * wv i = θx * (κ * (wv i / θx)) := by field_simp
        _ ≤ θx * (M * ∑ j, wv j / θx) := h'
        _ = M * S := by rw [hSv]; ring
    have h2 : wv i * ‖gθ‖ ≤ (N * Cw * mp / κ) * ‖M • (θx⁻¹ • gθ)‖ := by
      rw [hMhn]
      have hg0 : 0 ≤ ‖gθ‖ := norm_nonneg _
      have e1 : wv i ≤ M * S / κ := by rw [le_div_iff₀ hκ]; linarith
      have hSθ : S * θx ≤ N * Cw * mp := mul_le_mul hSle hθhi hθx.le (by positivity)
      calc wv i * ‖gθ‖ ≤ M * S / κ * ‖gθ‖ := mul_le_mul_of_nonneg_right e1 hg0
        _ = M * (S * θx) / κ * (‖gθ‖ / θx) := by field_simp
        _ ≤ M * (N * Cw * mp) / κ * (‖gθ‖ / θx) := by gcongr
        _ = N * Cw * mp / κ * (M * (‖gθ‖ / θx)) := by ring
    have h3 : wv i ^ 2 * ‖gθ‖ ^ 2 ≤ (N * Cw * mp / κ) ^ 2 * ‖M • (θx⁻¹ • gθ)‖ ^ 2 := by
      rw [← mul_pow, ← mul_pow]
      exact pow_le_pow_left₀ (mul_nonneg (hwv i).le (norm_nonneg _)) h2 2
    have f1 : 1 ≤ 4 / mp ^ 2 * θx ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), one_mul]
      have := pow_le_pow_left₀ (by positivity) hθlo 2
      nlinarith
    have f2 : 1 ≤ 2 / (d * mp) * (d * θx) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), one_mul]
      nlinarith
    have e1 : qv ≤ 4 / mp ^ 2 * (θx ^ 2 * qv) := by
      calc qv = 1 * qv := by ring
        _ ≤ 4 / mp ^ 2 * θx ^ 2 * qv := mul_le_mul_of_nonneg_right f1 hq0
        _ = _ := by ring
    have e2 : Wn ≤ 2 / (d * mp) * (d * θx * Wn) := by
      calc Wn = 1 * Wn := by ring
        _ ≤ 2 / (d * mp) * (d * θx) * Wn := mul_le_mul_of_nonneg_right f2 hW2
        _ = _ := by ring
    have e3 : 0 ≤ 4 / mp ^ 2 * (d * θx * Wn) := by positivity
    have e4 : 0 ≤ 2 / (d * mp) * (θx ^ 2 * qv) := by positivity
    have h4 : qv + Wn ≤ (4 / mp ^ 2 + 2 / (d * mp)) * (θx ^ 2 * qv + d * θx * Wn) := by
      have e5 : (4 / mp ^ 2 + 2 / (d * mp)) * (θx ^ 2 * qv + d * θx * Wn) =
          4 / mp ^ 2 * (θx ^ 2 * qv) + 4 / mp ^ 2 * (d * θx * Wn) +
          2 / (d * mp) * (θx ^ 2 * qv) + 2 / (d * mp) * (d * θx * Wn) := by ring
      rw [e5]; linarith
    calc wv i ^ 2 * ‖gθ‖ ^ 2 ≤ (N * Cw * mp / κ) ^ 2 * ‖M • (θx⁻¹ • gθ)‖ ^ 2 := h3
      _ ≤ (N * Cw * mp / κ) ^ 2 * (C₂ * (qv + Wn)) :=
        mul_le_mul_of_nonneg_left hMh (sq_nonneg _)
      _ ≤ (N * Cw * mp / κ) ^ 2 * (C₂ * ((4 / mp ^ 2 + 2 / (d * mp)) *
            (θx ^ 2 * qv + d * θx * Wn))) := by gcongr
      _ = A₀ * (θx ^ 2 * qv + d * θx * Wn) := by rw [hA₀]; ring
  have hQW : 0 ≤ θx ^ 2 * qv + d * θx * Wn := by positivity
  have hsum : ∑ i ∈ Finset.univ.erase i₀, wv i ^ 2 * ‖gθ‖ ^ 2 ≤
      N * A₀ * (θx ^ 2 * qv + d * θx * Wn) := by
    calc ∑ i ∈ Finset.univ.erase i₀, wv i ^ 2 * ‖gθ‖ ^ 2
        ≤ ∑ _i ∈ Finset.univ.erase i₀, A₀ * (θx ^ 2 * qv + d * θx * Wn) :=
          Finset.sum_le_sum fun i hi ↦ hwi i (Finset.ne_of_mem_erase hi)
      _ ≤ ∑ _i : Fin N, A₀ * (θx ^ 2 * qv + d * θx * Wn) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
            fun _ _ _ ↦ mul_nonneg hA₀0 hQW
      _ = N * A₀ * (θx ^ 2 * qv + d * θx * Wn) := by simp; ring
  have hS1 : (S - θx) ^ 2 = θx ^ 2 * (S / θx - 1) ^ 2 := by field_simp
  have hR2 : 0 ≤ θx ^ 2 * (S / θx - 1) ^ 2 := by positivity
  have hNA : 0 ≤ N * A₀ := by positivity
  have e : (1 + N * A₀) * (θx ^ 2 * qv + θx ^ 2 * (S / θx - 1) ^ 2 + d * θx * Wn) =
      θx ^ 2 * (S / θx - 1) ^ 2 + N * A₀ * (θx ^ 2 * qv + d * θx * Wn) +
      (θx ^ 2 * qv + d * θx * Wn) + N * A₀ * (θx ^ 2 * (S / θx - 1) ^ 2) := by ring
  rw [hS1, e]
  have := mul_nonneg hNA hR2
  linarith

end Dockery.Internal.Linf
