/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.Linf.ThmAii.Gaps
public import Dockery.Linf.Energy.Entropy
public import Dockery.Mixture.Dissipation.PartsQ
import Dockery.Mixture.Entropy.InputE1

/-!
# The density of the mixture functional as a function of the values

For a point value `θₓ > 0` of the steady state, the density of the mixture functional `ℋ`
(4.2.2) at values `y ∈ (0, ∞)ᴺ` of the densities is
`Φ(θₓ, y) = c₀m₊θₓ(ρ − 1 − log ρ) + θₓ² Ψ(θₓ/m₊, y/θₓ)`, `ρ = ∑ⱼ yⱼ/θₓ` (`mixDens`). By Input E1
it has the derivative `z ↦ ∑ᵢ gᵢ(θₓ, y) zᵢ` (`mixDens'`), with the coefficients
`gᵢ = c₀m₊(1 − 1/ρ) + θₓΨᵢ(θₓ/m₊, y/θₓ)` (`mixCoef`; at `y = v(x)`, `θₓ = θ(x)`, this is
`Dockery.Proof.gTil`), and it is `C¹`, hence Lipschitz on compact boxes of positive values.
These are the inputs of the chain rule `Dockery.Internal.Linf.integral_comp_eq_add_integral`.

## Main definitions

* `Dockery.Internal.Linf.mixCoef`, `Dockery.Internal.Linf.mixDens`,
  `Dockery.Internal.Linf.mixDens'`.

## Main statements

* `Dockery.Internal.Linf.hasFDerivAt_mixDens`,
  `Dockery.Internal.Linf.exists_lipschitzOnWith_mixDens`.
* `Dockery.Internal.Linf.continuousOn_mixDens`, `Dockery.Internal.Linf.continuousOn_mixCoef`.
* `Dockery.Internal.Linf.mixEntropy_eq_integral_mixDens`.

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, revision of 29 December 2026 (bounded measurable `m`), §4.2, (4.2.2).
-/

public section

namespace Dockery.Internal.Linf

open Set Filter Topology MeasureTheory Dockery.Proof

variable {N : ℕ}

/-- The coefficient `gᵢ(θₓ, y) = c₀m₊(1 − 1/ρ) + θₓΨᵢ(θₓ/m₊, y/θₓ)`, `ρ = ∑ⱼ yⱼ/θₓ`. -/
noncomputable def mixCoef (c₀ mp : ℝ) (k : Fin N → ℝ) (θx : ℝ) (y : Fin N → ℝ) (i : Fin N) :
    ℝ :=
  c₀ * mp * (1 - (∑ j, y j / θx)⁻¹) + θx * psiI k (θx / mp, fun j ↦ y j / θx) i

/-- The density `Φ(θₓ, y) = c₀m₊θₓ(ρ − 1 − log ρ) + θₓ² Ψ(θₓ/m₊, y/θₓ)`. -/
noncomputable def mixDens (c₀ mp : ℝ) (k : Fin N → ℝ) (θx : ℝ) (y : Fin N → ℝ) : ℝ :=
  c₀ * mp * θx * (∑ j, y j / θx - 1 - Real.log (∑ j, y j / θx)) +
    θx ^ 2 * Dockery.sEntropy k (θx / mp) (fun j ↦ y j / θx)

/-- The derivative of `mixDens` in `y`: `z ↦ ∑ᵢ gᵢ(θₓ, y) zᵢ`. -/
noncomputable def mixDens' (c₀ mp : ℝ) (k : Fin N → ℝ) (θx : ℝ) (y : Fin N → ℝ) :
    (Fin N → ℝ) →L[ℝ] ℝ :=
  ∑ i, mixCoef c₀ mp k θx y i • ContinuousLinearMap.proj i

/-- At `θₓ = θ(x)`, `y = w(x)`, the coefficient is `θGᵢ(x)` (`Dockery.Proof.gTil`). -/
theorem mixCoef_eq_gTil {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (c₀ mp : ℝ) (k : Fin N → ℝ) (θ : E → ℝ) (w : Fin N → E → ℝ) (x : E)
    (i : Fin N) : mixCoef c₀ mp k (θ x) (fun j ↦ w j x) i = gTil (c₀ * mp) mp k θ w i x := by
  simp only [mixCoef, gTil, rhoMap, qMap]

theorem mixDens'_apply (c₀ mp : ℝ) (k : Fin N → ℝ) (θx : ℝ) (y z : Fin N → ℝ) :
    mixDens' c₀ mp k θx y z = ∑ i, mixCoef c₀ mp k θx y i * z i := by
  simp [mixDens']

theorem hasFDerivAt_apply_div_mix (θx : ℝ) (y : Fin N → ℝ) (j : Fin N) :
    HasFDerivAt (fun y : Fin N → ℝ ↦ y j / θx)
      (θx⁻¹ • (ContinuousLinearMap.proj j : (Fin N → ℝ) →L[ℝ] ℝ)) y := by
  simpa only [div_eq_mul_inv] using (hasFDerivAt_apply j y).mul_const θx⁻¹

/-- The normalisation `y ↦ (θₓ/m₊, y/θₓ)`. -/
theorem hasFDerivAt_mixNormalise (θx mp : ℝ) (y : Fin N → ℝ) :
    HasFDerivAt (fun y : Fin N → ℝ ↦ ((θx / mp, fun j ↦ y j / θx) : ℝ × (Fin N → ℝ)))
      ((0 : (Fin N → ℝ) →L[ℝ] ℝ).prod
        (ContinuousLinearMap.pi fun j ↦ θx⁻¹ • ContinuousLinearMap.proj j)) y :=
  (hasFDerivAt_const (θx / mp) y).prodMk
    (hasFDerivAt_pi.2 fun j ↦ hasFDerivAt_apply_div_mix θx y j)

theorem mixNormalise_mem {θx mp : ℝ} (hθx : 0 < θx) (hmp : 0 < mp) {y : Fin N → ℝ}
    (hy : ∀ j, 0 < y j) : ((θx / mp, fun j ↦ y j / θx) : ℝ × (Fin N → ℝ)) ∈ posDom N :=
  ⟨div_pos hθx hmp, fun j ↦ div_pos (hy j) hθx⟩

theorem sum_div_pos_of_pos [Nonempty (Fin N)] {θx : ℝ} (hθx : 0 < θx) {y : Fin N → ℝ}
    (hy : ∀ j, 0 < y j) : 0 < ∑ j, y j / θx :=
  Finset.sum_pos (fun j _ ↦ div_pos (hy j) hθx) Finset.univ_nonempty

/-- **The derivative of the density** (Input E1). -/
theorem hasFDerivAt_mixDens {k : Fin N → ℝ} {κ : ℝ} {i₀ : Fin N}
    (hk : Dockery.Internal.MIX.RateDataQ k κ i₀) (c₀ : ℝ) {mp : ℝ} (hmp : 0 < mp) {θx : ℝ}
    (hθx : 0 < θx) {y : Fin N → ℝ} (hy : ∀ j, 0 < y j) :
    HasFDerivAt (mixDens c₀ mp k θx) (mixDens' c₀ mp k θx y) y := by
  have hNe : Nonempty (Fin N) := ⟨i₀⟩
  have hρ := sum_div_pos_of_pos hθx hy
  have h1 : HasFDerivAt (fun y : Fin N → ℝ ↦ ∑ j, y j / θx)
      (∑ j : Fin N, θx⁻¹ • (ContinuousLinearMap.proj j : (Fin N → ℝ) →L[ℝ] ℝ)) y :=
    HasFDerivAt.fun_sum fun j _ ↦ hasFDerivAt_apply_div_mix θx y j
  have hμ := ((h1.sub_const 1).sub (h1.log hρ.ne')).const_mul (c₀ * mp * θx)
  have hq := mixNormalise_mem hθx hmp hy
  have hψ : HasFDerivAt (psiFun k) (fderiv ℝ (psiFun k) (θx / mp, fun j ↦ y j / θx))
      (θx / mp, fun j ↦ y j / θx) := by
    have h2 : ContDiffOn ℝ 2 (psiFun k) (posDom N) :=
      (Dockery.Internal.EIN.inputE1_holds k i₀ hk.zero hk.pos).1
    exact ((h2.contDiffAt (isOpen_posDom.mem_nhds hq)).differentiableAt
      (by norm_num)).hasFDerivAt
  have hΨ := (hψ.comp y (hasFDerivAt_mixNormalise θx mp y)).const_mul (θx ^ 2)
  refine (hμ.add hΨ).congr_fderiv (ContinuousLinearMap.ext fun z ↦ ?_)
  have hz : ((0 : (Fin N → ℝ) →L[ℝ] ℝ).prod
      (ContinuousLinearMap.pi fun j ↦ θx⁻¹ • ContinuousLinearMap.proj j)) z =
      ((0 : ℝ), fun j ↦ z j / θx) := by
    ext j
    · simp
    · simp [div_eq_inv_mul]
  have hs := sum_mul_psiI k (θx / mp, fun j ↦ y j / θx) (fun j ↦ z j / θx)
  simp only [add_apply, smul_apply, sub_apply, ContinuousLinearMap.comp_apply, hz, ← hs,
    smul_eq_mul, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.proj_apply,
    mixDens'_apply, mixCoef]
  have hθ0 : θx ≠ 0 := hθx.ne'
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  field_simp

/-- The density is `C¹` near positive values (Input E1). -/
theorem contDiffAt_mixDens {k : Fin N → ℝ} {κ : ℝ} {i₀ : Fin N}
    (hk : Dockery.Internal.MIX.RateDataQ k κ i₀) (c₀ : ℝ) {mp : ℝ} (hmp : 0 < mp) {θx : ℝ}
    (hθx : 0 < θx) {y : Fin N → ℝ} (hy : ∀ j, 0 < y j) :
    ContDiffAt ℝ 1 (mixDens c₀ mp k θx) y := by
  have hNe : Nonempty (Fin N) := ⟨i₀⟩
  have hρ := sum_div_pos_of_pos hθx hy
  have hs : ContDiff ℝ 1 (fun y : Fin N → ℝ ↦ ∑ j, y j / θx) :=
    ContDiff.sum fun j _ ↦ (contDiff_apply ℝ (fun _ : Fin N ↦ ℝ) j).div_const θx
  have hA : ContDiff ℝ 1
      (fun y : Fin N → ℝ ↦ ((θx / mp, fun j ↦ y j / θx) : ℝ × (Fin N → ℝ))) :=
    contDiff_const.prodMk (contDiff_pi.2 fun j ↦
      (contDiff_apply ℝ (fun _ : Fin N ↦ ℝ) j).div_const θx)
  have h2 : ContDiffOn ℝ 2 (psiFun k) (posDom N) :=
    (Dockery.Internal.EIN.inputE1_holds k i₀ hk.zero hk.pos).1
  have hψ : ContDiffAt ℝ 1 (psiFun k) (θx / mp, fun j ↦ y j / θx) :=
    (h2.contDiffAt (isOpen_posDom.mem_nhds (mixNormalise_mem hθx hmp hy))).of_le
      (by norm_num)
  have hμ : ContDiffAt ℝ 1 (fun y : Fin N → ℝ ↦ c₀ * mp * θx *
      (∑ j, y j / θx - 1 - Real.log (∑ j, y j / θx))) y :=
    contDiffAt_const.mul ((hs.contDiffAt.sub contDiffAt_const).sub
      (hs.contDiffAt.log hρ.ne'))
  have hΨ := hψ.comp y hA.contDiffAt
  have e : mixDens c₀ mp k θx = fun y ↦ c₀ * mp * θx *
      (∑ j, y j / θx - 1 - Real.log (∑ j, y j / θx)) +
        θx ^ 2 * (psiFun k ∘ fun y : Fin N → ℝ ↦
          ((θx / mp, fun j ↦ y j / θx) : ℝ × (Fin N → ℝ))) y := rfl
  rw [e]
  exact hμ.add (contDiffAt_const.mul hΨ)

/-- The density is Lipschitz on every box `[δ, C]ᴺ`, `δ > 0`. -/
theorem exists_lipschitzOnWith_mixDens {k : Fin N → ℝ} {κ : ℝ} {i₀ : Fin N}
    (hk : Dockery.Internal.MIX.RateDataQ k κ i₀) (c₀ : ℝ) {mp : ℝ} (hmp : 0 < mp) {θx : ℝ}
    (hθx : 0 < θx) {δ C : ℝ} (hδ : 0 < δ) :
    ∃ L, LipschitzOnWith L (mixDens c₀ mp k θx) (univ.pi fun _ : Fin N ↦ Icc δ C) := by
  have hcd : ContDiffOn ℝ 1 (mixDens c₀ mp k θx) (univ.pi fun _ : Fin N ↦ Icc δ C) := by
    intro y hy
    have hy' : ∀ j, y j ∈ Icc δ C := mem_univ_pi.1 hy
    exact (contDiffAt_mixDens hk c₀ hmp hθx fun j ↦
      hδ.trans_le (hy' j).1).contDiffWithinAt
  exact hcd.exists_lipschitzOnWith one_ne_zero (convex_pi fun _ _ ↦ convex_Icc δ C)
    (isCompact_univ_pi fun _ ↦ isCompact_Icc)

section Continuity

variable {X : Type*} [TopologicalSpace X] {s : Set X} {θ : X → ℝ} {w : Fin N → X → ℝ}

theorem continuousOn_mixRho (hθc : ContinuousOn θ s) (hθ : ∀ x ∈ s, 0 < θ x)
    (hwc : ∀ j, ContinuousOn (w j) s) : ContinuousOn (fun x ↦ ∑ j, w j x / θ x) s :=
  continuousOn_finsetSum _ fun j _ ↦ (hwc j).div hθc fun x hx ↦ (hθ x hx).ne'

theorem continuousOn_mixNormalise {mp : ℝ} (hθc : ContinuousOn θ s) (hθ : ∀ x ∈ s, 0 < θ x)
    (hwc : ∀ j, ContinuousOn (w j) s) :
    ContinuousOn (fun x ↦ ((θ x / mp, fun j ↦ w j x / θ x) : ℝ × (Fin N → ℝ))) s :=
  (hθc.div_const mp).prodMk (continuousOn_pi.2 fun j ↦
    (hwc j).div hθc fun x hx ↦ (hθ x hx).ne')

/-- The `μ`-part of the density is continuous along continuous positive data. -/
theorem continuousOn_mixMu [Nonempty (Fin N)] (c₀ mp : ℝ) (hθc : ContinuousOn θ s)
    (hθ : ∀ x ∈ s, 0 < θ x) (hwc : ∀ j, ContinuousOn (w j) s)
    (hw : ∀ j, ∀ x ∈ s, 0 < w j x) :
    ContinuousOn (fun x ↦ c₀ * mp * θ x *
      (∑ j, w j x / θ x - 1 - Real.log (∑ j, w j x / θ x))) s := by
  have hρ := continuousOn_mixRho hθc hθ hwc
  exact (continuousOn_const.mul hθc).mul ((hρ.sub continuousOn_const).sub
    (hρ.log fun x hx ↦ (sum_div_pos_of_pos (hθ x hx) fun j ↦ hw j x hx).ne'))

/-- The `Ψ`-part of the density is continuous along continuous positive data (Input E1). -/
theorem continuousOn_mixPsi {k : Fin N → ℝ} {κ : ℝ} {i₀ : Fin N}
    (hk : Dockery.Internal.MIX.RateDataQ k κ i₀) {mp : ℝ} (hmp : 0 < mp)
    (hθc : ContinuousOn θ s) (hθ : ∀ x ∈ s, 0 < θ x) (hwc : ∀ j, ContinuousOn (w j) s)
    (hw : ∀ j, ∀ x ∈ s, 0 < w j x) :
    ContinuousOn (fun x ↦ θ x ^ 2 * Dockery.sEntropy k (θ x / mp) (fun j ↦ w j x / θ x)) s := by
  have h2 : ContDiffOn ℝ 2 (psiFun k) (posDom N) :=
    (Dockery.Internal.EIN.inputE1_holds k i₀ hk.zero hk.pos).1
  have hc : ContinuousOn (fun x ↦ psiFun k ((θ x / mp, fun j ↦ w j x / θ x))) s :=
    h2.continuousOn.comp (continuousOn_mixNormalise hθc hθ hwc) fun x hx ↦
      mixNormalise_mem (hθ x hx) hmp fun j ↦ hw j x hx
  exact (hθc.pow 2).mul hc

/-- The density is continuous along continuous positive data (Input E1). -/
theorem continuousOn_mixDens {k : Fin N → ℝ} {κ : ℝ} {i₀ : Fin N}
    (hk : Dockery.Internal.MIX.RateDataQ k κ i₀) (c₀ : ℝ) {mp : ℝ} (hmp : 0 < mp)
    (hθc : ContinuousOn θ s) (hθ : ∀ x ∈ s, 0 < θ x) (hwc : ∀ j, ContinuousOn (w j) s)
    (hw : ∀ j, ∀ x ∈ s, 0 < w j x) :
    ContinuousOn (fun x ↦ mixDens c₀ mp k (θ x) (fun j ↦ w j x)) s := by
  have : Nonempty (Fin N) := ⟨i₀⟩
  exact (continuousOn_mixMu c₀ mp hθc hθ hwc hw).add (continuousOn_mixPsi hk hmp hθc hθ hwc hw)

/-- The coefficients are continuous along continuous positive data (Input E1). -/
theorem continuousOn_mixCoef {k : Fin N → ℝ} {κ : ℝ} {i₀ : Fin N}
    (hk : Dockery.Internal.MIX.RateDataQ k κ i₀) (c₀ : ℝ) {mp : ℝ} (hmp : 0 < mp)
    (hθc : ContinuousOn θ s) (hθ : ∀ x ∈ s, 0 < θ x) (hwc : ∀ j, ContinuousOn (w j) s)
    (hw : ∀ j, ∀ x ∈ s, 0 < w j x) (i : Fin N) :
    ContinuousOn (fun x ↦ mixCoef c₀ mp k (θ x) (fun j ↦ w j x) i) s := by
  have : Nonempty (Fin N) := ⟨i₀⟩
  have hψ : ContinuousOn (fun q ↦ psiI k q i) (posDom N) :=
    (Dockery.Internal.MIX.contDiffOn_psiIQ Dockery.Internal.EIN.inputE1_holds hk i).continuousOn
  have hc : ContinuousOn (fun x ↦ psiI k ((θ x / mp, fun j ↦ w j x / θ x)) i) s :=
    hψ.comp (continuousOn_mixNormalise hθc hθ hwc) fun x hx ↦
      mixNormalise_mem (hθ x hx) hmp fun j ↦ hw j x hx
  exact continuousOn_const.mul (continuousOn_const.sub ((continuousOn_mixRho hθc hθ hwc).inv₀
    fun x hx ↦ (sum_div_pos_of_pos (hθ x hx) fun j ↦ hw j x hx).ne')) |>.add (hθc.mul hc)

end Continuity

/-- **The mixture functional as an integral of the density.** If `θ` and `u(t)` are continuous
and positive on `Ω̄` (`Ω` bounded), then `ℋ(t) = ∫_Ω Φ(θ(x), u(t, x)) dx`. -/
theorem mixEntropy_eq_integral_mixDens {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩb : Bornology.IsBounded Ω) {θ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hθc : ContinuousOn θ (closure Ω)) (hθ : ∀ x ∈ closure Ω, 0 < θ x) {k : Fin N → ℝ}
    {κ : ℝ} {i₀ : Fin N} (hk : Dockery.Internal.MIX.RateDataQ k κ i₀) (c₀ : ℝ) {mp : ℝ}
    (hmp : 0 < mp) {u : Fin N → ℝ → EuclideanSpace ℝ (Fin n) → ℝ} {t : ℝ}
    (huc : ∀ j, ContinuousOn (u j t) (closure Ω)) (hu : ∀ j, ∀ x ∈ closure Ω, 0 < u j t x) :
    mixEntropy Ω θ c₀ mp k u t = ∫ x in Ω, mixDens c₀ mp k (θ x) (fun j ↦ u j t x) := by
  have : Nonempty (Fin N) := ⟨i₀⟩
  have h1 := integrableOn_of_continuousOn_closure hΩb
    (continuousOn_mixMu (w := fun j ↦ u j t) c₀ mp hθc hθ huc hu)
  have h2 := integrableOn_of_continuousOn_closure hΩb
    (continuousOn_mixPsi (w := fun j ↦ u j t) hk hmp hθc hθ huc hu)
  simp only [mixEntropy, entropyMu, entropyPsi, rhoOf]
  rw [← integral_add h1 h2]
  rfl

end Dockery.Internal.Linf
