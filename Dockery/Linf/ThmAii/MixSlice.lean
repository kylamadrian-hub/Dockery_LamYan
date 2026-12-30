/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Dockery.Linf.ThmAii.Steps
public import Dockery.Linf.Hyp.Green
import Dockery.Linf.Slice.Identity
import Dockery.Mixture.Dissipation.DissipationQ
import Dockery.Mixture.Dissipation.GradCalc
import Dockery.Mixture.Entropy.InputE1
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.WeakCalculus

/-!
# The mixture dissipation identity at a fixed time, for `W^{2,2}` densities

At a fixed time, let the densities `vⱼ > 0` be continuous on `Ω̄`, differentiable in `Ω` with a
derivative `Dvⱼ` continuous on `Ω̄` annihilating the inward normal on `∂Ω`, and in `W^{2,2}(Ω)`
with second derivatives `D2vⱼ`; let `vtⱼ ∈ L¹(Ω)` with `vtⱼ = dⱼ Δvⱼ + (m − S) vⱼ` a.e. in `Ω`,
`dⱼ = d₀(1 + kⱼ)`. With `θ` a positive strong steady state (`IsSteadyLinf`) with diffusion rate
`d₀`, rates `k` as in §5 (`RateDataQ`) and `m₊ > 0`,
`−∫_Ω ∑ᵢ θGᵢ vtᵢ = ∫_Ω mixIntegrand`, where `θGᵢ = gTil (c₀m₊) m₊ k θ v i`.

This is the computation of `Dockery.Internal.MIX.neg_deriv_entropy_eqQ` (Lemma 5.3.1), with
Green's formula for `W^{2,2}` functions with continuous gradient
(`Dockery.Internal.Linf.GreenC1`) against the tests `θGᵢ`, the weak form of (1.2)
(`Dockery.Internal.Linf.integral_green_linf`) against `ρ − 1`, and the equation used a.e. in `Ω`.

## Main statements

* `Dockery.Internal.Linf.neg_integral_gTil_mul_eq_linf`.

## References

* A. Yan and K.-Y. Lam,
  *Selection for slow dispersal in multispecies competition: A computer-assisted proof*,
  manuscript, revision of 29 December 2026 (bounded measurable `m`), §5.3, Lemma 5.3.1.
-/

public section

namespace Dockery.Internal.Linf

open Set Filter Topology MeasureTheory TauCeti.PDE ReactionDiffusionLib.GilbargTrudinger
open Dockery.Proof
open scoped Gradient RealInnerProductSpace

variable {n N : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)

/-- The pointwise algebra of the mixture dissipation identity: with
`∑ᵢ gᵢvtᵢ = A + (m − S)P`, `t₃ = A + d₀B`, `P = c₀m₊θ(ρ − 1)`, `S = θρ` and `I = F`,
`−∑ᵢ gᵢvtᵢ = c₀m₊θ²(ρ − 1)² + d₀(B − c₀m₊I) + c₀m₊((ρ − 1)θ(θ − m) + d₀F) − t₃`. -/
theorem mixSlice_pointwise_algebra {G A P S B t₃ mx θx ρ c d₀ I F : ℝ}
    (e1 : G = A + (mx - S) * P) (e3 : t₃ = A + d₀ * B) (hP : P = c * (θx * (ρ - 1)))
    (hS : S = θx * ρ) (hI : I = F) :
    -G = c * (θx ^ 2 * (ρ - 1) ^ 2) + d₀ * (B - c * I) +
      c * ((ρ - 1) * (θx * (θx - mx)) + d₀ * F) - t₃ := by
  subst e1 e3 hP hS hI
  ring

/-- **The mixture dissipation identity at a fixed time, `W^{2,2}` densities.** See the module
docstring. -/
theorem neg_integral_gTil_mul_eq_linf {Ω : Set 𝔼} (hG : GreenC1 Ω) (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) {m θ : 𝔼 → ℝ} {d₀ : ℝ} (hθ : IsSteadyLinf Ω m d₀ θ)
    (hθpos : ∀ x ∈ closure Ω, 0 < θ x) {k : Fin N → ℝ} {κ : ℝ} {i₀ : Fin N}
    (hk : Dockery.Internal.MIX.RateDataQ k κ i₀) {mp : ℝ} (hmp : 0 < mp) (c₀ : ℝ)
    {d : Fin N → ℝ} (hd : ∀ i, d i = d₀ * (1 + k i)) {v vt : Fin N → 𝔼 → ℝ}
    {Dv : Fin N → 𝔼 → 𝔼 →L[ℝ] ℝ} {D2v : Fin N → Fin n → Fin n → 𝔼 → ℝ}
    (hvc : ∀ j, ContinuousOn (v j) (closure Ω)) (hvpos : ∀ j, ∀ x ∈ closure Ω, 0 < v j x)
    (hDvc : ∀ j, ContinuousOn (Dv j) (closure Ω))
    (hvD : ∀ j, ∀ x ∈ Ω, HasFDerivAt (v j) (Dv j x) x)
    (hDvb : ∀ j, ∀ x ∈ frontier Ω, Dv j x (inwardUnitNormal Ω x) = 0)
    (hW : ∀ j, HasW2pWeakDerivs Ω 2 (v j) (fun i x ↦ Dv j x (EuclideanSpace.single i 1))
      (D2v j))
    (hvti : ∀ j, IntegrableOn (vt j) Ω)
    (hvt : ∀ j, ∀ᵐ x ∂(volume.restrict Ω),
      vt j x = d j * ∑ i, D2v j i i x + (m x - ∑ l, v l x) * v j x) :
    -∫ x in Ω, ∑ i, gTil (c₀ * mp) mp k θ v i x * vt i x =
      ∫ x in Ω, mixIntegrand c₀ mp d₀ k θ v x := by
  classical
  have hNe : Nonempty (Fin N) := ⟨i₀⟩
  have hcpt : IsCompact (closure Ω) := hΩb.isCompact_closure
  have hms : MeasurableSet Ω := hΩo.measurableSet
  have hfin : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  obtain ⟨Dθ, hDθc, hθD, -⟩ := hθ.exists_fderiv_ext hΩo
  have hθc : ContinuousOn θ (closure Ω) := hθ.1
  have hDveq : ∀ j, ∀ x ∈ Ω, fderiv ℝ (v j) x = Dv j x := fun j x hx ↦ (hvD j x hx).fderiv
  have bnd : ∀ {g : 𝔼 → ℝ} {Dg : 𝔼 → 𝔼 →L[ℝ] ℝ}, ContinuousOn Dg (closure Ω) →
      (∀ x ∈ Ω, HasFDerivAt g (Dg x) x) → ∃ B, ∀ x ∈ Ω, ‖fderiv ℝ g x‖ ≤ B := by
    intro g Dg hc hD
    obtain ⟨B, hB⟩ := hcpt.exists_bound_of_continuousOn hc
    exact ⟨B, fun x hx ↦ by rw [(hD x hx).fderiv]; exact hB x (subset_closure hx)⟩
  have hSD : SliceData Ω θ v :=
    { θ_cd := contDiffOn_one_of_hasFDerivAt hΩo hθD (hDθc.mono subset_closure)
      θ_c := hθc
      θ_pos := hθpos
      θ_D := bnd hDθc hθD
      w_cd := fun j ↦ contDiffOn_one_of_hasFDerivAt hΩo (hvD j) ((hDvc j).mono subset_closure)
      w_c := hvc
      w_pos := hvpos
      w_D := fun j ↦ bnd (hDvc j) (hvD j) }
  have hGr := fun i ↦ Dockery.Internal.MIX.regular_gTilQ hSD hΩo hcpt
    Dockery.Internal.EIN.inputE1_holds hk hmp (c₀ * mp) i
  have hRr := hSD.regular_rho hΩo hcpt
  -- the weak Laplacians and Green's formula for `vⱼ`
  set L : Fin N → 𝔼 → ℝ := fun j x ↦ ∑ i, D2v j i i x with hL
  have hLm : ∀ j, MemLp (L j) 2 (volume.restrict Ω) := fun j ↦
    memLp_finsetSum _ fun i _ ↦ (hW j).2.2.2.1 i i
  have hDvic : ∀ j i, ContinuousOn (fun x ↦ Dv j x (EuclideanSpace.single i 1)) (closure Ω) :=
    fun j i ↦ (hDvc j).clm_apply continuousOn_const
  have hNeu : ∀ j, ∀ x ∈ frontier Ω,
      ∑ i, inwardUnitNormal Ω x i * Dv j x (EuclideanSpace.single i 1) = 0 := by
    intro j x hx
    rw [← hDvb j x hx]
    conv_rhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr (inwardUnitNormal Ω x)]
    simp only [map_sum, map_smul, smul_eq_mul, EuclideanSpace.basisFun_repr,
      EuclideanSpace.basisFun_apply]
  have green : ∀ j {g : 𝔼 → ℝ} {B : ℝ}, ContDiffOn ℝ 1 g Ω → ContinuousOn g (closure Ω) →
      (∀ x ∈ Ω, ‖fderiv ℝ g x‖ ≤ B) →
      IntegrableOn (fun x ↦ g x * L j x + fderiv ℝ g x (∇ (v j) x)) Ω ∧
        ∫ x in Ω, (g x * L j x + fderiv ℝ g x (∇ (v j) x)) = 0 := by
    intro j g B hgC hgc hgB
    have hgr := hG (v j) _ (D2v j) g B (hW j) (hDvic j) (hNeu j) hgC hgc hgB
    have I1 : IntegrableOn (fun x ↦ g x * L j x) Ω :=
      (ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.memLp_mul_of_continuousOn hΩo hΩb
        (hLm j) hgc).integrable (by norm_num)
    have I2 := integrableOn_sum_fderiv_mul hΩo hΩb (hDvic j) hgC hgB
    have heq : EqOn (fun x ↦ g x * ∑ i, D2v j i i x +
        ∑ i, fderiv ℝ g x (EuclideanSpace.single i 1) * Dv j x (EuclideanSpace.single i 1))
        (fun x ↦ g x * L j x + fderiv ℝ g x (∇ (v j) x)) Ω := by
      intro x hx
      simp only [hL, fderiv_apply_gradient, hDveq j x hx]
    refine ⟨(I1.add I2).congr_fun heq hms, ?_⟩
    rw [← setIntegral_congr_fun hms heq]
    exact hgr
  set g : Fin N → 𝔼 → ℝ := fun i ↦ gTil (c₀ * mp) mp k θ v i with hg
  have T3 : ∀ i, IntegrableOn (fun x ↦ g i x * L i x + fderiv ℝ (g i) x (∇ (v i) x)) Ω ∧
      ∫ x in Ω, (g i x * L i x + fderiv ℝ (g i) x (∇ (v i) x)) = 0 := fun i ↦ by
    obtain ⟨hC1, hCc, C, hC⟩ := hGr i
    exact green i hC1 hCc hC
  obtain ⟨T1i, T1z⟩ := integral_green_linf hG hΩo hΩb hθ hRr.1 hRr.2.1 hRr.2.2.choose_spec
  -- the rate is integrable
  have hcm : ∀ {c h : 𝔼 → ℝ}, ContinuousOn c (closure Ω) → IntegrableOn h Ω →
      IntegrableOn (fun x ↦ c x * h x) Ω := fun hc hh ↦
    memLp_one_iff_integrable.1
      (ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.memLp_mul_of_continuousOn hΩo hΩb
        (memLp_one_iff_integrable.2 hh) hc)
  have hRi : IntegrableOn (fun x ↦ ∑ i, g i x * vt i x) Ω :=
    integrable_finsetSum _ fun i _ ↦ hcm (hGr i).2.1 (hvti i)
  -- the pointwise identity, a.e. in `Ω`
  set Y : 𝔼 → ℝ := fun x ↦ mixIntegrand c₀ mp d₀ k θ v x with hY
  set t1 : 𝔼 → ℝ := fun x ↦ (rhoMap θ v x - 1) * (θ x * (θ x - m x)) +
    d₀ * fderiv ℝ (fun y ↦ rhoMap θ v y - 1) x (∇ θ x) with ht1
  set t3 : 𝔼 → ℝ := fun x ↦ ∑ i, d i * (g i x * L i x + fderiv ℝ (g i) x (∇ (v i) x))
    with ht3
  have hpt : ∀ᵐ x ∂(volume.restrict Ω),
      -(∑ i, g i x * vt i x) = Y x + c₀ * mp * t1 x - t3 x := by
    filter_upwards [ae_all_iff.2 hvt, ae_restrict_mem hms] with x hvx hx
    have hθx := hθpos x (subset_closure hx)
    have hP := Dockery.Internal.MIX.sum_gTil_mulQ (c₀ := c₀) Dockery.Internal.EIN.inputE1_holds
      hk hmp hθx fun i ↦ hvpos i x (subset_closure hx)
    have hS : ∑ j, v j x = θ x * rhoMap θ v x := by
      simp only [rhoMap, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by field_simp
    have e1 : ∑ i, g i x * vt i x = ∑ i, d i * (g i x * L i x) +
        (m x - ∑ j, v j x) * ∑ i, g i x * v i x := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hvx i]
      ring
    have e3 : t3 x = ∑ i, d i * (g i x * L i x) +
        d₀ * ∑ i, (1 + k i) * ⟪∇ (g i) x, ∇ (v i) x⟫ := by
      rw [ht3, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hd i, inner_gradient_eq_fderiv]
      ring
    exact mixSlice_pointwise_algebra e1 e3 hP hS (inner_gradient_eq_fderiv _ _ _)
  -- integrability of the pieces and conclusion
  have ht1i : IntegrableOn t1 Ω := T1i
  have ht1z : ∫ x in Ω, t1 x = 0 := T1z
  have ht3i : IntegrableOn t3 Ω :=
    integrable_finsetSum _ fun i _ ↦ (T3 i).1.const_mul (d i)
  have ht3z : ∫ x in Ω, t3 x = 0 := by
    rw [ht3, integral_finsetSum _ fun i _ ↦ (T3 i).1.const_mul (d i)]
    simp [integral_const_mul, (T3 _).2]
  have hct1 : IntegrableOn (fun x ↦ c₀ * mp * t1 x) Ω := ht1i.const_mul _
  have hYeq : (fun x ↦ -(∑ i, g i x * vt i x) - c₀ * mp * t1 x + t3 x) =ᵐ[volume.restrict Ω]
      Y := by
    filter_upwards [hpt] with x hx
    linarith
  have hYi : IntegrableOn Y Ω := ((hRi.neg.sub hct1).add ht3i).congr hYeq
  have h1 := integral_congr_ae hpt
  rw [integral_neg] at h1
  have e1 := integral_sub (hYi.add hct1) ht3i
  have e2 := integral_add hYi hct1
  simp only [Pi.add_apply] at e1 e2
  rw [h1, e1, e2, integral_const_mul, ht1z, ht3z]
  simp [hY]

end Dockery.Internal.Linf
