/-
Copyright (c) 2026 the authors of boyd-strict-hierarchy-atg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Boyd.SumLaw
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The law of a sum of two hyperbolic secant variables

`X₁ + X₂` has density `2 z / (π² sinh z)`. The convolution integral is computed with the identity
`tanh y - tanh (y - z) = sinh z / (cosh y cosh (y - z))`, whose primitive is
`log cosh y - log cosh (y - z)`.
-/

@[expose] public section

namespace Boyd

open MeasureTheory Set Filter Topology

/-- The density of `X₁ + X₂` (its value at `0` is irrelevant). -/
noncomputable def sech2Density (z : ℝ) : ℝ := 2 * z / (Real.pi ^ 2 * Real.sinh z)

lemma sech2Density_nonneg (z : ℝ) : 0 ≤ sech2Density z := by
  unfold sech2Density
  rcases le_or_gt 0 z with hz | hz
  · exact div_nonneg (by linarith) (mul_nonneg (by positivity) (Real.sinh_nonneg_iff.mpr hz))
  · exact div_nonneg_of_nonpos (by linarith)
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) (Real.sinh_neg_iff.mpr hz).le)

lemma log_cosh_eq (y : ℝ) :
    Real.log (Real.cosh y) = y + Real.log (1 + Real.exp (-2 * y)) - Real.log 2 := by
  have h : Real.cosh y = Real.exp y * (1 + Real.exp (-2 * y)) / 2 := by
    rw [Real.cosh_eq, mul_add, mul_one, ← Real.exp_add]
    ring_nf
  rw [h, Real.log_div (by positivity) two_ne_zero, Real.log_mul (by positivity) (by positivity),
    Real.log_exp]

lemma log_cosh_eq' (y : ℝ) :
    Real.log (Real.cosh y) = -y + Real.log (1 + Real.exp (2 * y)) - Real.log 2 := by
  rw [← Real.cosh_neg, log_cosh_eq]
  ring_nf

lemma tanh_sub_tanh (y z : ℝ) :
    Real.tanh y - Real.tanh (y - z) = Real.sinh z / (Real.cosh y * Real.cosh (y - z)) := by
  have h1 := (Real.cosh_pos y).ne'
  have h2 := (Real.cosh_pos (y - z)).ne'
  have hs : Real.sinh z =
      Real.sinh y * Real.cosh (y - z) - Real.cosh y * Real.sinh (y - z) := by
    rw [← Real.sinh_sub, sub_sub_cancel]
  rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh, hs, div_sub_div _ _ h1 h2]

lemma hasDerivAt_log_cosh (y : ℝ) :
    HasDerivAt (fun y => Real.log (Real.cosh y)) (Real.tanh y) y := by
  have h := (Real.hasDerivAt_cosh y).log (Real.cosh_pos y).ne'
  rwa [← Real.tanh_eq_sinh_div_cosh] at h

lemma tendsto_log_one_add_exp {c : ℝ} (hc : c < 0) (a : ℝ) :
    Tendsto (fun y => Real.log (1 + a * Real.exp (c * y))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun y => Real.exp (c * y)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hc)
  have h2 := ((tendsto_const_nhds (x := (1 : ℝ))).add (h1.const_mul a)).log (by norm_num)
  simpa using h2

lemma tendsto_log_one_add_exp' {c : ℝ} (hc : 0 < c) (a : ℝ) :
    Tendsto (fun y => Real.log (1 + a * Real.exp (c * y))) atBot (𝓝 0) := by
  have h1 : Tendsto (fun y => Real.exp (c * y)) atBot (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hc)
  have h2 := ((tendsto_const_nhds (x := (1 : ℝ))).add (h1.const_mul a)).log (by norm_num)
  simpa using h2

lemma integrable_sechDensity : Integrable sechDensity := by
  simpa using integrable_abs_pow_mul_sechDensity 0

lemma sechDensity_le (x : ℝ) : sechDensity x ≤ Real.pi⁻¹ := by
  rw [sechDensity, one_div]
  refine inv_anti₀ Real.pi_pos ?_
  nlinarith [Real.one_le_cosh x, Real.pi_pos]

lemma integrable_sechDensity_mul (z : ℝ) :
    Integrable (fun y => sechDensity y * sechDensity (z - y)) := by
  refine (integrable_sechDensity.mul_const Real.pi⁻¹).mono' ?_ (.of_forall fun y => ?_)
  · exact (continuous_sechDensity.mul (continuous_sechDensity.comp
      (continuous_const.sub continuous_id))).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (mul_nonneg (sechDensity_pos _).le (sechDensity_pos _).le)]
    exact mul_le_mul_of_nonneg_left (sechDensity_le _) (sechDensity_pos _).le

/-- **The convolution identity**: `∫ ρ(y) ρ(z - y) dy = 2 z / (π² sinh z)` for `z ≠ 0`. -/
theorem integral_sechDensity_conv {z : ℝ} (hz : z ≠ 0) :
    ∫ y, sechDensity y * sechDensity (z - y) = sech2Density z := by
  have hs : Real.sinh z ≠ 0 := fun h => hz (Real.sinh_eq_zero.mp h)
  have hp := Real.pi_ne_zero
  set F : ℝ → ℝ := fun y => Real.log (Real.cosh y) - Real.log (Real.cosh (y - z))
  have hF : ∀ y, HasDerivAt F (Real.tanh y - Real.tanh (y - z)) y := fun y => by
    have h2 := (hasDerivAt_log_cosh (y - z)).comp y ((hasDerivAt_id' y).sub_const z)
    have h3 := (hasDerivAt_log_cosh y).sub h2
    rw [mul_one] at h3
    exact h3
  have hint : Integrable fun y => Real.tanh y - Real.tanh (y - z) := by
    refine ((integrable_sechDensity_mul z).const_mul (Real.pi ^ 2 * Real.sinh z)).congr
      (.of_forall fun y => ?_)
    dsimp only
    rw [tanh_sub_tanh, sechDensity, sechDensity, show z - y = -(y - z) by ring, Real.cosh_neg]
    have h1 := (Real.cosh_pos y).ne'
    have h2 := (Real.cosh_pos (y - z)).ne'
    field_simp
  have htop : Tendsto F atTop (𝓝 z) := by
    have e : F = fun y => z + Real.log (1 + 1 * Real.exp (-2 * y)) -
        Real.log (1 + Real.exp (2 * z) * Real.exp (-2 * y)) := by
      funext y
      have hx : Real.exp (2 * z) * Real.exp (-2 * y) = Real.exp (-2 * (y - z)) := by
        rw [← Real.exp_add]
        ring_nf
      simp only [F]
      rw [log_cosh_eq, log_cosh_eq, one_mul, hx]
      ring
    rw [e]
    simpa using ((tendsto_const_nhds (x := z)).add (tendsto_log_one_add_exp (c := -2) (by norm_num) 1)).sub
      (tendsto_log_one_add_exp (c := -2) (by norm_num) (Real.exp (2 * z)))
  have hbot : Tendsto F atBot (𝓝 (-z)) := by
    have e : F = fun y => -z + Real.log (1 + 1 * Real.exp (2 * y)) -
        Real.log (1 + Real.exp (-2 * z) * Real.exp (2 * y)) := by
      funext y
      have hx : Real.exp (-2 * z) * Real.exp (2 * y) = Real.exp (2 * (y - z)) := by
        rw [← Real.exp_add]
        ring_nf
      simp only [F]
      rw [log_cosh_eq', log_cosh_eq', one_mul, hx]
      ring
    rw [e]
    simpa using ((tendsto_const_nhds (x := -z)).add (tendsto_log_one_add_exp' (c := 2) (by norm_num) 1)).sub
      (tendsto_log_one_add_exp' (c := 2) (by norm_num) (Real.exp (-2 * z)))
  have hI := integral_of_hasDerivAt_of_tendsto hF hint hbot htop
  have e2 : (fun y => sechDensity y * sechDensity (z - y)) =
      fun y => (Real.pi ^ 2 * Real.sinh z)⁻¹ * (Real.tanh y - Real.tanh (y - z)) := by
    funext y
    rw [tanh_sub_tanh, sechDensity, sechDensity, show z - y = -(y - z) by ring, Real.cosh_neg]
    have h1 := (Real.cosh_pos y).ne'
    have h2 := (Real.cosh_pos (y - z)).ne'
    field_simp
  rw [e2, integral_const_mul, hI, sech2Density]
  field_simp
  ring

/-- **The law of `X₁ + X₂`.** -/
theorem sumLaw_two :
    sumLaw 2 = volume.withDensity (fun z => ENNReal.ofReal (sech2Density z)) := by
  have hρ : Measurable fun x => ENNReal.ofReal (sechDensity x) :=
    continuous_sechDensity.measurable.ennreal_ofReal
  have hg : Measurable fun z => ENNReal.ofReal (sech2Density z) := by
    unfold sech2Density
    fun_prop
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [lintegral_withDensity_eq_lintegral_mul _ hg hf, sumLaw,
    lintegral_map hf (measurable_sum_coord 2), sechPi]
  simp only [Pi.mul_apply]
  have hp := measurePreserving_finTwoArrow sechM
  have e1 : ∫⁻ x, f (∑ j, x j) ∂Measure.pi (fun _ : Fin 2 => sechM) =
      ∫⁻ p, f (p.1 + p.2) ∂(sechM.prod sechM) := by
    rw [← hp.lintegral_comp_emb MeasurableEquiv.finTwoArrow.measurableEmbedding]
    congr 1
    funext x
    simp only [Fin.sum_univ_two]
    rfl
  rw [e1, lintegral_prod (fun p : ℝ × ℝ => f (p.1 + p.2)) (hf.comp measurable_add).aemeasurable]
  dsimp only
  have e2 : ∀ a : ℝ, ∫⁻ b, f (a + b) ∂sechM =
      ∫⁻ z, ENNReal.ofReal (sechDensity (z - a)) * f z := fun a => by
    have hfa : Measurable fun b => f (a + b) := hf.comp (measurable_const_add a)
    rw [sechM, lintegral_withDensity_eq_lintegral_mul _ hρ hfa]
    have := lintegral_add_left_eq_self
      (μ := (volume : Measure ℝ)) (fun z => ENNReal.ofReal (sechDensity (z - a)) * f z) a
    simpa using this
  simp_rw [e2]
  have hm : Measurable fun a => ∫⁻ z, ENNReal.ofReal (sechDensity (z - a)) * f z :=
    Measurable.lintegral_prod_right'
      (f := fun p : ℝ × ℝ => ENNReal.ofReal (sechDensity (p.2 - p.1)) * f p.2)
      ((hρ.comp (measurable_snd.sub measurable_fst)).mul (hf.comp measurable_snd))
  rw [sechM, lintegral_withDensity_eq_lintegral_mul _ hρ hm]
  simp only [Pi.mul_apply]
  have e3 : ∀ a, ENNReal.ofReal (sechDensity a) *
      ∫⁻ z, ENNReal.ofReal (sechDensity (z - a)) * f z =
      ∫⁻ z, ENNReal.ofReal (sechDensity a) * (ENNReal.ofReal (sechDensity (z - a)) * f z) :=
    fun a => (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
  simp_rw [e3]
  rw [lintegral_lintegral_swap ((hρ.comp measurable_fst).mul
    ((hρ.comp (measurable_snd.sub measurable_fst)).mul (hf.comp measurable_snd))).aemeasurable]
  refine lintegral_congr_ae ?_
  have hne : ∀ᵐ z ∂(volume : Measure ℝ), z ≠ 0 := by
    rw [ae_iff]
    simp
  filter_upwards [hne] with z hz
  have e4 : (fun a => ENNReal.ofReal (sechDensity a) *
      (ENNReal.ofReal (sechDensity (z - a)) * f z)) =
      fun a => ENNReal.ofReal (sechDensity a * sechDensity (z - a)) * f z := by
    funext a
    rw [ENNReal.ofReal_mul (sechDensity_pos a).le, mul_assoc]
  have hm2 : Measurable fun a => ENNReal.ofReal (sechDensity a * sechDensity (z - a)) :=
    (continuous_sechDensity.mul (continuous_sechDensity.comp
      (continuous_const.sub continuous_id))).measurable.ennreal_ofReal
  rw [e4, lintegral_mul_const _ hm2,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_sechDensity_mul z)
      (.of_forall fun a => mul_nonneg (sechDensity_pos _).le (sechDensity_pos _).le),
    integral_sechDensity_conv hz]

end Boyd
