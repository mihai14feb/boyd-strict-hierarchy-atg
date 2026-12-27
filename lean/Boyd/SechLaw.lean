/-
Copyright (c) 2026 the authors of boyd-strict-hierarchy-atg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Boyd.TorusJensen
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.PSeries

/-!
# The hyperbolic secant law

If `t` is uniform on `[0, 1]`, then `log |tan (π t)|` has density `1 / (π cosh x)`. We also expand
the positive moments of the hyperbolic secant into alternating series.
-/

@[expose] public section

namespace Boyd

open MeasureTheory Set

/-- The density `1 / (π cosh x)`. -/
noncomputable def sechDensity (x : ℝ) : ℝ := 1 / (Real.pi * Real.cosh x)

lemma sechDensity_pos (x : ℝ) : 0 < sechDensity x :=
  one_div_pos.mpr (mul_pos Real.pi_pos (Real.cosh_pos x))

lemma continuous_sechDensity : Continuous sechDensity :=
  continuous_const.div (continuous_const.mul Real.continuous_cosh)
    fun x => (mul_pos Real.pi_pos (Real.cosh_pos x)).ne'

/-- The hyperbolic secant probability law. -/
noncomputable def sechM : Measure ℝ := volume.withDensity fun x => ENNReal.ofReal (sechDensity x)

/-- The random variable `log |tan (π t)|`. -/
noncomputable def logTan (t : ℝ) : ℝ := Real.log |Real.tan (Real.pi * t)|

lemma measurable_logTan : Measurable logTan := by
  have : Measurable fun t : ℝ => Real.sin (Real.pi * t) / Real.cos (Real.pi * t) := by fun_prop
  have h : logTan = fun t => Real.log ‖Real.sin (Real.pi * t) / Real.cos (Real.pi * t)‖ := by
    funext t
    rw [logTan, Real.tan_eq_sin_div_cos, Real.norm_eq_abs]
  rw [h]
  exact Real.measurable_log.comp this.norm

private noncomputable def phi (x : ℝ) : ℝ := Real.arctan (Real.exp x) / Real.pi

private lemma hasDerivAt_phi (x : ℝ) : HasDerivAt phi (sechDensity x / 2) x := by
  have h := ((Real.hasDerivAt_exp x).arctan).div_const Real.pi
  have e : sechDensity x / 2 = 1 / (1 + Real.exp x ^ 2) * Real.exp x / Real.pi := by
    rw [sechDensity, Real.cosh_eq, Real.exp_neg]
    have := Real.exp_pos x
    field_simp
    ring
  rw [e]
  exact h

private lemma phi_injective : Function.Injective phi := by
  intro x y h
  have hp := Real.pi_ne_zero
  unfold phi at h
  exact Real.exp_injective (Real.arctan_injective ((div_left_inj' hp).mp h))

private lemma logTan_phi (x : ℝ) : logTan (phi x) = x := by
  rw [logTan, phi, mul_div_cancel₀ _ Real.pi_ne_zero, Real.tan_arctan, Real.abs_exp, Real.log_exp]

private lemma logTan_one_sub (t : ℝ) : logTan (1 - t) = logTan t := by
  rw [logTan, logTan, mul_sub, mul_one, Real.tan_pi_sub, abs_neg]

private lemma image_phi : phi '' univ = Ioo 0 (1 / 2) := by
  ext t
  have hp := Real.pi_pos
  constructor
  · rintro ⟨x, -, rfl⟩
    have h1 : 0 < Real.arctan (Real.exp x) := Real.arctan_pos.mpr (Real.exp_pos x)
    have h2 := Real.arctan_lt_pi_div_two (Real.exp x)
    refine ⟨div_pos h1 hp, ?_⟩
    rw [phi, div_lt_iff₀ hp]
    linarith
  · rintro ⟨h1, h2⟩
    have h3 : Real.pi * t < Real.pi / 2 := by nlinarith
    have h4 : 0 < Real.pi * t := mul_pos hp h1
    refine ⟨Real.log (Real.tan (Real.pi * t)), trivial, ?_⟩
    rw [phi, Real.exp_log (Real.tan_pos_of_pos_of_lt_pi_div_two h4 h3),
      Real.arctan_tan (by linarith) h3]
    field_simp

private lemma lintegral_half (g : ℝ → ENNReal) :
    ∫⁻ t in Ioo 0 (1 / 2), g (logTan t) =
      ∫⁻ x, ENNReal.ofReal (sechDensity x / 2) * g x := by
  rw [← image_phi, lintegral_image_eq_lintegral_abs_deriv_mul MeasurableSet.univ
    (fun x _ => (hasDerivAt_phi x).hasDerivWithinAt) phi_injective.injOn, setLIntegral_univ]
  simp_rw [logTan_phi, abs_of_pos (half_pos (sechDensity_pos _))]

private lemma lintegral_half' (g : ℝ → ENNReal) :
    ∫⁻ t in Ioo (1 / 2) 1, g (logTan t) =
      ∫⁻ x, ENNReal.ofReal (sechDensity x / 2) * g x := by
  have himage : (fun x => 1 - phi x) '' univ = Ioo (1 / 2) 1 := by
    ext t
    have h := Set.ext_iff.mp image_phi (1 - t)
    simp only [mem_image, mem_univ, true_and, mem_Ioo] at h ⊢
    constructor
    · rintro ⟨x, rfl⟩
      have := h.mp ⟨x, by ring⟩
      constructor <;> linarith [this.1, this.2]
    · rintro ⟨h1, h2⟩
      obtain ⟨x, hx⟩ := h.mpr ⟨by linarith, by linarith⟩
      exact ⟨x, by linarith⟩
  rw [← himage, lintegral_image_eq_lintegral_abs_deriv_mul MeasurableSet.univ
    (fun x _ => ((hasDerivAt_phi x).const_sub 1).hasDerivWithinAt)
    (fun x _ y _ h => phi_injective (sub_right_injective h)), setLIntegral_univ]
  simp_rw [logTan_one_sub, logTan_phi, abs_neg, abs_of_pos (half_pos (sechDensity_pos _))]

/-- **The hyperbolic secant law** of `log |tan (π t)|` for `t` uniform on `[0, 1]`. -/
theorem measurePreserving_logTan : MeasurePreserving logTan unitM sechM := by
  refine ⟨measurable_logTan, Measure.ext_of_lintegral _ fun g hg => ?_⟩
  rw [lintegral_map hg measurable_logTan, unitM,
    Measure.restrict_congr_set (Ioc_ae_eq_Icc (a := (0 : ℝ)) (b := 1)).symm,
    ← Ioc_union_Ioc_eq_Ioc (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (1 / 2 : ℝ) ≤ 1 by norm_num),
    lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl),
    Measure.restrict_congr_set (Ioo_ae_eq_Ioc (a := (0 : ℝ)) (b := 1 / 2)).symm,
    Measure.restrict_congr_set (Ioo_ae_eq_Ioc (a := (1 / 2 : ℝ)) (b := 1)).symm,
    lintegral_half, lintegral_half', sechM,
    lintegral_withDensity_eq_lintegral_mul _
      continuous_sechDensity.measurable.ennreal_ofReal hg]
  have hm : Measurable fun x => ENNReal.ofReal (sechDensity x / 2) * g x :=
    (continuous_sechDensity.measurable.div_const 2).ennreal_ofReal.mul hg
  rw [← lintegral_add_left hm]
  refine lintegral_congr fun x => ?_
  have hx := half_pos (sechDensity_pos x)
  rw [← add_mul, ← ENNReal.ofReal_add hx.le hx.le, add_halves]
  rfl

instance : IsProbabilityMeasure sechM := by
  rw [← measurePreserving_logTan.map_eq]
  exact (Measure.isProbabilityMeasure_map_iff measurable_logTan.aemeasurable).mpr inferInstance

lemma integral_sechM (g : ℝ → ℝ) : ∫ x, g x ∂sechM = ∫ x, sechDensity x * g x := by
  rw [sechM, integral_withDensity_eq_integral_toReal_smul
    continuous_sechDensity.measurable.ennreal_ofReal (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (sechDensity_pos _).le, smul_eq_mul]

/-! ## Moments of the hyperbolic secant -/

lemma integral_pow_mul_exp_neg (m : ℕ) {a : ℝ} (ha : 0 < a) :
    ∫ x in Ioi 0, x ^ m * Real.exp (-(a * x)) = m.factorial / a ^ (m + 1) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := m + 1) (r := a) (by positivity) ha
  rw [Real.Gamma_nat_eq_factorial] at h
  simp only [add_sub_cancel_right, Real.rpow_natCast] at h
  rw [h, show ((m : ℝ) + 1) = ((m + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast,
    one_div, inv_pow]
  field_simp

lemma integrableOn_pow_mul_exp_neg (m : ℕ) {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun x => x ^ m * Real.exp (-(a * x))) (Ioi 0) := by
  refine Integrable.of_integral_ne_zero ?_
  rw [integral_pow_mul_exp_neg m ha]
  positivity

lemma hasSum_sech {x : ℝ} (hx : 0 < x) :
    HasSum (fun k : ℕ => 2 * (-1) ^ k * Real.exp (-((2 * k + 1 : ℝ) * x))) (1 / Real.cosh x) := by
  have hr : ‖-Real.exp (-(2 * x))‖ < 1 := by
    rw [norm_neg, Real.norm_eq_abs, Real.abs_exp, Real.exp_lt_one_iff]
    linarith
  have h := (hasSum_geometric_of_norm_lt_one hr).mul_left (2 * Real.exp (-x))
  convert h using 1
  · funext k
    rw [neg_pow (Real.exp _), ← Real.exp_nat_mul,
      show -((2 * (k : ℝ) + 1) * x) = -x + k * -(2 * x) by ring, Real.exp_add]
    ring
  · have h1 : Real.exp (-(2 * x)) = Real.exp (-x) * Real.exp (-x) := by
      rw [← Real.exp_add]; ring_nf
    have h2 : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
    rw [sub_neg_eq_add, h1, Real.cosh_eq, ← div_eq_mul_inv, div_eq_div_iff (by positivity)
      (by positivity)]
    linear_combination (-1 : ℝ) * h2

/-- Expansion of `∫₀^∞ xᵐ / cosh x dx` for `m ≥ 1`. -/
theorem hasSum_integral_pow_div_cosh {m : ℕ} (hm : 1 ≤ m) :
    HasSum (fun k : ℕ => 2 * m.factorial * ((-1 : ℝ) ^ k / (2 * k + 1) ^ (m + 1)))
      (∫ x in Ioi 0, x ^ m / Real.cosh x) := by
  let F (k : ℕ) (x : ℝ) : ℝ := 2 * (-1) ^ k * (x ^ m * Real.exp (-((2 * k + 1 : ℝ) * x)))
  have ha (k : ℕ) : (0 : ℝ) < 2 * k + 1 := by positivity
  have hi (k : ℕ) : Integrable (F k) (volume.restrict (Ioi 0)) :=
    (integrableOn_pow_mul_exp_neg m (ha k)).const_mul _
  have hv (k : ℕ) : ∫ x in Ioi 0, F k x =
      2 * m.factorial * ((-1 : ℝ) ^ k / (2 * k + 1) ^ (m + 1)) := by
    simp only [F]
    rw [integral_const_mul, integral_pow_mul_exp_neg m (ha k)]
    ring
  have hn (k : ℕ) : ∫ x in Ioi 0, ‖F k x‖ = 2 * m.factorial * (1 / (2 * k + 1 : ℝ) ^ (m + 1)) := by
    have : ∀ x ∈ Ioi (0 : ℝ), ‖F k x‖ = 2 * (x ^ m * Real.exp (-((2 * k + 1 : ℝ) * x))) := by
      intro x hx
      have hx' : (0 : ℝ) < x := hx
      simp only [F, norm_mul, norm_pow, norm_neg, norm_one, one_pow, mul_one, Real.norm_eq_abs,
        Real.abs_exp, abs_of_pos hx', abs_two]
    rw [setIntegral_congr_fun measurableSet_Ioi this, integral_const_mul,
      integral_pow_mul_exp_neg m (ha k)]
    ring
  have hs : Summable fun k : ℕ => ∫ x in Ioi 0, ‖F k x‖ := by
    simp_rw [hn]
    refine Summable.mul_left _ ?_
    have h1 : Summable fun k : ℕ => 1 / ((k + 1 : ℕ) : ℝ) ^ (m + 1) :=
      (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by omega))
    refine h1.of_nonneg_of_le (fun k => by positivity) fun k => ?_
    refine one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) ?_ _)
    push_cast
    linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have h := hasSum_integral_of_summable_integral_norm hi hs
  simp_rw [hv] at h
  convert h using 1
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  have h2 := ((hasSum_sech hx).mul_left (x ^ m)).tsum_eq
  rw [div_eq_mul_one_div, ← h2]
  exact tsum_congr fun k => by simp only [F]; ring

end Boyd
