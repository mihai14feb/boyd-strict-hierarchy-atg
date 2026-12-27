/-
Copyright (c) 2026 the authors of boyd-strict-hierarchy-atg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Boyd.SechLaw
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Characteristic function and moments of the hyperbolic secant law

The characteristic function of the law `1 / (π cosh x)` is `1 / cosh (π t / 2)`. We obtain it
from Euler's Beta integral and the reflection formula for the Gamma function, after the logistic
change of variables `y = 1 / (1 + e^{-2x})`. All moments of the law are finite.
-/

@[expose] public section

namespace Boyd

open MeasureTheory Set

/-! ## Moments -/

lemma abs_pow_le_cosh (x : ℝ) (k : ℕ) : |x| ^ k ≤ 2 * k.factorial * Real.cosh x := by
  have h1 := Real.pow_div_factorial_le_exp _ (abs_nonneg x) k
  have h2 : Real.exp |x| ≤ 2 * Real.cosh x := by
    rw [← Real.cosh_abs, Real.cosh_eq]
    linarith [Real.exp_pos (-|x|)]
  have hf : (0 : ℝ) < k.factorial := by positivity
  rw [div_le_iff₀ hf] at h1
  nlinarith

lemma abs_pow_mul_sechDensity_le (x : ℝ) (k : ℕ) :
    |x| ^ k * sechDensity x ≤
      (2 * k.factorial + 2 * (k + 2).factorial) / Real.pi * (1 + x ^ 2)⁻¹ := by
  have hc := Real.cosh_pos x
  have hp := Real.pi_pos
  have key : |x| ^ k * (1 + x ^ 2) ≤
      (2 * k.factorial + 2 * (k + 2).factorial) * Real.cosh x := by
    have e : |x| ^ k * (1 + x ^ 2) = |x| ^ k + |x| ^ (k + 2) := by
      rw [pow_add, sq_abs]
      ring
    rw [e]
    linarith [abs_pow_le_cosh x k, abs_pow_le_cosh x (k + 2)]
  have h1x : 0 < 1 + x ^ 2 := by positivity
  have e1 : |x| ^ k * sechDensity x = |x| ^ k / (Real.pi * Real.cosh x) := by
    rw [sechDensity]
    ring
  have e2 : (2 * k.factorial + 2 * (k + 2).factorial) / Real.pi * (1 + x ^ 2)⁻¹ =
      (2 * k.factorial + 2 * (k + 2).factorial : ℝ) / (Real.pi * (1 + x ^ 2)) := by
    field_simp
  rw [e1, e2, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left key hp.le]

lemma integrable_abs_pow_mul_sechDensity (k : ℕ) :
    Integrable (fun x => |x| ^ k * sechDensity x) := by
  set C : ℝ := (2 * k.factorial + 2 * (k + 2).factorial) / Real.pi
  refine Integrable.mono' (g := fun x => C * (1 + x ^ 2)⁻¹)
    (integrable_inv_one_add_sq.const_mul C) ?_ ?_
  · exact ((continuous_abs.pow k).mul continuous_sechDensity).aestronglyMeasurable
  · refine .of_forall fun x => ?_
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (abs_nonneg x) k) (sechDensity_pos x).le)]
    exact abs_pow_mul_sechDensity_le x k

lemma integrable_sechM_iff {g : ℝ → ℝ} :
    Integrable g sechM ↔ Integrable (fun x => g x * sechDensity x) := by
  rw [sechM, integrable_withDensity_iff continuous_sechDensity.measurable.ennreal_ofReal
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (sechDensity_pos _).le]

/-- All moments of the hyperbolic secant law are finite. -/
lemma memLp_sechM (k : ℕ) : MemLp id k sechM := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [Nat.cast_zero]
    exact memLp_zero_iff_aestronglyMeasurable.mpr (aestronglyMeasurable_id (μ := sechM))
  · refine (integrable_norm_rpow_iff aestronglyMeasurable_id (by exact_mod_cast hk.ne')
      (by simp)).mp ?_
    rw [integrable_sechM_iff]
    refine (integrable_abs_pow_mul_sechDensity k).congr (.of_forall fun x => ?_)
    simp [Real.norm_eq_abs]

/-! ## The logistic change of variables -/

/-- The logistic map `x ↦ 1 / (1 + e^{-2x})`. -/
noncomputable def logistic (x : ℝ) : ℝ := (1 + Real.exp (-2 * x))⁻¹

/-- Its derivative. -/
noncomputable def logistic' (x : ℝ) : ℝ :=
  2 * Real.exp (-2 * x) / (1 + Real.exp (-2 * x)) ^ 2

lemma logistic_pos (x : ℝ) : 0 < logistic x := by
  unfold logistic
  positivity

lemma hasDerivAt_logistic (x : ℝ) : HasDerivAt logistic (logistic' x) x := by
  have h0 : HasDerivAt (fun x : ℝ => -2 * x) (-2) x := by
    simpa using (hasDerivAt_id' x).const_mul (-2 : ℝ)
  have h1 : HasDerivAt (fun x => 1 + Real.exp (-2 * x)) (Real.exp (-2 * x) * -2) x :=
    h0.exp.const_add 1
  have h2 := h1.inv (by positivity)
  have e : logistic' x = -(Real.exp (-2 * x) * -2) / (1 + Real.exp (-2 * x)) ^ 2 := by
    unfold logistic'
    ring
  rw [e]
  exact h2

lemma logistic_strictMono : StrictMono logistic := by
  intro a b hab
  unfold logistic
  have : Real.exp (-2 * b) < Real.exp (-2 * a) := Real.exp_lt_exp.mpr (by linarith)
  exact (inv_lt_inv₀ (by positivity) (by positivity)).mpr (by linarith)

lemma logistic_image : logistic '' univ = Ioo 0 1 := by
  ext y
  simp only [mem_image, mem_univ, true_and, mem_Ioo]
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨logistic_pos x, ?_⟩
    unfold logistic
    exact inv_lt_one_of_one_lt₀ (by linarith [Real.exp_pos (-2 * x)])
  · rintro ⟨h0, h1⟩
    refine ⟨-(Real.log ((1 - y) / y)) / 2, ?_⟩
    unfold logistic
    rw [show -2 * (-(Real.log ((1 - y) / y)) / 2) = Real.log ((1 - y) / y) by ring,
      Real.exp_log (div_pos (by linarith) h0), one_add_div h0.ne', add_sub_cancel, one_div,
      inv_inv]

/-- The exponent `s = (1 + i t) / 2`. -/
noncomputable def sOf (t : ℝ) : ℂ := (1 + t * Complex.I) / 2

lemma beta_integrand_logistic (t x : ℝ) :
    |logistic' x| • ((logistic x : ℂ) ^ (sOf t - 1) * (1 - (logistic x : ℂ)) ^ ((1 - sOf t) - 1)) =
      Complex.exp (t * x * Complex.I) / Real.cosh x := by
  set e := Real.exp (-2 * x) with he_def
  have he : 0 < e := Real.exp_pos _
  have h1e : 0 < 1 + e := by linarith
  have hl : logistic x = (1 + e)⁻¹ := rfl
  have hr : 1 - logistic x = e / (1 + e) := by
    rw [hl]
    field_simp
    ring
  have hr' : (1 - (logistic x : ℂ)) = ((e / (1 + e) : ℝ) : ℂ) := by
    rw [← hr]
    push_cast
    ring
  have hA : (logistic x : ℂ) ^ (sOf t - 1) =
      Complex.exp (((-Real.log (1 + e) : ℝ) : ℂ) * (sOf t - 1)) := by
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (logistic_pos x).ne'),
      ← Complex.ofReal_log (logistic_pos x).le, hl, Real.log_inv]
  have hB : (1 - (logistic x : ℂ)) ^ ((1 - sOf t) - 1) =
      Complex.exp (((-2 * x - Real.log (1 + e) : ℝ) : ℂ) * ((1 - sOf t) - 1)) := by
    rw [hr', Complex.cpow_def_of_ne_zero (by exact_mod_cast (div_pos he h1e).ne'),
      ← Complex.ofReal_log (div_pos he h1e).le, Real.log_div he.ne' h1e.ne', he_def,
      Real.log_exp]
  have hE : Complex.exp (((-Real.log (1 + e) : ℝ) : ℂ) * (sOf t - 1)) *
      Complex.exp (((-2 * x - Real.log (1 + e) : ℝ) : ℂ) * ((1 - sOf t) - 1)) =
      (((1 + e) * Real.exp x : ℝ) : ℂ) * Complex.exp (t * x * Complex.I) := by
    rw [← Complex.exp_add]
    have : ((-Real.log (1 + e) : ℝ) : ℂ) * (sOf t - 1) +
        ((-2 * x - Real.log (1 + e) : ℝ) : ℂ) * ((1 - sOf t) - 1) =
        (Real.log (1 + e) : ℂ) + (x : ℂ) + t * x * Complex.I := by
      simp only [sOf]
      push_cast
      ring
    rw [this, Complex.exp_add, Complex.exp_add, ← Complex.ofReal_exp, ← Complex.ofReal_exp,
      Real.exp_log h1e]
    push_cast
    ring
  have hd : |logistic' x| = 2 * e / (1 + e) ^ 2 := by
    rw [abs_of_pos (by unfold logistic'; positivity)]
    rfl
  have hreal : 2 * e / (1 + e) ^ 2 * ((1 + e) * Real.exp x) = (Real.cosh x)⁻¹ := by
    have hb : e = Real.exp (-x) ^ 2 := by
      rw [he_def, ← Real.exp_nat_mul]
      ring_nf
    have hab : Real.exp x * Real.exp (-x) = 1 := by
      rw [← Real.exp_add]
      simp
    rw [Real.cosh_eq, hb]
    have hx1 := Real.exp_pos x
    have hx2 := Real.exp_pos (-x)
    field_simp
    linear_combination (Real.exp x * Real.exp (-x) + 1 + Real.exp (-x) ^ 2) * hab
  rw [hA, hB, hE, hd, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, hreal]
  push_cast
  ring

theorem betaIntegral_sOf (t : ℝ) :
    Complex.betaIntegral (sOf t) (1 - sOf t) =
      (Real.pi : ℂ) / (Real.cosh (Real.pi * t / 2) : ℂ) := by
  have hs1 : 0 < (sOf t).re := by simp [sOf]
  have hs2 : 0 < (1 - sOf t).re := by
    simp [sOf]
    norm_num
  have h := Complex.Gamma_mul_Gamma_eq_betaIntegral hs1 hs2
  rw [add_sub_cancel, Complex.Gamma_one, one_mul, Complex.Gamma_mul_Gamma_one_sub] at h
  rw [← h]
  have hsin : Complex.sin (Real.pi * sOf t) = Real.cosh (Real.pi * t / 2) := by
    rw [show (Real.pi : ℂ) * sOf t = ((Real.pi * t / 2 : ℝ) : ℂ) * Complex.I + Real.pi / 2 by
        simp only [sOf]
        push_cast
        ring,
      Complex.sin_add_pi_div_two, Complex.cos_mul_I, Complex.ofReal_cosh]
  rw [hsin]

/-- `∫ e^{i t x} / cosh x dx = π / cosh (π t / 2)`. -/
theorem integral_exp_div_cosh (t : ℝ) :
    ∫ x : ℝ, Complex.exp (t * x * Complex.I) / (Real.cosh x : ℂ) =
      (Real.pi : ℂ) / (Real.cosh (Real.pi * t / 2) : ℂ) := by
  rw [← betaIntegral_sOf, Complex.betaIntegral, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo, ← logistic_image,
    integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
      (fun x _ => (hasDerivAt_logistic x).hasDerivWithinAt) logistic_strictMono.injective.injOn,
    setIntegral_univ]
  exact integral_congr_ae (.of_forall fun x => (beta_integrand_logistic t x).symm)

/-- **Characteristic function of the hyperbolic secant law.** -/
theorem charFun_sechM (t : ℝ) :
    charFun sechM t = ((Real.cosh (Real.pi * t / 2))⁻¹ : ℝ) := by
  rw [charFun_apply_real, sechM, integral_withDensity_eq_integral_toReal_smul
    continuous_sechDensity.measurable.ennreal_ofReal (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (sechDensity_pos _).le]
  have e (x : ℝ) : sechDensity x • Complex.exp (t * x * Complex.I) =
      (Real.pi : ℂ)⁻¹ * (Complex.exp (t * x * Complex.I) / Real.cosh x) := by
    rw [sechDensity, Complex.real_smul]
    push_cast
    field_simp
  simp_rw [e]
  rw [integral_const_mul, integral_exp_div_cosh]
  have hc : (Real.cosh (Real.pi * t / 2) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.cosh_pos _).ne'
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  field_simp

end Boyd
