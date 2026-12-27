/-
Copyright (c) 2026 the authors of boyd-strict-hierarchy-atg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Boyd.SechFourier
public import Boyd.Witness
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
public import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# The law of a sum of independent hyperbolic secant variables

`sumLaw n` is the law of `X₁ + ⋯ + X_n` for independent `X_j` with density `1 / (π cosh x)`.
Its characteristic function is `sech (π t / 2) ^ n`. Differentiating twice gives the recursion
`sumLaw (n + 2) = ((n² + 4 x² / π²) / (n (n + 1))) • sumLaw n` for `n ≥ 1`, and hence a recursion
for the moments `∫ max 0 x * x ^ (2 i)`.
-/

@[expose] public section

namespace Boyd

open MeasureTheory Set ProbabilityTheory MvPolynomial

instance (n : ℕ) : IsProbabilityMeasure (sechPi n) := by
  unfold sechPi
  infer_instance

/-- The law of `X₁ + ⋯ + X_n`. -/
noncomputable def sumLaw (n : ℕ) : Measure ℝ := (sechPi n).map (fun x => ∑ j, x j)

lemma measurable_sum_coord (n : ℕ) : Measurable (fun x : Fin n → ℝ => ∑ j, x j) := by
  fun_prop

instance (n : ℕ) : IsProbabilityMeasure (sumLaw n) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_sum_coord n).aemeasurable).mpr inferInstance

theorem logMahlerMeasure_witness_eq_sumLaw (n : ℕ) :
    logMahlerMeasure (witness ℂ n) = ∫ x, max 0 x ∂sumLaw n := by
  rw [logMahlerMeasure_witness, sumLaw, integral_map (measurable_sum_coord n).aemeasurable
    (by fun_prop : Continuous fun x : ℝ => max 0 x).aestronglyMeasurable]

lemma sumLaw_one : sumLaw 1 = sechM := by
  rw [sumLaw, sechPi]
  have h := measurePreserving_eval (fun _ : Fin 1 => sechM) 0
  have e : (fun x : Fin 1 → ℝ => ∑ j, x j) = Function.eval 0 := by
    funext x
    simp
  rw [e, h.map_eq]

/-! ## Moments -/

lemma memLp_coord (n : ℕ) (j : Fin n) (k : ℕ) :
    MemLp (fun x : Fin n → ℝ => x j) k (sechPi n) := by
  have h := measurePreserving_eval (fun _ : Fin n => sechM) j
  have h2 : MemLp id k ((sechPi n).map (Function.eval j)) := by
    rw [sechPi, h.map_eq]
    exact memLp_sechM k
  exact (memLp_map_measure_iff aestronglyMeasurable_id h.measurable.aemeasurable).mp h2

lemma memLp_sumLaw (n k : ℕ) : MemLp id k (sumLaw n) := by
  rw [sumLaw, memLp_map_measure_iff aestronglyMeasurable_id (measurable_sum_coord n).aemeasurable]
  exact memLp_finsetSum Finset.univ fun j _ => memLp_coord n j k

lemma integrable_norm_pow_sumLaw (n k : ℕ) : Integrable (fun x : ℝ => ‖x‖ ^ k) (sumLaw n) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · exact (memLp_sumLaw n k).integrable_norm_pow hk.ne'

/-! ## The characteristic function and its second derivative -/

/-- `sech (π t / 2)`. -/
noncomputable def sechT (t : ℝ) : ℝ := (Real.cosh (Real.pi * t / 2))⁻¹

/-- `tanh (π t / 2)`. -/
noncomputable def tanhT (t : ℝ) : ℝ := Real.tanh (Real.pi * t / 2)

theorem charFun_sumLaw (n : ℕ) (t : ℝ) : charFun (sumLaw n) t = ((sechT t ^ n : ℝ) : ℂ) := by
  rw [sumLaw, sechPi, charFun_map_sum_pi_eq_prod, Finset.prod_apply]
  simp [charFun_sechM, sechT]

lemma sechT_sq_add_tanhT_sq (t : ℝ) : sechT t ^ 2 + tanhT t ^ 2 = 1 := by
  rw [sechT, tanhT, Real.tanh_eq_sinh_div_cosh]
  have hc := (Real.cosh_pos (Real.pi * t / 2)).ne'
  field_simp
  linarith [Real.cosh_sq (Real.pi * t / 2)]

lemma hasDerivAt_arg (t : ℝ) : HasDerivAt (fun t : ℝ => Real.pi * t / 2) (Real.pi / 2) t := by
  simpa using ((hasDerivAt_id' t).const_mul Real.pi).div_const 2

lemma hasDerivAt_sechT (t : ℝ) :
    HasDerivAt sechT (-(Real.pi / 2) * sechT t * tanhT t) t := by
  have h := ((hasDerivAt_arg t).cosh).inv (Real.cosh_pos _).ne'
  refine h.congr_deriv ?_
  rw [sechT, tanhT, Real.tanh_eq_sinh_div_cosh]
  have hc := (Real.cosh_pos (Real.pi * t / 2)).ne'
  field_simp

lemma hasDerivAt_tanhT (t : ℝ) : HasDerivAt tanhT (Real.pi / 2 * sechT t ^ 2) t := by
  have e : tanhT = fun t => Real.sinh (Real.pi * t / 2) * sechT t := by
    funext t
    rw [tanhT, sechT, Real.tanh_eq_sinh_div_cosh, div_eq_mul_inv]
  have h := ((hasDerivAt_arg t).sinh).mul (hasDerivAt_sechT t)
  rw [e]
  refine h.congr_deriv ?_
  have hT := sechT_sq_add_tanhT_sq t
  have hs : Real.sinh (Real.pi * t / 2) * sechT t = tanhT t := by
    rw [e]
  have hc : Real.cosh (Real.pi * t / 2) * sechT t = 1 := by
    rw [sechT]
    exact mul_inv_cancel₀ (Real.cosh_pos _).ne'
  linear_combination (Real.pi / 2) * hc - (Real.pi / 2) * tanhT t * hs - (Real.pi / 2) * hT

lemma hasDerivAt_sechT_pow (n : ℕ) (t : ℝ) :
    HasDerivAt (fun t => sechT t ^ n) (-(n * (Real.pi / 2)) * sechT t ^ n * tanhT t) t := by
  induction n with
  | zero => simpa using hasDerivAt_const t (1 : ℝ)
  | succ n ih =>
    have h := ih.mul (hasDerivAt_sechT t)
    have e : (fun t => sechT t ^ (n + 1)) = fun t => sechT t ^ n * sechT t := by
      funext t
      ring
    rw [e]
    refine h.congr_deriv ?_
    push_cast
    ring

lemma hasDerivAt_sechT_pow_deriv (n : ℕ) (t : ℝ) :
    HasDerivAt (fun t => -(n * (Real.pi / 2)) * sechT t ^ n * tanhT t)
      ((Real.pi / 2) ^ 2 * (n ^ 2 * sechT t ^ n - n * (n + 1) * sechT t ^ (n + 2))) t := by
  have h := ((hasDerivAt_sechT_pow n t).const_mul (-(n * (Real.pi / 2)))).mul (hasDerivAt_tanhT t)
  refine h.congr_deriv ?_
  linear_combination ((n : ℝ) ^ 2 * (Real.pi / 2) ^ 2 * sechT t ^ n) * sechT_sq_add_tanhT_sq t

lemma iteratedDeriv_two_charFun_sumLaw (n : ℕ) (t : ℝ) :
    iteratedDeriv 2 (charFun (sumLaw n)) t =
      (((Real.pi / 2) ^ 2 * (n ^ 2 * sechT t ^ n - n * (n + 1) * sechT t ^ (n + 2)) : ℝ) : ℂ) := by
  have hf : charFun (sumLaw n) = fun t => ((sechT t ^ n : ℝ) : ℂ) := funext (charFun_sumLaw n)
  have hd : deriv (fun t => ((sechT t ^ n : ℝ) : ℂ)) =
      fun t => ((-(n * (Real.pi / 2)) * sechT t ^ n * tanhT t : ℝ) : ℂ) :=
    funext fun t => (hasDerivAt_sechT_pow n t).ofReal_comp.deriv
  rw [hf, iteratedDeriv_succ, iteratedDeriv_one, hd]
  exact (hasDerivAt_sechT_pow_deriv n t).ofReal_comp.deriv

/-! ## The recursion -/

/-- The density of `sumLaw (n + 2)` with respect to `sumLaw n`. -/
noncomputable def recW (n : ℕ) (x : ℝ) : ℝ := (n ^ 2 + 4 * x ^ 2 / Real.pi ^ 2) / (n * (n + 1))

lemma recW_nonneg (n : ℕ) (x : ℝ) : 0 ≤ recW n x := by
  unfold recW
  positivity

lemma measurable_recW (n : ℕ) : Measurable fun x => ENNReal.ofReal (recW n x) := by
  unfold recW
  fun_prop

lemma integrable_recW (n : ℕ) : Integrable (recW n) (sumLaw n) := by
  have h2 := integrable_norm_pow_sumLaw n 2
  refine (((integrable_const ((n : ℝ) ^ 2)).add ((h2.const_mul 4).div_const (Real.pi ^ 2))).div_const
    ((n : ℝ) * (n + 1))).congr (.of_forall fun x => ?_)
  simp [recW, Real.norm_eq_abs, sq_abs]

/-- **The recursion for the laws**, from the second derivative of `sech (π t / 2) ^ n`. -/
theorem sumLaw_add_two {n : ℕ} (hn : 1 ≤ n) :
    sumLaw (n + 2) = (sumLaw n).withDensity (fun x => ENNReal.ofReal (recW n x)) := by
  have : IsFiniteMeasure ((sumLaw n).withDensity fun x => ENNReal.ofReal (recW n x)) :=
    isFiniteMeasure_withDensity_ofReal (integrable_recW n).hasFiniteIntegral
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [charFun_sumLaw, charFun_apply_real, integral_withDensity_eq_integral_toReal_smul
    (measurable_recW n) (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (recW_nonneg n _)]
  have hI0 : Integrable (fun x : ℝ => Complex.exp (t * x * Complex.I)) (sumLaw n) :=
    (integrable_const (1 : ℝ)).mono (by fun_prop) (by simp [Complex.norm_exp])
  have hI2 : Integrable (fun x : ℝ => (x : ℂ) ^ 2 * Complex.exp (t * x * Complex.I))
      (sumLaw n) :=
    (integrable_norm_pow_sumLaw n 2).mono (by fun_prop) (by simp [Complex.norm_exp])
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hn1 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast (show n + 1 ≠ 0 by omega)
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have e : (fun x : ℝ => recW n x • Complex.exp (t * x * Complex.I)) = fun x : ℝ =>
      ((n : ℂ) ^ 2 / (n * (n + 1))) * Complex.exp (t * x * Complex.I) +
        (4 / ((Real.pi : ℂ) ^ 2 * (n * (n + 1)))) * ((x : ℂ) ^ 2 * Complex.exp (t * x * Complex.I)) := by
    funext x
    rw [recW, Complex.real_smul]
    push_cast
    field_simp
  have h0 : ∫ x, Complex.exp (t * x * Complex.I) ∂sumLaw n = ((sechT t ^ n : ℝ) : ℂ) := by
    rw [← charFun_apply_real, charFun_sumLaw]
  have h2 : ∫ x, (x : ℂ) ^ 2 * Complex.exp (t * x * Complex.I) ∂sumLaw n =
      -iteratedDeriv 2 (charFun (sumLaw n)) t := by
    rw [iteratedDeriv_charFun (n := 2) (memLp_sumLaw n 2), Complex.I_sq]
    ring
  rw [e, integral_add (hI0.const_mul _) (hI2.const_mul _), integral_const_mul, integral_const_mul,
    h0, h2, iteratedDeriv_two_charFun_sumLaw]
  push_cast
  field_simp
  ring

theorem integral_sumLaw_add_two {n : ℕ} (hn : 1 ≤ n) (f : ℝ → ℝ) :
    ∫ x, f x ∂sumLaw (n + 2) = ∫ x, recW n x * f x ∂sumLaw n := by
  rw [sumLaw_add_two hn, integral_withDensity_eq_integral_toReal_smul (measurable_recW n)
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (recW_nonneg n _), smul_eq_mul]

/-! ## Positive moments -/

/-- `∫ max 0 x * x ^ (2 i)` under `sumLaw n`. -/
noncomputable def posMoment (n i : ℕ) : ℝ := ∫ x, max 0 x * x ^ (2 * i) ∂sumLaw n

lemma integrable_posPow (n i : ℕ) :
    Integrable (fun x : ℝ => max 0 x * x ^ (2 * i)) (sumLaw n) := by
  refine (integrable_norm_pow_sumLaw n (2 * i + 1)).mono (by fun_prop) (.of_forall fun x => ?_)
  rw [norm_mul, norm_pow, Real.norm_of_nonneg (le_max_left 0 x), norm_pow, norm_norm, pow_succ,
    mul_comm (max 0 x)]
  gcongr
  exact max_le (norm_nonneg x) (Real.le_norm_self x)

theorem posMoment_add_two {n : ℕ} (hn : 1 ≤ n) (i : ℕ) :
    posMoment (n + 2) i =
      (n ^ 2 * posMoment n i + 4 / Real.pi ^ 2 * posMoment n (i + 1)) / (n * (n + 1)) := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hp := Real.pi_ne_zero
  have e : (fun x : ℝ => recW n x * (max 0 x * x ^ (2 * i))) = fun x =>
      ((n : ℝ) ^ 2 / (n * (n + 1))) * (max 0 x * x ^ (2 * i)) +
        (4 / (Real.pi ^ 2 * (n * (n + 1)))) * (max 0 x * x ^ (2 * (i + 1))) := by
    funext x
    rw [recW]
    field_simp
    ring
  rw [posMoment, integral_sumLaw_add_two hn, e,
    integral_add ((integrable_posPow n i).const_mul _) ((integrable_posPow n (i + 1)).const_mul _),
    integral_const_mul, integral_const_mul, ← posMoment, ← posMoment]
  field_simp

theorem logMahlerMeasure_witness_eq_posMoment (n : ℕ) :
    logMahlerMeasure (witness ℂ n) = posMoment n 0 := by
  rw [logMahlerMeasure_witness_eq_sumLaw, posMoment]
  simp

end Boyd
