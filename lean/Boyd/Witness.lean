/-
Copyright (c) 2026 the authors of boyd-strict-hierarchy-atg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Boyd.SechLaw
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Lalín's witness polynomials

`witness n` is the integer polynomial `y ∏ (1 + x_j) + ∏ (1 - x_j)` in `n + 1` variables, with `y`
the last variable. Its logarithmic Mahler measure is the mean of the positive part of a sum of `n`
independent variables with the hyperbolic secant law.
-/

@[expose] public section

namespace Boyd

open MeasureTheory Set MvPolynomial

/-- The witness `y ∏ (1 + x_j) + ∏ (1 - x_j)`, with `y` the last variable. -/
noncomputable def witness (R : Type*) [CommRing R] (n : ℕ) : MvPolynomial (Fin (n + 1)) R :=
  X (Fin.last n) * ∏ j : Fin n, (1 + X j.castSucc) + ∏ j : Fin n, (1 - X j.castSucc)

/-- The same polynomial with `y` the first variable. -/
noncomputable def witness' (n : ℕ) : MvPolynomial (Fin (n + 1)) ℂ :=
  X 0 * ∏ j : Fin n, (1 + X j.succ) + ∏ j : Fin n, (1 - X j.succ)

@[simp]
lemma map_witness {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (n : ℕ) :
    map f (witness R n) = witness S n := by
  simp [witness, map_prod]

lemma rename_witness (n : ℕ) : rename (finRotate (n + 1)) (witness ℂ n) = witness' n := by
  simp [witness, witness', map_prod, Fin.coeSucc_eq_succ]

/-- The numerator and denominator factors. -/
noncomputable def factorA (n : ℕ) : MvPolynomial (Fin n) ℂ := ∏ j, (1 + X j)

/-- The numerator and denominator factors. -/
noncomputable def factorB (n : ℕ) : MvPolynomial (Fin n) ℂ := ∏ j, (1 - X j)

lemma one_add_X_ne_zero {n : ℕ} (j : Fin n) : (1 + X j : MvPolynomial (Fin n) ℂ) ≠ 0 := by
  intro h
  simpa using congrArg (eval 0) h

lemma one_sub_X_ne_zero {n : ℕ} (j : Fin n) : (1 - X j : MvPolynomial (Fin n) ℂ) ≠ 0 := by
  intro h
  simpa using congrArg (eval 0) h

lemma factorA_ne_zero (n : ℕ) : factorA n ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun j _ => one_add_X_ne_zero j

lemma factorB_ne_zero (n : ℕ) : factorB n ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun j _ => one_sub_X_ne_zero j

lemma witness_ne_zero {R : Type*} [CommRing R] [Nontrivial R] (n : ℕ) : witness R n ≠ 0 := by
  intro h
  simpa [witness, eval_prod] using congrArg (eval 0) h

lemma slice_witness' (n : ℕ) (θ : Fin n → ℝ) :
    slice (witness' n) θ = Polynomial.C (eval (torusPoint θ) (factorA n)) * Polynomial.X +
      Polynomial.C (eval (torusPoint θ) (factorB n)) := by
  simp [slice, witness', factorA, factorB, map_prod, finSuccEquiv_X_zero, finSuccEquiv_X_succ,
    Polynomial.map_prod, mul_comm]

/-! ## Multiplicativity and vanishing of the denominator term -/

theorem logMahlerMeasure_mul {n : ℕ} {P Q : MvPolynomial (Fin n) ℂ} (hP : P ≠ 0) (hQ : Q ≠ 0) :
    logMahlerMeasure (P * Q) = logMahlerMeasure P + logMahlerMeasure Q := by
  simp_rw [logMahlerMeasure_eq_integral_cubeM]
  rw [← integral_add (integrable_log_norm_eval hP) (integrable_log_norm_eval hQ)]
  refine integral_congr_ae ?_
  filter_upwards [ae_eval_ne_zero hP, ae_eval_ne_zero hQ] with θ h1 h2
  rw [map_mul, norm_mul, Real.log_mul (norm_ne_zero_iff.mpr h1) (norm_ne_zero_iff.mpr h2)]

theorem logMahlerMeasure_prod {n : ℕ} {ι : Type*} (s : Finset ι)
    (P : ι → MvPolynomial (Fin n) ℂ) (hP : ∀ i ∈ s, P i ≠ 0) :
    logMahlerMeasure (∏ i ∈ s, P i) = ∑ i ∈ s, logMahlerMeasure (P i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have := logMahlerMeasure_C (n := n) 1
    simpa using this
  | insert i s hi ih =>
    have hs : ∀ j ∈ s, P j ≠ 0 := fun j hj => hP j (Finset.mem_insert_of_mem hj)
    rw [Finset.prod_insert hi, Finset.sum_insert hi,
      logMahlerMeasure_mul (hP i (Finset.mem_insert_self _ _)) (Finset.prod_ne_zero_iff.mpr hs),
      ih hs]

theorem logMahlerMeasure_one_add_X {n : ℕ} (j : Fin n) :
    logMahlerMeasure (1 + X j : MvPolynomial (Fin n) ℂ) = 0 := by
  rw [logMahlerMeasure_eq_integral_cubeM]
  have e (θ : Fin n → ℝ) : Real.log ‖eval (torusPoint θ) (1 + X j)‖ =
      (fun t => Real.log ‖(Polynomial.X + Polynomial.C 1 : Polynomial ℂ).eval (circ t)‖)
        (Function.eval j θ) := by
    simp [torusPoint, circ, add_comm]
  simp_rw [e]
  have hm : MeasurePreserving (Function.eval j) (cubeM n) unitM :=
    measurePreserving_eval (fun _ => unitM) j
  rw [← integral_map (f := fun t =>
      Real.log ‖(Polynomial.X + Polynomial.C 1 : Polynomial ℂ).eval (circ t)‖)
    hm.measurable.aemeasurable, hm.map_eq, integral_log_norm_eval_circ]
  · simpa using Polynomial.logMahlerMeasure_X_add_C (1 : ℂ)
  · refine (Real.measurable_log.comp ?_).aestronglyMeasurable
    exact ((Polynomial.continuous _).comp continuous_circ).norm.measurable

theorem logMahlerMeasure_factorA (n : ℕ) : logMahlerMeasure (factorA n) = 0 := by
  rw [factorA, logMahlerMeasure_prod _ _ fun j _ => one_add_X_ne_zero j]
  simp [logMahlerMeasure_one_add_X]

/-! ## Reduction to the hyperbolic secant law -/

lemma norm_one_add_circ (t : ℝ) : ‖1 + circ t‖ = 2 * |Real.cos (Real.pi * t)| := by
  have h : 1 + circ t = 2 * Complex.cos (Real.pi * t : ℝ) *
      Complex.exp ((Real.pi * t : ℝ) * Complex.I) := by
    rw [Complex.two_cos, add_mul, ← Complex.exp_add, ← Complex.exp_add, circ]
    push_cast
    ring_nf
    simp
    ring
  rw [h, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, ← Complex.ofReal_cos, norm_mul,
    Complex.norm_real]
  simp

lemma norm_one_sub_circ (t : ℝ) : ‖1 - circ t‖ = 2 * |Real.sin (Real.pi * t)| := by
  have h : 1 - circ t = 2 * Complex.sin (Real.pi * t : ℝ) *
      Complex.exp ((Real.pi * t : ℝ) * Complex.I) * (-Complex.I) := by
    rw [Complex.two_sin, circ]
    have h1 : Complex.exp (2 * Real.pi * t * Complex.I) =
        Complex.exp ((Real.pi * t : ℝ) * Complex.I) *
          Complex.exp ((Real.pi * t : ℝ) * Complex.I) := by
      rw [← Complex.exp_add]
      push_cast
      ring_nf
    have h2 : Complex.exp (-((Real.pi * t : ℝ) : ℂ) * Complex.I) *
        Complex.exp ((Real.pi * t : ℝ) * Complex.I) = 1 := by
      rw [← Complex.exp_add]
      simp
    rw [h1]
    linear_combination (-1 : ℂ) * h2 + (Complex.exp (-((Real.pi * t : ℝ) : ℂ) * Complex.I) *
      Complex.exp ((Real.pi * t : ℝ) * Complex.I) -
      Complex.exp ((Real.pi * t : ℝ) * Complex.I) *
        Complex.exp ((Real.pi * t : ℝ) * Complex.I)) * Complex.I_mul_I
  rw [h, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, ← Complex.ofReal_sin, norm_mul,
    Complex.norm_real]
  simp

lemma eval_factorA {n : ℕ} (θ : Fin n → ℝ) :
    eval (torusPoint θ) (factorA n) = ∏ j, (1 + circ (θ j)) := by
  simp [factorA, torusPoint, circ]

lemma eval_factorB {n : ℕ} (θ : Fin n → ℝ) :
    eval (torusPoint θ) (factorB n) = ∏ j, (1 - circ (θ j)) := by
  simp [factorB, torusPoint, circ]

lemma posLog_ratio {n : ℕ} {θ : Fin n → ℝ} (hA : eval (torusPoint θ) (factorA n) ≠ 0)
    (hB : eval (torusPoint θ) (factorB n) ≠ 0) :
    Real.posLog ‖(eval (torusPoint θ) (factorA n))⁻¹ * eval (torusPoint θ) (factorB n)‖ =
      max 0 (∑ j, logTan (θ j)) := by
  rw [eval_factorA] at hA ⊢
  rw [eval_factorB] at hB ⊢
  rw [← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib, norm_prod, Real.posLog_apply,
    Real.log_prod]
  · congr 2
    funext j
    rw [norm_mul, norm_inv, norm_one_add_circ, norm_one_sub_circ, logTan,
      Real.tan_eq_sin_div_cos, abs_div]
    congr 1
    rw [mul_inv, div_eq_mul_inv]
    ring
  · intro j _
    exact norm_ne_zero_iff.mpr (mul_ne_zero (inv_ne_zero (Finset.prod_ne_zero_iff.mp hA j
      (Finset.mem_univ _))) (Finset.prod_ne_zero_iff.mp hB j (Finset.mem_univ _)))

/-- The product of `n` hyperbolic secant laws. -/
noncomputable def sechPi (n : ℕ) : Measure (Fin n → ℝ) := Measure.pi fun _ => sechM

lemma witness'_ne_zero (n : ℕ) : witness' n ≠ 0 := by
  intro h
  simpa [witness', eval_prod] using congrArg (eval 0) h

/-- **Probabilistic form of the witness evaluation**: `m(P_n) = E[max 0 (X₁ + ⋯ + X_n)]`. -/
theorem logMahlerMeasure_witness (n : ℕ) :
    logMahlerMeasure (witness ℂ n) = ∫ x, max 0 (∑ j, x j) ∂sechPi n := by
  have hm : MeasurePreserving (fun (θ : Fin n → ℝ) j => logTan (θ j)) (cubeM n) (sechPi n) :=
    measurePreserving_pi _ _ fun _ => measurePreserving_logTan
  have hrhs : ∫ x, max 0 (∑ j, x j) ∂sechPi n =
      ∫ θ, max 0 (∑ j, logTan (θ j)) ∂cubeM n := by
    rw [← hm.map_eq, integral_map hm.measurable.aemeasurable]
    have : Continuous fun x : Fin n → ℝ => max 0 (∑ j, x j) := by fun_prop
    exact this.aestronglyMeasurable
  have hA := ae_eval_ne_zero (factorA_ne_zero n)
  have hB := ae_eval_ne_zero (factorB_ne_zero n)
  have hslice : ∀ᵐ θ ∂cubeM n, (slice (witness' n) θ).logMahlerMeasure =
      Real.log ‖eval (torusPoint θ) (factorA n)‖ + max 0 (∑ j, logTan (θ j)) := by
    filter_upwards [hA, hB] with θ h1 h2
    rw [slice_witness', Polynomial.logMahlerMeasure_C_mul_X_add_C h1, posLog_ratio h1 h2]
  have hint : Integrable (fun θ => (slice (witness' n) θ).logMahlerMeasure) (cubeM n) :=
    integrable_slice (witness'_ne_zero n)
  have hlog := integrable_log_norm_eval (factorA_ne_zero n)
  have hmax : Integrable (fun θ : Fin n → ℝ => max 0 (∑ j, logTan (θ j))) (cubeM n) := by
    refine (hint.sub hlog).congr ?_
    filter_upwards [hslice] with θ h
    simp only [Pi.sub_apply, h]
    ring
  rw [← logMahlerMeasure_rename_equiv (finRotate (n + 1)), rename_witness,
    logMahlerMeasure_eq_integral_slice (witness'_ne_zero n), integral_congr_ae hslice,
    integral_add hlog hmax, ← logMahlerMeasure_eq_integral_cubeM, logMahlerMeasure_factorA,
    zero_add, hrhs]

end Boyd
