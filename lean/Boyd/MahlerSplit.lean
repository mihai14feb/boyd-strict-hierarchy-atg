/-
Copyright (c) 2026 the authors of boyd-strict-hierarchy-atg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Boyd.TorusJensen

/-!
# Splitting off the leading coefficient

For `P` in `n + 1` variables, Jensen's formula in the first variable gives
`m(P) = m(a_d) + ∫ ∑_{α} log⁺ |α| dθ`, where `a_d` is the leading coefficient of `P` in the first
variable and `α` runs over the roots of the slice `P(·, θ)`, with multiplicity.
-/

@[expose] public section

namespace Boyd

open MeasureTheory Set MvPolynomial

/-- The leading coefficient in the first variable. -/
noncomputable def leadP {n : ℕ} (P : MvPolynomial (Fin (n + 1)) ℂ) : MvPolynomial (Fin n) ℂ :=
  (finSuccEquiv ℂ n P).leadingCoeff

lemma leadP_ne_zero {n : ℕ} {P : MvPolynomial (Fin (n + 1)) ℂ} (hP : P ≠ 0) : leadP P ≠ 0 := by
  rw [leadP, Polynomial.leadingCoeff_ne_zero]
  exact (map_ne_zero_iff _ (finSuccEquiv ℂ n).injective).mpr hP

/-- The sum of `log⁺ |α|` over the roots of a polynomial. -/
noncomputable def rootSum (p : Polynomial ℂ) : ℝ := (p.roots.map fun a => Real.posLog ‖a‖).sum

lemma rootSum_nonneg (p : Polynomial ℂ) : 0 ≤ rootSum p :=
  Multiset.sum_nonneg fun _ h => by
    obtain ⟨a, -, rfl⟩ := Multiset.mem_map.mp h
    exact Real.posLog_nonneg

lemma logMahlerMeasure_slice_eq {n : ℕ} {P : MvPolynomial (Fin (n + 1)) ℂ} {θ : Fin n → ℝ}
    (h : eval (torusPoint θ) (leadP P) ≠ 0) :
    (slice P θ).logMahlerMeasure =
      Real.log ‖eval (torusPoint θ) (leadP P)‖ + rootSum (slice P θ) := by
  rw [Polynomial.logMahlerMeasure_eq_log_leadingCoeff_add_sum_log_roots, slice_leadingCoeff h,
    rootSum, leadP]

/-- **Splitting off the leading coefficient.** -/
theorem logMahlerMeasure_eq_lead_add {n : ℕ} {P : MvPolynomial (Fin (n + 1)) ℂ} (hP : P ≠ 0) :
    logMahlerMeasure P =
      logMahlerMeasure (leadP P) + ∫ θ, rootSum (slice P θ) ∂cubeM n := by
  have hl := leadP_ne_zero hP
  have hae := ae_eval_ne_zero hl
  have hlog := integrable_log_norm_eval hl
  have hsl := integrable_slice hP
  have hroot : Integrable (fun θ => rootSum (slice P θ)) (cubeM n) := by
    refine (hsl.sub hlog).congr ?_
    filter_upwards [hae] with θ hθ
    simp only [Pi.sub_apply, logMahlerMeasure_slice_eq hθ]
    ring
  rw [logMahlerMeasure_eq_integral_slice hP, logMahlerMeasure_eq_integral_cubeM (leadP P),
    ← integral_add hlog hroot]
  refine integral_congr_ae ?_
  filter_upwards [hae] with θ hθ
  exact logMahlerMeasure_slice_eq hθ

theorem integrable_rootSum {n : ℕ} {P : MvPolynomial (Fin (n + 1)) ℂ} (hP : P ≠ 0) :
    Integrable (fun θ => rootSum (slice P θ)) (cubeM n) := by
  have hl := leadP_ne_zero hP
  refine ((integrable_slice hP).sub (integrable_log_norm_eval hl)).congr ?_
  filter_upwards [ae_eval_ne_zero hl] with θ hθ
  simp only [Pi.sub_apply, logMahlerMeasure_slice_eq hθ]
  ring

end Boyd
