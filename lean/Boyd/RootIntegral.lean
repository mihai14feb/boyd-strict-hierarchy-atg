/-
Copyright (c) 2026 the authors of boyd-strict-hierarchy-atg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Boyd.MahlerSplit
public import Boyd.Vieta
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The root sum as an integral of a counting function

For a nonzero complex polynomial `p`,
`2 ∑_{α} log⁺ |α| = ∫_{t > 1} #{α : t < |α|²} dt / t`, with multiplicity.
-/

@[expose] public section

namespace Boyd

open MeasureTheory Set

lemma ofReal_posLog_eq_lintegral {y : ℝ} (hy : 0 ≤ y) :
    ENNReal.ofReal (Real.posLog y) = ∫⁻ t in Ioo 1 y, ENNReal.ofReal t⁻¹ := by
  rcases le_or_gt y 1 with h | h
  · rw [Ioo_eq_empty (not_lt.mpr h), Measure.restrict_empty, lintegral_zero_measure,
      Real.posLog_apply, max_eq_left (Real.log_nonpos hy h), ENNReal.ofReal_zero]
  · have hint : IntegrableOn (fun t : ℝ => t⁻¹) (Ioo 1 y) := by
      refine (ContinuousOn.integrableOn_Icc (continuousOn_inv₀.mono fun t ht => ?_)).mono_set
        Ioo_subset_Icc_self
      exact (lt_of_lt_of_le one_pos ht.1).ne'
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      ((ae_restrict_iff' measurableSet_Ioo).mpr (.of_forall fun t ht =>
        inv_nonneg.mpr (one_pos.trans ht.1).le)),
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le h.le,
      integral_inv_of_pos one_pos (one_pos.trans h), div_one, Real.posLog_apply,
      max_eq_right (Real.log_nonneg h.le)]

lemma posLog_normSq (a : ℂ) : Real.posLog (Complex.normSq a) = 2 * Real.posLog ‖a‖ := by
  rw [Complex.normSq_eq_norm_sq, Real.posLog_apply, Real.posLog_apply, Real.log_pow]
  push_cast
  rcases le_total 0 (Real.log ‖a‖) with h | h
  · rw [max_eq_right (by linarith), max_eq_right h]
  · rw [max_eq_left (by linarith), max_eq_left h, mul_zero]

/-- The counting identity for a multiset of points. -/
lemma ofReal_sum_posLog_eq (m : Multiset ℂ) :
    ENNReal.ofReal (m.map fun a => Real.posLog (Complex.normSq a)).sum =
      ∫⁻ t in Ioi 1, ((m.filter fun a => t < Complex.normSq a).card : ENNReal) *
        ENNReal.ofReal t⁻¹ := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih =>
    have h1 : 0 ≤ Real.posLog (Complex.normSq a) := Real.posLog_nonneg
    have h2 : 0 ≤ (m.map fun a => Real.posLog (Complex.normSq a)).sum :=
      Multiset.sum_nonneg fun x hx => by
        obtain ⟨b, -, rfl⟩ := Multiset.mem_map.mp hx
        exact Real.posLog_nonneg
    rw [Multiset.map_cons, Multiset.sum_cons, ENNReal.ofReal_add h1 h2, ih,
      ofReal_posLog_eq_lintegral (Complex.normSq_nonneg a)]
    have hg : Measurable fun t : ℝ => ENNReal.ofReal t⁻¹ := measurable_inv.ennreal_ofReal
    have hsplit : ∀ t, ((Multiset.filter (fun b => t < Complex.normSq b) (a ::ₘ m)).card :
        ENNReal) * ENNReal.ofReal t⁻¹ =
        (Iio (Complex.normSq a)).indicator (fun t => ENNReal.ofReal t⁻¹) t +
          ((m.filter fun b => t < Complex.normSq b).card : ENNReal) * ENNReal.ofReal t⁻¹ := by
      intro t
      rw [Multiset.filter_cons]
      by_cases h : t < Complex.normSq a
      · simp [h, add_mul, add_comm, indicator]
      · simp [h, indicator]
    rw [lintegral_congr hsplit, lintegral_add_left ((hg.indicator measurableSet_Iio)),
      lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
      Iio_inter_Ioi]

end Boyd
