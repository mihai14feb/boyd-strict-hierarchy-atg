/-
Copyright (c) 2026 the authors of boyd-strict-hierarchy-atg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Boyd.WitnessPn
public import OAI.NumberTheory.Transcendence.Basic

/-!
# Decomposition of `m(P_n)` into Dirichlet values

Iterating `posMoment_add_two` from `n = 1` or `n = 2` writes `m(P_n)` as a combination of the
base moments with coefficients `cf b k j`, and the top coefficient is positive.
-/

@[expose] public section

namespace Boyd

open Finset MvPolynomial OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.MixedTate

/-- Coefficients of the iterated moment recursion, for `n = b + 2 k`. -/
noncomputable def cf (b : ℕ) : ℕ → ℕ → ℝ
  | 0, j => if j = 0 then 1 else 0
  | k + 1, j => ((b + 2 * k : ℕ) : ℝ) / (((b + 2 * k : ℕ) : ℝ) + 1) * cf b k j +
      4 / (Real.pi ^ 2 * (((b + 2 * k : ℕ) : ℝ) * (((b + 2 * k : ℕ) : ℝ) + 1))) *
        (if j = 0 then 0 else cf b k (j - 1))

lemma cf_eq_zero (b : ℕ) {k j : ℕ} (h : k < j) : cf b k j = 0 := by
  induction k generalizing j with
  | zero => simp [cf, show j ≠ 0 by omega]
  | succ k ih =>
    rw [cf, ih (by omega), ih (by omega)]
    simp

lemma cf_top_pos {b : ℕ} (hb : 1 ≤ b) (k : ℕ) : 0 < cf b k k := by
  induction k with
  | zero => simp [cf]
  | succ k ih =>
    rw [cf, cf_eq_zero b (by omega : k < k + 1)]
    simp only [Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel, mul_zero, zero_add]
    have : (0 : ℝ) < ((b + 2 * k : ℕ) : ℝ) := by exact_mod_cast (show 0 < b + 2 * k by omega)
    have := Real.pi_pos
    positivity

lemma cf_mem {K : IntermediateField qbar ℂ} (hπ : (Real.pi : ℂ) ∈ K) (b k j : ℕ) :
    ((cf b k j : ℝ) : ℂ) ∈ K := by
  induction k generalizing j with
  | zero =>
    simp only [cf]
    split_ifs
    · simp
    · simp
  | succ k ih =>
    have hn : (((b + 2 * k : ℕ) : ℝ) : ℂ) ∈ K := by
      rw [Complex.ofReal_natCast]
      exact natCast_mem K _
    have hπ2 : ((Real.pi : ℂ)) ^ 2 ∈ K := pow_mem hπ 2
    have h4 : (4 : ℂ) ∈ K := ofNat_mem K 4
    have hlast : (((if j = 0 then 0 else cf b k (j - 1)) : ℝ) : ℂ) ∈ K := by
      split_ifs
      · simp
      · exact ih _
    rw [cf]
    push_cast at hn hlast ⊢
    refine K.add_mem (K.mul_mem (K.div_mem hn (K.add_mem hn K.one_mem)) (ih j))
      (K.mul_mem (K.div_mem h4 (K.mul_mem hπ2 (K.mul_mem hn (K.add_mem hn K.one_mem)))) hlast)

/-- **The iterated recursion.** -/
theorem posMoment_eq_sum {b : ℕ} (hb : 1 ≤ b) (k i : ℕ) :
    posMoment (b + 2 * k) i = ∑ j ∈ range (k + 1), cf b k j * posMoment b (i + j) := by
  induction k generalizing i with
  | zero => simp [cf]
  | succ k ih =>
    set n := b + 2 * k with hn_def
    have hn : 1 ≤ n := by omega
    have hn0 : ((n : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have hn1 : ((n : ℕ) : ℝ) + 1 ≠ 0 := by positivity
    have hp := Real.pi_ne_zero
    have e0 : b + 2 * (k + 1) = n + 2 := by omega
    have hsplit : ∑ j ∈ range (k + 1 + 1), cf b (k + 1) j * posMoment b (i + j) =
        (n : ℝ) / ((n : ℝ) + 1) * ∑ j ∈ range (k + 1 + 1), cf b k j * posMoment b (i + j) +
        4 / (Real.pi ^ 2 * ((n : ℝ) * ((n : ℝ) + 1))) *
          ∑ j ∈ range (k + 1 + 1), (if j = 0 then 0 else cf b k (j - 1)) * posMoment b (i + j) := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      rw [cf]
      ring
    have h1 : ∑ j ∈ range (k + 1 + 1), cf b k j * posMoment b (i + j) =
        ∑ j ∈ range (k + 1), cf b k j * posMoment b (i + j) := by
      rw [sum_range_succ, cf_eq_zero b (by omega : k < k + 1), zero_mul, add_zero]
    have h2 : ∑ j ∈ range (k + 1 + 1), (if j = 0 then 0 else cf b k (j - 1)) * posMoment b (i + j) =
        ∑ j ∈ range (k + 1), cf b k j * posMoment b (i + 1 + j) := by
      rw [sum_range_succ']
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, Nat.add_sub_cancel,
        ite_true, zero_mul, add_zero]
      refine sum_congr rfl fun j _ => ?_
      rw [show i + (j + 1) = i + 1 + j by ring]
    rw [e0, posMoment_add_two hn, ih i, ih (i + 1), hsplit, h1, h2]
    field_simp

/-- The Dirichlet value of weight `n + 1` for `n = 1 + 2 k`. -/
noncomputable abbrev topOdd (k : ℕ) : DLIndex := betaIdx k

/-- The Dirichlet value of weight `n + 1` for `n = 2 + 2 k`. -/
noncomputable abbrev topEven (k : ℕ) : DLIndex := zetaIdx k

/-- **Decomposition of `m(P_n)` for odd `n = 1 + 2 k`.** -/
theorem witness_decomp_odd (k : ℕ) {K : IntermediateField qbar ℂ} (hπ : (Real.pi : ℂ) ∈ K) :
    ∃ c : ℕ → ℂ, c k ≠ 0 ∧ (∀ j, c j ∈ K) ∧
      ((logMahlerMeasure (witness ℂ (1 + 2 * k)) : ℝ) : ℂ) =
        ∑ j ∈ range (k + 1), c j * (betaIdx j).val := by
  refine ⟨fun j => ((cf 1 k j * (Real.pi⁻¹ * (2 * ((2 * j + 1).factorial : ℝ))) : ℝ) : ℂ),
    ?_, fun j => ?_, ?_⟩
  · have := cf_top_pos le_rfl k
    have := Real.pi_pos
    exact Complex.ofReal_ne_zero.mpr (by positivity)
  · push_cast
    refine K.mul_mem (by simpa using cf_mem hπ 1 k j) (K.mul_mem (K.inv_mem hπ) ?_)
    exact K.mul_mem (ofNat_mem K 2) (natCast_mem K _)
  · rw [logMahlerMeasure_witness_eq_posMoment, posMoment_eq_sum le_rfl, Complex.ofReal_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [Complex.ofReal_mul, zero_add, posMoment_one_eq]
    push_cast
    ring

/-- **Decomposition of `m(P_n)` for even `n = 2 + 2 k`.** -/
theorem witness_decomp_even (k : ℕ) {K : IntermediateField qbar ℂ} (hπ : (Real.pi : ℂ) ∈ K) :
    ∃ c : ℕ → ℂ, c k ≠ 0 ∧ (∀ j, c j ∈ K) ∧
      ((logMahlerMeasure (witness ℂ (2 + 2 * k)) : ℝ) : ℂ) =
        ∑ j ∈ range (k + 1), c j * (zetaIdx j).val := by
  refine ⟨fun j => ((cf 2 k j * (2 / Real.pi ^ 2 * (2 * ((2 * j + 2).factorial : ℝ)) *
      (1 - 1 / 2 ^ (2 * j + 3))) : ℝ) : ℂ), ?_, fun j => ?_, ?_⟩
  · have := cf_top_pos (show 1 ≤ 2 by norm_num) k
    have := Real.pi_pos
    have h2 : (0 : ℝ) < 1 - 1 / 2 ^ (2 * k + 3) := by
      have : (1 : ℝ) < 2 ^ (2 * k + 3) := one_lt_pow₀ (by norm_num) (by omega)
      rw [sub_pos, div_lt_one (by positivity)]
      exact this
    exact Complex.ofReal_ne_zero.mpr (by positivity)
  · push_cast
    refine K.mul_mem (by simpa using cf_mem hπ 2 k j) (K.mul_mem (K.mul_mem
      (K.div_mem (ofNat_mem K 2) (pow_mem hπ 2)) (K.mul_mem (ofNat_mem K 2) (natCast_mem K _)))
      (K.sub_mem K.one_mem (K.div_mem K.one_mem (pow_mem (ofNat_mem K 2) _))))
  · rw [logMahlerMeasure_witness_eq_posMoment, posMoment_eq_sum (show 1 ≤ 2 by norm_num),
      Complex.ofReal_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [Complex.ofReal_mul, zero_add, posMoment_two_eq]
    push_cast
    ring

end Boyd
