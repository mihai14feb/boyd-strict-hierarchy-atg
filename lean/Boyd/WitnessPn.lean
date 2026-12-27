/-
Copyright (c) 2026 the authors of boyd-strict-hierarchy-atg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Boyd.SechConv
public import OAI.NumberTheory.Transcendence.MixedTate.Dirichlet.Index
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# The Mahler measure of the witness `P_n` for every `n`

For `n = 1 + 2 k` we show `m(P_n) = ∑_{j ≤ k} c_j L(χ₋₄, 2 j + 2)` and for `n = 2 + 2 k` we show
`m(P_n) = ∑_{j ≤ k} c_j ζ(2 j + 3)`, where each `c_j` lies in every subfield of `ℂ` that contains
`π`, and the top coefficient `c_k`, which multiplies the value of weight `n + 1`, is nonzero.
The values are written as members of the Dirichlet family `DLIndex` of `openai/math`.
-/

@[expose] public section

namespace Boyd

open MeasureTheory Set MvPolynomial OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.MixedTate

/-! ## Base moments -/

theorem hasSum_posMoment_one (i : ℕ) :
    HasSum (fun k : ℕ => Real.pi⁻¹ *
        (2 * ((2 * i + 1).factorial : ℝ) * ((-1 : ℝ) ^ k / (2 * k + 1) ^ (2 * i + 1 + 1))))
      (posMoment 1 i) := by
  have h := (hasSum_integral_pow_div_cosh (m := 2 * i + 1) (by omega)).mul_left Real.pi⁻¹
  have e : posMoment 1 i = Real.pi⁻¹ * ∫ x in Ioi 0, x ^ (2 * i + 1) / Real.cosh x := by
    rw [posMoment, sumLaw_one, integral_sechM, ← integral_const_mul,
      ← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (.of_forall fun x => ?_)
    by_cases hx : 0 < x
    · simp only [indicator, mem_Ioi, hx, ite_true, max_eq_right hx.le, sechDensity]
      ring
    · simp only [indicator, mem_Ioi, hx, ite_false, max_eq_left (not_lt.mp hx)]
      ring
  rw [e]
  exact h

lemma hasSum_inv_sinh {x : ℝ} (hx : 0 < x) :
    HasSum (fun k : ℕ => 2 * Real.exp (-((2 * k + 1 : ℝ) * x))) (1 / Real.sinh x) := by
  have hr : ‖Real.exp (-(2 * x))‖ < 1 := by
    rw [Real.norm_eq_abs, Real.abs_exp, Real.exp_lt_one_iff]
    linarith
  have h := (hasSum_geometric_of_norm_lt_one hr).mul_left (2 * Real.exp (-x))
  convert h using 1
  · funext k
    rw [← Real.exp_nat_mul,
      show -((2 * (k : ℝ) + 1) * x) = -x + k * -(2 * x) by ring, Real.exp_add]
    ring
  · have h1 : Real.exp (-(2 * x)) = Real.exp (-x) * Real.exp (-x) := by
      rw [← Real.exp_add]
      ring_nf
    have h2 : Real.exp x * Real.exp (-x) = 1 := by
      rw [← Real.exp_add]
      simp
    have hs : 0 < Real.sinh x := (by simpa using Real.sinh_strictMono hx)
    have hE0 := Real.exp_pos (-x)
    have key : Real.sinh x * (2 * Real.exp (-x)) = 1 - Real.exp (-x) * Real.exp (-x) := by
      rw [Real.sinh_eq]
      linear_combination h2
    rw [h1, ← key]
    field_simp

/-- Expansion of `∫₀^∞ xᵐ / sinh x dx` for `m ≥ 1`. -/
theorem hasSum_integral_pow_div_sinh {m : ℕ} (hm : 1 ≤ m) :
    HasSum (fun k : ℕ => 2 * m.factorial * (1 / (2 * k + 1 : ℝ) ^ (m + 1)))
      (∫ x in Ioi 0, x ^ m / Real.sinh x) := by
  let F (k : ℕ) (x : ℝ) : ℝ := 2 * (x ^ m * Real.exp (-((2 * k + 1 : ℝ) * x)))
  have ha (k : ℕ) : (0 : ℝ) < 2 * k + 1 := by positivity
  have hi (k : ℕ) : Integrable (F k) (volume.restrict (Ioi 0)) :=
    (integrableOn_pow_mul_exp_neg m (ha k)).const_mul _
  have hv (k : ℕ) : ∫ x in Ioi 0, F k x = 2 * m.factorial * (1 / (2 * k + 1 : ℝ) ^ (m + 1)) := by
    simp only [F]
    rw [integral_const_mul, integral_pow_mul_exp_neg m (ha k)]
    ring
  have hn (k : ℕ) : ∫ x in Ioi 0, ‖F k x‖ = 2 * m.factorial * (1 / (2 * k + 1 : ℝ) ^ (m + 1)) := by
    have : ∀ x ∈ Ioi (0 : ℝ), ‖F k x‖ = F k x := by
      intro x hx
      have hx' : (0 : ℝ) < x := hx
      exact Real.norm_of_nonneg (by simp only [F]; positivity)
    rw [setIntegral_congr_fun measurableSet_Ioi this, hv]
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
  have h2 := ((hasSum_inv_sinh hx).mul_left (x ^ m)).tsum_eq
  rw [div_eq_mul_one_div, ← h2]
  exact tsum_congr fun k => by simp only [F]; ring

theorem hasSum_posMoment_two (i : ℕ) :
    HasSum (fun k : ℕ => 2 / Real.pi ^ 2 *
        (2 * ((2 * i + 2).factorial : ℝ) * (1 / (2 * k + 1 : ℝ) ^ (2 * i + 2 + 1))))
      (posMoment 2 i) := by
  have h := (hasSum_integral_pow_div_sinh (m := 2 * i + 2) (by omega)).mul_left (2 / Real.pi ^ 2)
  have hg : Measurable fun z => ENNReal.ofReal (sech2Density z) := by
    unfold sech2Density
    fun_prop
  have e : posMoment 2 i = 2 / Real.pi ^ 2 * ∫ x in Ioi 0, x ^ (2 * i + 2) / Real.sinh x := by
    rw [posMoment, sumLaw_two, integral_withDensity_eq_integral_toReal_smul hg
      (.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp_rw [ENNReal.toReal_ofReal (sech2Density_nonneg _), smul_eq_mul]
    rw [← integral_const_mul, ← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (.of_forall fun x => ?_)
    by_cases hx : 0 < x
    · simp only [indicator, mem_Ioi, hx, ite_true, max_eq_right hx.le, sech2Density]
      have hsx : Real.sinh x ≠ 0 := (show 0 < Real.sinh x by simpa using Real.sinh_strictMono hx).ne'
      have := Real.pi_ne_zero
      field_simp
      ring
    · simp only [indicator, mem_Ioi, hx, ite_false, max_eq_left (not_lt.mp hx)]
      ring
  rw [e]
  exact h

/-! ## The Dirichlet values -/

/-- `L(χ₋₄, 2 j + 2)` as a member of the Dirichlet family. -/
noncomputable def betaIdx (j : ℕ) : DLIndex :=
  ⟨2 * j + 2, 4, DLIndex.four, by omega, by decide, DLIndex.four_isPrimitive, by
    rw [DLIndex.four_neg_one, show 2 * j + 2 - 1 = 2 * j + 1 by omega, pow_succ, pow_mul]
    norm_num⟩

/-- `ζ(2 j + 3)` as a member of the Dirichlet family. -/
noncomputable def zetaIdx (j : ℕ) : DLIndex :=
  ⟨2 * j + 3, 1, 1, by omega, one_pos, DirichletCharacter.isPrimitive_one_level_one, by
    rw [MulChar.one_apply (isUnit_of_subsingleton _),
      show 2 * j + 3 - 1 = 2 * (j + 1) by omega, pow_mul]
    norm_num⟩

lemma betaIdx_n (j : ℕ) : (betaIdx j).n = 2 * j + 2 := rfl

lemma zetaIdx_n (j : ℕ) : (zetaIdx j).n = 2 * j + 3 := rfl

theorem betaIdx_hasSum (j : ℕ) :
    HasSum (fun m : ℕ => (-1 : ℂ) ^ m / (2 * m + 1) ^ (2 * j + 2)) (betaIdx j).val := by
  have hg : Function.Injective (fun m : ℕ => 2 * m + 1) := by
    intro a b e
    dsimp at e
    omega
  have h : HasSum (fun m : ℕ => ((ZMod.χ₄ m : ℤ) : ℂ) / (m : ℂ) ^ (2 * j + 2)) (betaIdx j).val :=
    (betaIdx j).hasSum
  rw [← hg.hasSum_iff] at h
  · convert h using 1
    ext m : 1
    rw [Function.comp_apply, ZMod.χ₄_eq_neg_one_pow (by omega),
      show (2 * m + 1) / 2 = m by omega]
    push_cast
    rfl
  · intro m hm
    have hm' : 2 * (m / 2) + 1 ≠ m := fun e => hm ⟨_, e⟩
    have he : m % 2 = 0 := by omega
    rw [ZMod.χ₄_nat_eq_if_mod_four, ite_eq_left he, Int.cast_zero, zero_div]

theorem zetaIdx_hasSum (j : ℕ) :
    HasSum (fun m : ℕ => 1 / (m : ℂ) ^ (2 * j + 3)) (zetaIdx j).val := by
  have h := (zetaIdx j).hasSum
  convert h using 1
  funext m
  change _ = (1 : DirichletCharacter ℂ 1) m / _
  rw [MulChar.one_apply (isUnit_of_subsingleton _)]
  rfl

theorem zetaIdx_hasSum_odd (j : ℕ) :
    HasSum (fun k : ℕ => 1 / ((2 * k + 1 : ℕ) : ℂ) ^ (2 * j + 3))
      ((1 - 1 / 2 ^ (2 * j + 3)) * (zetaIdx j).val) := by
  have hf := zetaIdx_hasSum j
  have he : HasSum (fun k : ℕ => 1 / ((2 * k : ℕ) : ℂ) ^ (2 * j + 3))
      (1 / 2 ^ (2 * j + 3) * (zetaIdx j).val) := by
    refine (hf.mul_left (1 / 2 ^ (2 * j + 3))).congr_fun fun k => ?_
    push_cast
    rw [mul_pow, one_div_mul_one_div]
  have hinj : Function.Injective (fun k : ℕ => 2 * k + 1) := fun a b h => by
    simp only at h
    omega
  have hsum : Summable (fun k : ℕ => 1 / ((2 * k + 1 : ℕ) : ℂ) ^ (2 * j + 3)) :=
    hf.summable.comp_injective hinj
  have hall := HasSum.even_add_odd (f := fun m : ℕ => 1 / (m : ℂ) ^ (2 * j + 3)) he hsum.hasSum
  have hu := hf.unique hall
  have e : ∑' k : ℕ, 1 / ((2 * k + 1 : ℕ) : ℂ) ^ (2 * j + 3) =
      (1 - 1 / 2 ^ (2 * j + 3)) * (zetaIdx j).val := by
    linear_combination (-1 : ℂ) * hu
  rw [← e]
  exact hsum.hasSum

theorem posMoment_one_eq (j : ℕ) :
    ((posMoment 1 j : ℝ) : ℂ) =
      ((Real.pi⁻¹ * (2 * ((2 * j + 1).factorial : ℝ)) : ℝ) : ℂ) * (betaIdx j).val := by
  have h1 := Complex.hasSum_ofReal.mpr (hasSum_posMoment_one j)
  have h2 := (betaIdx_hasSum j).mul_left
    ((Real.pi⁻¹ * (2 * ((2 * j + 1).factorial : ℝ)) : ℝ) : ℂ)
  refine h1.unique (h2.congr_fun fun k => ?_)
  push_cast
  ring

theorem posMoment_two_eq (j : ℕ) :
    ((posMoment 2 j : ℝ) : ℂ) =
      ((2 / Real.pi ^ 2 * (2 * ((2 * j + 2).factorial : ℝ)) * (1 - 1 / 2 ^ (2 * j + 3)) : ℝ) : ℂ) *
        (zetaIdx j).val := by
  have h1 := Complex.hasSum_ofReal.mpr (hasSum_posMoment_two j)
  have h2 := (zetaIdx_hasSum_odd j).mul_left
    ((2 / Real.pi ^ 2 * (2 * ((2 * j + 2).factorial : ℝ)) : ℝ) : ℂ)
  have h3 : HasSum (fun k : ℕ => ((2 / Real.pi ^ 2 * (2 * ((2 * j + 2).factorial : ℝ) *
      (1 / (2 * k + 1 : ℝ) ^ (2 * j + 2 + 1))) : ℝ) : ℂ))
      (((2 / Real.pi ^ 2 * (2 * ((2 * j + 2).factorial : ℝ)) : ℝ) : ℂ) *
        ((1 - 1 / 2 ^ (2 * j + 3)) * (zetaIdx j).val)) :=
    h2.congr_fun fun k => by
      push_cast
      ring
  rw [h1.unique h3]
  push_cast
  ring

end Boyd
