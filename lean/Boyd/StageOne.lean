/-
Copyright (c) 2026 the authors of boyd-strict-hierarchy-atg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Boyd.LevelOne
public import Boyd.Witness
public import OAI.NumberTheory.Transcendence.MixedTate.OverOne
public import OAI.NumberTheory.Transcendence.MixedTate.OneKummer

/-!
# The first step of Boyd's hierarchy

Assuming the two inputs from arithmetic tensor geometry (independence of Dirichlet values over the
field `F1` of one-motive periods, and the Kummer theory giving `logField ≤ F1`), the first witness
has a logarithmic Mahler measure transcendental over `F1`, so `L₁ ⊊ L₂`. Both inputs are supplied
without hypotheses in `Boyd.StageOneMain`.
-/

@[expose] public section

namespace Boyd

open MeasureTheory Set MvPolynomial MultivariableMahlerMeasure
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.MixedTate

/-- The value sets are increasing. -/
theorem intLogMahlerSet_subset_succ (n : ℕ) : intLogMahlerSet n ⊆ intLogMahlerSet (n + 1) := by
  rintro _ ⟨P, hP, rfl⟩
  refine ⟨rename Fin.succ P,
    (map_ne_zero_iff _ (rename_injective _ (Fin.succ_injective n))).mpr hP, ?_⟩
  rw [map_rename, logMahlerMeasure_rename_succ]

theorem witness_mem_intLogMahlerSet (n : ℕ) :
    logMahlerMeasure (witness ℂ n) ∈ intLogMahlerSet (n + 1) :=
  ⟨witness ℤ n, witness_ne_zero n, by rw [map_witness]⟩

/-- Catalan's constant. -/
noncomputable def catalanConst : ℝ := ∑' m : ℕ, (-1 : ℝ) ^ m / (2 * m + 1) ^ 2

/-- `m(y (1 + x) + (1 - x)) = 2 G / π`. -/
theorem logMahlerMeasure_witness_one :
    logMahlerMeasure (witness ℂ 1) = 2 * catalanConst / Real.pi := by
  have hu : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) ℝ) (sechPi 1) sechM :=
    measurePreserving_funUnique sechM (Fin 1)
  have h1 : ∫ x, max 0 (∑ j, x j) ∂sechPi 1 = ∫ x, max 0 x ∂sechM := by
    rw [← hu.integral_comp (MeasurableEquiv.measurableEmbedding _)]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp [MeasurableEquiv.funUnique]
  have h2 : ∫ x, max 0 x ∂sechM = ∫ x in Ioi 0, sechDensity x * x := by
    rw [integral_sechM, ← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (.of_forall fun x => ?_)
    by_cases hx : 0 < x
    · simp [indicator, hx, hx.le]
    · simp [indicator, hx, not_lt.mp hx]
  have h3 : ∫ x in Ioi 0, sechDensity x * x =
      Real.pi⁻¹ * ∫ x in Ioi 0, x ^ 1 / Real.cosh x := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [sechDensity, pow_one, one_div, mul_inv]
    ring
  rw [logMahlerMeasure_witness, h1, h2, h3, ← (hasSum_integral_pow_div_cosh le_rfl).tsum_eq,
    tsum_mul_left, catalanConst]
  simp only [Nat.factorial_one, Nat.cast_one, mul_one, Nat.reduceAdd]
  ring

theorem catalanConst_eq_val : (catalanConst : ℂ) = DLIndex.catalan.1.val :=
  DLIndex.catalan_val_eq.symm

/-- The first witness value is transcendental over `F1`. -/
theorem transcendental_witness_one (h : DirichletOverOne) (hl : logField ≤ F1) :
    Transcendental F1 ((logMahlerMeasure (witness ℂ 1) : ℝ) : ℂ) := by
  intro halg
  have hpi : (Real.pi : ℂ) ∈ F1 := pi_mem_of_logField_le hl
  have htwo : (2 : ℂ) ∈ F1 := ofNat_mem F1 2
  have hc : IsAlgebraic F1 ((Real.pi / 2 : ℂ)) :=
    isAlgebraic_algebraMap (⟨_, F1.div_mem hpi htwo⟩ : F1)
  have hG : (catalanConst : ℂ) =
      (Real.pi / 2 : ℂ) * ((logMahlerMeasure (witness ℂ 1) : ℝ) : ℂ) := by
    rw [logMahlerMeasure_witness_one]
    have : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    push_cast
    field_simp
  refine h.all.transcendental DLIndex.catalan.1 ?_
  rw [← catalanConst_eq_val, hG]
  exact hc.mul halg

/-- One-variable Mahler measures lie in `F1`. -/
theorem intLogMahlerSet_one_subset_F1 (hl : logField ≤ F1) {m : ℝ}
    (hm : m ∈ intLogMahlerSet 1) : (m : ℂ) ∈ F1 := by
  obtain ⟨P, hP, rfl⟩ := hm
  exact hl (mem_logField (logMahlerMeasure_fin_one_mem_logSpace hP))

theorem intLogMahlerSet_one_ssubset_two (h : DirichletOverOne) (hl : logField ≤ F1) :
    intLogMahlerSet 1 ⊂ intLogMahlerSet 2 := by
  refine ⟨intLogMahlerSet_subset_succ 1, fun hsub => ?_⟩
  have hmem := intLogMahlerSet_one_subset_F1 hl (hsub (witness_mem_intLogMahlerSet 1))
  exact transcendental_witness_one h hl (isAlgebraic_algebraMap (⟨_, hmem⟩ : F1))

end Boyd
