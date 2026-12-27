/-
Copyright (c) 2026 the authors of boyd-strict-hierarchy-atg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Boyd.Statement
public import OAI.NumberTheory.Transcendence.Shared.Logs

/-!
# One-variable Mahler measures are logarithms of algebraic numbers
-/

@[expose] public section

namespace Boyd

open MvPolynomial OAI.NumberTheory.Transcendence
open scoped ComplexConjugate

lemma mem_qbar_iff (z : ℂ) : z ∈ qbar ↔ IsIntegral ℚ z :=
  mem_algebraicClosure_iff.trans isAlgebraic_iff_isIntegral

lemma conj_mem_qbar {z : ℂ} (hz : z ∈ qbar) : conj z ∈ qbar := by
  rw [mem_qbar_iff] at hz ⊢
  exact hz.map (Complex.conjAe.restrictScalars ℚ).toAlgHom

lemma norm_mem_qbar {z : ℂ} (hz : z ∈ qbar) : ((‖z‖ : ℝ) : ℂ) ∈ qbar := by
  rw [mem_qbar_iff]
  refine IsIntegral.of_pow (n := 2) two_pos ?_
  rw [← mem_qbar_iff, ← Complex.mul_conj']
  exact qbar.mul_mem hz (conj_mem_qbar hz)

lemma uniqueAlgEquiv_map_int (P : MvPolynomial (Fin 1) ℤ) :
    uniqueAlgEquiv ℂ (Fin 1) (map (Int.castRingHom ℂ) P) =
      (uniqueAlgEquiv ℤ (Fin 1) P).map (Int.castRingHom ℂ) := by
  have h : ((uniqueAlgEquiv ℂ (Fin 1) : MvPolynomial (Fin 1) ℂ →+* Polynomial ℂ).comp
      (map (Int.castRingHom ℂ))) =
      (Polynomial.mapRingHom (Int.castRingHom ℂ)).comp
        (uniqueAlgEquiv ℤ (Fin 1) : MvPolynomial (Fin 1) ℤ →+* Polynomial ℤ) := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
    · simp
    · simp
  exact RingHom.congr_fun h P

theorem mahlerMeasure_map_int_mem_qbar (p : Polynomial ℤ) (hp : p ≠ 0) :
    (((p.map (Int.castRingHom ℂ)).mahlerMeasure : ℝ) : ℂ) ∈ qbar := by
  set q := p.map (Int.castRingHom ℂ) with hq
  have hq0 : q ≠ 0 := (Polynomial.map_ne_zero_iff Int.cast_injective).mpr hp
  have hroot : ∀ a ∈ q.roots, a ∈ qbar := by
    intro a ha
    rw [mem_algebraicClosure_iff]
    refine ⟨p.map (Int.castRingHom ℚ), (Polynomial.map_ne_zero_iff Int.cast_injective).mpr hp, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have h := (Polynomial.mem_roots hq0).mp ha
    rw [hq, Polynomial.IsRoot, Polynomial.eval_map] at h
    convert h
    exact Subsingleton.elim _ _
  have hlead : q.leadingCoeff ∈ qbar := by
    rw [hq, Polynomial.leadingCoeff_map_of_injective Int.cast_injective]
    exact qbar.intCast_mem _
  rw [Polynomial.mahlerMeasure_eq_leadingCoeff_mul_prod_roots, Complex.ofReal_mul]
  refine qbar.mul_mem (norm_mem_qbar hlead) ?_
  change Complex.ofRealHom _ ∈ qbar
  rw [map_multiset_prod, Multiset.map_map]
  refine multiset_prod_mem _ fun c hc => ?_
  obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hc
  change ((max 1 ‖a‖ : ℝ) : ℂ) ∈ qbar
  rcases max_choice 1 ‖a‖ with h | h <;> rw [h]
  · simp
  · exact norm_mem_qbar (hroot a ha)

/-- The logarithmic Mahler measure of a nonzero integer polynomial in one variable is a logarithm
of an algebraic number. -/
theorem logMahlerMeasure_fin_one_mem_logSpace {P : MvPolynomial (Fin 1) ℤ} (hP : P ≠ 0) :
    ((logMahlerMeasure (map (Int.castRingHom ℂ) P) : ℝ) : ℂ) ∈ logSpace := by
  have hp : uniqueAlgEquiv ℤ (Fin 1) P ≠ 0 :=
    (map_ne_zero_iff _ (uniqueAlgEquiv ℤ (Fin 1)).injective).mpr hP
  have hq := (Polynomial.map_ne_zero_iff (Int.cast_injective (α := ℂ))
    (f := Int.castRingHom ℂ)).mpr hp
  rw [mem_logSpace, logMahlerMeasure_fin_one, uniqueAlgEquiv_map_int,
    Polynomial.logMahlerMeasure_eq_log_MahlerMeasure, ← Complex.ofReal_exp,
    Real.exp_log (Polynomial.mahlerMeasure_pos_of_ne_zero hq)]
  exact mahlerMeasure_map_int_mem_qbar _ hp

/-- `π` lies in every field containing all logarithms of algebraic numbers. -/
theorem pi_mem_of_logField_le {F : IntermediateField qbar ℂ} (hF : logField ≤ F) :
    (Real.pi : ℂ) ∈ F := by
  have h1 : (2 * Real.pi * Complex.I : ℂ) ∈ F := hF (mem_logField two_pi_I_mem_logSpace)
  have h2 : (2 * Complex.I : ℂ) ∈ qbar := by
    refine qbar.mul_mem (ofNat_mem qbar 2) ?_
    rw [mem_qbar_iff]
    refine IsIntegral.of_pow (n := 2) two_pos ?_
    rw [Complex.I_sq]
    exact isIntegral_one.neg
  have h3 : (2 * Complex.I : ℂ) ∈ F := F.algebraMap_mem ⟨_, h2⟩
  have h4 : (2 * Complex.I : ℂ) ≠ 0 := by simp
  have h5 : (Real.pi : ℂ) = 2 * Real.pi * Complex.I / (2 * Complex.I) := by
    field_simp
  rw [h5]
  exact F.div_mem h1 h3

end Boyd
