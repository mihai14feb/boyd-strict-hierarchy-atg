/-
Copyright (c) 2026 the authors of boyd-strict-hierarchy-atg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Boyd.MahlerDefs
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Analysis.SpecialFunctions.Integrals.PosLogEqCircleAverage

/-!
# Integrability of `log ‖P‖` on the torus and Jensen's formula in one variable

For every nonzero complex polynomial `P` in `n` variables, `log ‖P‖` is integrable on the unit
torus and `P` is nonzero almost everywhere there. In `n + 1` variables, integrating over the first
variable gives the univariate logarithmic Mahler measure of the slice polynomial.
-/

@[expose] public section

namespace Boyd

open MeasureTheory Set MvPolynomial

/-- Lebesgue measure on the unit interval. -/
noncomputable def unitM : Measure ℝ := volume.restrict (Icc 0 1)

instance : IsProbabilityMeasure unitM := ⟨by simp [unitM]⟩

/-- Lebesgue measure on the unit cube. -/
noncomputable def cubeM (n : ℕ) : Measure (Fin n → ℝ) := Measure.pi fun _ => unitM

instance (n : ℕ) : IsProbabilityMeasure (cubeM n) := by unfold cubeM; infer_instance

lemma cubeM_eq (n : ℕ) : cubeM n = volume.restrict (Icc (0 : Fin n → ℝ) 1) := by
  rw [← Set.pi_univ_Icc, volume_pi, Measure.restrict_pi_pi]
  rfl

lemma logMahlerMeasure_eq_integral_cubeM {n : ℕ} (P : MvPolynomial (Fin n) ℂ) :
    logMahlerMeasure P = ∫ θ, Real.log ‖eval (torusPoint θ) P‖ ∂cubeM n := by
  rw [cubeM_eq]
  rfl

/-- The point `exp (2 π i t)` of the unit circle. -/
noncomputable def circ (t : ℝ) : ℂ := Complex.exp (2 * Real.pi * t * Complex.I)

lemma circ_eq_circleMap (t : ℝ) : circ t = circleMap 0 1 (2 * Real.pi * t) := by
  simp [circ, circleMap]

@[fun_prop]
lemma continuous_circ : Continuous circ := by
  unfold circ
  fun_prop

@[simp]
lemma norm_circ (t : ℝ) : ‖circ t‖ = 1 := by
  rw [circ_eq_circleMap]
  simp

@[fun_prop]
lemma continuous_torusPoint {n : ℕ} : Continuous (torusPoint (n := n)) := by
  unfold torusPoint
  fun_prop

lemma torusPoint_cons {n : ℕ} (t : ℝ) (θ : Fin n → ℝ) :
    torusPoint (Fin.cons t θ : Fin (n + 1) → ℝ) = Fin.cons (circ t) (torusPoint θ) := by
  funext j
  refine Fin.cases ?_ (fun j => ?_) j <;> simp [torusPoint, circ]

/-! ## One variable -/

lemma integrable_log_norm_eval_circ (p : Polynomial ℂ) :
    Integrable (fun t => Real.log ‖p.eval (circ t)‖) unitM := by
  have h := (p.intervalIntegrable_mahlerMeasure).comp_mul_left (c := 2 * Real.pi)
  rw [zero_div, div_self (by positivity),
    intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one] at h
  simp_rw [circ_eq_circleMap]
  exact h

lemma integral_log_norm_eval_circ (p : Polynomial ℂ) :
    ∫ t, Real.log ‖p.eval (circ t)‖ ∂unitM = p.logMahlerMeasure := by
  simp_rw [circ_eq_circleMap]
  rw [unitM, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (zero_le_one' ℝ),
    intervalIntegral.integral_comp_mul_left (fun x => Real.log ‖p.eval (circleMap 0 1 x)‖)
      (mul_ne_zero two_ne_zero Real.pi_ne_zero)]
  simp [Polynomial.logMahlerMeasure_def, Real.circleAverage_def]

lemma ae_eval_circ_ne_zero {p : Polynomial ℂ} (hp : p ≠ 0) :
    ∀ᵐ t ∂unitM, p.eval (circ t) ≠ 0 := by
  have e : unitM = volume.restrict (Ico 0 1) := Measure.restrict_congr_set Ico_ae_eq_Icc.symm
  rw [e, ae_restrict_iff' measurableSet_Ico]
  have hinj : InjOn circ (Ico 0 1) := by
    intro s hs t ht hst
    have h := Complex.exp_eq_exp_iff_exists_int.mp hst
    obtain ⟨k, hk⟩ := h
    have hk' : s = t + k := by
      have h2 : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
      have : (s : ℂ) = t + k := by
        apply mul_left_cancel₀ h2
        linear_combination hk
      exact_mod_cast this
    have h1 : (k : ℝ) < 1 := by linarith [hs.2, ht.1]
    have h2 : (-1 : ℝ) < k := by linarith [hs.1, ht.2]
    have h1' : k < 1 := by exact_mod_cast h1
    have h2' : -1 < k := by exact_mod_cast h2
    obtain rfl : k = 0 := by omega
    simpa using hk'
  have hfin : (Ico (0 : ℝ) 1 ∩ circ ⁻¹' {z | p.eval z = 0}).Finite := by
    refine Set.Finite.of_finite_image (f := circ) ?_ (hinj.mono inter_subset_left)
    refine (p.roots.finite_toSet).subset ?_
    rintro _ ⟨t, ⟨-, ht⟩, rfl⟩
    exact (Polynomial.mem_roots hp).mpr ht
  refine (measure_mono_null ?_ (hfin.measure_zero volume))
  intro t ht
  simp only [mem_compl_iff, mem_ofPred_eq, Classical.not_imp, not_not] at ht
  exact ht

/-- `L¹` bound for `log ‖p‖` on the circle in terms of a sup bound and the leading coefficient. -/
lemma integral_abs_log_norm_eval_circ_le {p : Polynomial ℂ} (hp : p ≠ 0) {M : ℝ} (hM : 1 ≤ M)
    (h : ∀ t, ‖p.eval (circ t)‖ ≤ M) :
    ∫ t, ‖Real.log ‖p.eval (circ t)‖‖ ∂unitM ≤
      2 * Real.log M + |Real.log ‖p.leadingCoeff‖| := by
  have hi := integrable_log_norm_eval_circ p
  have hlow : Real.log ‖p.leadingCoeff‖ ≤ p.logMahlerMeasure := by
    rw [Polynomial.logMahlerMeasure_eq_log_MahlerMeasure]
    exact Real.log_le_log (norm_pos_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hp))
      p.leadingCoeff_le_mahlerMeasure
  have key (t : ℝ) : ‖Real.log ‖p.eval (circ t)‖‖ ≤
      2 * Real.log M - Real.log ‖p.eval (circ t)‖ := by
    have hM0 : 0 ≤ Real.log M := Real.log_nonneg hM
    have hle : Real.log ‖p.eval (circ t)‖ ≤ Real.log M := by
      rcases eq_or_ne (p.eval (circ t)) 0 with h0 | h0
      · simpa [h0] using hM0
      · exact Real.log_le_log (norm_pos_iff.mpr h0) (h t)
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  calc
    _ ≤ ∫ t, (2 * Real.log M - Real.log ‖p.eval (circ t)‖) ∂unitM :=
      integral_mono hi.norm ((integrable_const _).sub hi) key
    _ = 2 * Real.log M - p.logMahlerMeasure := by
      rw [integral_sub (integrable_const _) hi, integral_log_norm_eval_circ]
      simp
    _ ≤ _ := by linarith [neg_abs_le (Real.log ‖p.leadingCoeff‖)]

/-! ## Splitting off the first variable -/

/-- Coordinates `(θ, t) ↦ (t, θ)` on the cube. -/
noncomputable def splitE (n : ℕ) : ((Fin n → ℝ) × ℝ) ≃ᵐ (Fin (n + 1) → ℝ) :=
  MeasurableEquiv.prodComm.trans (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0).symm

lemma splitE_apply {n : ℕ} (q : (Fin n → ℝ) × ℝ) :
    splitE n q = (Fin.cons q.2 q.1 : Fin (n + 1) → ℝ) :=
  Fin.insertNth_zero' q.2 q.1

lemma mp_splitE (n : ℕ) :
    MeasurePreserving (splitE n) ((cubeM n).prod unitM) (cubeM (n + 1)) :=
  ((measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => unitM) 0).symm).comp
    Measure.measurePreserving_swap

/-- The polynomial in the first variable obtained by fixing the others on the torus. -/
noncomputable def slice {n : ℕ} (P : MvPolynomial (Fin (n + 1)) ℂ) (θ : Fin n → ℝ) :
    Polynomial ℂ :=
  (finSuccEquiv ℂ n P).map (eval (torusPoint θ))

lemma eval_torusPoint_splitE {n : ℕ} (P : MvPolynomial (Fin (n + 1)) ℂ) (θ : Fin n → ℝ) (t : ℝ) :
    eval (torusPoint (splitE n (θ, t))) P = (slice P θ).eval (circ t) := by
  rw [splitE_apply, torusPoint_cons, eval_eq_eval_mv_eval']
  rfl

lemma continuous_eval_torusPoint {n : ℕ} (P : MvPolynomial (Fin n) ℂ) :
    Continuous (fun θ => eval (torusPoint θ) P) :=
  (MvPolynomial.continuous_eval P).comp continuous_torusPoint

lemma exists_bound {n : ℕ} (P : MvPolynomial (Fin n) ℂ) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ θ, ‖eval (torusPoint θ) P‖ ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Fin n → ℂ) 1).exists_bound_of_continuousOn
    (MvPolynomial.continuous_eval P).continuousOn
  refine ⟨max 1 M, le_max_left _ _, fun θ => (hM _ ?_).trans (le_max_right _ _)⟩
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
  exact fun j => (norm_torusPoint θ j).le

lemma measurable_log_norm_eval {n : ℕ} (P : MvPolynomial (Fin n) ℂ) :
    Measurable (fun θ => Real.log ‖eval (torusPoint θ) P‖) :=
  Real.measurable_log.comp (continuous_eval_torusPoint P).norm.measurable

lemma slice_leadingCoeff {n : ℕ} {P : MvPolynomial (Fin (n + 1)) ℂ} {θ : Fin n → ℝ}
    (h : eval (torusPoint θ) (finSuccEquiv ℂ n P).leadingCoeff ≠ 0) :
    (slice P θ).leadingCoeff = eval (torusPoint θ) (finSuccEquiv ℂ n P).leadingCoeff :=
  Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero _ h

/-- A nonzero polynomial is almost everywhere nonzero on the torus and `log ‖P‖` is integrable. -/
theorem ae_ne_zero_and_integrable {n : ℕ} {P : MvPolynomial (Fin n) ℂ} (hP : P ≠ 0) :
    (∀ᵐ θ ∂cubeM n, eval (torusPoint θ) P ≠ 0) ∧
      Integrable (fun θ => Real.log ‖eval (torusPoint θ) P‖) (cubeM n) := by
  induction n with
  | zero =>
    obtain ⟨c, rfl⟩ := C_surjective (Fin 0) P
    have hc : c ≠ 0 := fun h => hP (by simp [h])
    simp [hc]
  | succ n ih =>
    have hq : (finSuccEquiv ℂ n P).leadingCoeff ≠ 0 := by
      rw [Polynomial.leadingCoeff_ne_zero]
      exact (map_ne_zero_iff _ (finSuccEquiv ℂ n).injective).mpr hP
    obtain ⟨h1, h2⟩ := ih hq
    have hs {θ} (h : eval (torusPoint θ) (finSuccEquiv ℂ n P).leadingCoeff ≠ 0) :
        slice P θ ≠ 0 := by
      rw [← Polynomial.leadingCoeff_ne_zero, slice_leadingCoeff h]
      exact h
    constructor
    · have hm : MeasurableSet {θ | eval (torusPoint θ) P ≠ 0} :=
        (isOpen_ne.preimage (continuous_eval_torusPoint P)).measurableSet
      rw [← (mp_splitE n).map_eq, ae_map_iff (splitE n).measurable.aemeasurable hm]
      refine (Measure.ae_prod_iff_ae_ae ((splitE n).measurable hm)).mpr ?_
      filter_upwards [h1] with θ hθ
      simp_rw [eval_torusPoint_splitE]
      exact ae_eval_circ_ne_zero (hs hθ)
    · obtain ⟨M, hM1, hM⟩ := exists_bound P
      rw [← (mp_splitE n).integrable_comp_emb (splitE n).measurableEmbedding]
      have hme : Measurable ((fun θ => Real.log ‖eval (torusPoint θ) P‖) ∘ splitE n) :=
        (measurable_log_norm_eval P).comp (splitE n).measurable
      rw [integrable_prod_iff hme.aestronglyMeasurable]
      simp only [Function.comp_apply, eval_torusPoint_splitE]
      refine ⟨.of_forall fun θ => integrable_log_norm_eval_circ _, ?_⟩
      refine Integrable.mono' ((integrable_const (2 * Real.log M)).add h2.abs) ?_ ?_
      · have := hme.aestronglyMeasurable (μ := (cubeM n).prod unitM) |>.norm.integral_prod_right'
        simpa only [Function.comp_apply, eval_torusPoint_splitE] using this
      · filter_upwards [h1] with θ hθ
        rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
        have := integral_abs_log_norm_eval_circ_le (hs hθ) hM1 (fun t => by
          rw [← eval_torusPoint_splitE]
          exact hM _)
        rwa [slice_leadingCoeff hθ] at this

theorem integrable_log_norm_eval {n : ℕ} {P : MvPolynomial (Fin n) ℂ} (hP : P ≠ 0) :
    Integrable (fun θ => Real.log ‖eval (torusPoint θ) P‖) (cubeM n) :=
  (ae_ne_zero_and_integrable hP).2

theorem ae_eval_ne_zero {n : ℕ} {P : MvPolynomial (Fin n) ℂ} (hP : P ≠ 0) :
    ∀ᵐ θ ∂cubeM n, eval (torusPoint θ) P ≠ 0 :=
  (ae_ne_zero_and_integrable hP).1

/-- **Jensen's formula in the first variable.** -/
theorem logMahlerMeasure_eq_integral_slice {n : ℕ} {P : MvPolynomial (Fin (n + 1)) ℂ}
    (hP : P ≠ 0) :
    logMahlerMeasure P = ∫ θ, (slice P θ).logMahlerMeasure ∂cubeM n := by
  have hi := integrable_log_norm_eval hP
  rw [← (mp_splitE n).integrable_comp_emb (splitE n).measurableEmbedding] at hi
  rw [logMahlerMeasure_eq_integral_cubeM,
    ← (mp_splitE n).integral_comp (splitE n).measurableEmbedding]
  refine (integral_prod _ hi).trans ?_
  simp only [Function.comp_apply, eval_torusPoint_splitE, integral_log_norm_eval_circ]

theorem integrable_slice {n : ℕ} {P : MvPolynomial (Fin (n + 1)) ℂ} (hP : P ≠ 0) :
    Integrable (fun θ => (slice P θ).logMahlerMeasure) (cubeM n) := by
  have hi := integrable_log_norm_eval hP
  rw [← (mp_splitE n).integrable_comp_emb (splitE n).measurableEmbedding] at hi
  refine hi.integral_prod_left.congr (.of_forall fun θ => ?_)
  simp only [Function.comp_apply, eval_torusPoint_splitE, integral_log_norm_eval_circ]

/-! ## Renaming variables -/

theorem logMahlerMeasure_rename_succ {n : ℕ} (P : MvPolynomial (Fin n) ℂ) :
    logMahlerMeasure (rename Fin.succ P) = logMahlerMeasure P := by
  rw [logMahlerMeasure_eq_integral_cubeM, logMahlerMeasure_eq_integral_cubeM,
    ← (mp_splitE n).integral_comp (splitE n).measurableEmbedding]
  have e (q : (Fin n → ℝ) × ℝ) : Real.log ‖eval (torusPoint (splitE n q)) (rename Fin.succ P)‖ =
      (fun θ => Real.log ‖eval (torusPoint θ) P‖) q.1 := by
    rw [splitE_apply, torusPoint_cons, eval_rename]
    rfl
  simp_rw [e]
  rw [integral_fun_fst (μ := cubeM n) (ν := unitM) (fun θ => Real.log ‖eval (torusPoint θ) P‖)]
  simp

theorem logMahlerMeasure_rename_equiv {n : ℕ} (e : Fin n ≃ Fin n) (P : MvPolynomial (Fin n) ℂ) :
    logMahlerMeasure (rename e P) = logMahlerMeasure P := by
  rw [logMahlerMeasure_eq_integral_cubeM, logMahlerMeasure_eq_integral_cubeM]
  have hm : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) e)
      (cubeM n) (cubeM n) := measurePreserving_piCongrLeft (fun _ => unitM) e
  rw [← hm.integral_comp (MeasurableEquiv.measurableEmbedding _)]
  congr 1
  funext θ
  rw [eval_rename]
  congr 4
  funext j
  simp [torusPoint, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply]

end Boyd
