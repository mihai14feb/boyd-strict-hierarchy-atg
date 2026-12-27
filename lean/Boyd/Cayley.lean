/-
Copyright (c) 2026 the authors of boyd-strict-hierarchy-atg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Boyd.TorusJensen
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# The Cayley parametrization of the unit circle

If `t` is uniform on `[0, 1]`, then `s = tan (π (t - 1/2))` has the Cauchy law `ds / (π (1 + s²))`,
and `exp (2 π i t) = (1 + i s) / (i s - 1)`. This turns integrals over the torus into integrals of
rational functions over `ℝⁿ`.
-/

@[expose] public section

namespace Boyd

open MeasureTheory Set

/-- The Cauchy density `1 / (π (1 + s²))`. -/
noncomputable def cauchyDensity (s : ℝ) : ℝ := 1 / (Real.pi * (1 + s ^ 2))

lemma cauchyDensity_pos (s : ℝ) : 0 < cauchyDensity s := by
  unfold cauchyDensity
  positivity

lemma continuous_cauchyDensity : Continuous cauchyDensity := by
  unfold cauchyDensity
  exact continuous_const.div (by fun_prop) fun s => by positivity

/-- The Cauchy law. -/
noncomputable def cauchyM : Measure ℝ :=
  volume.withDensity fun s => ENNReal.ofReal (cauchyDensity s)

/-- The parameter `tan (π (t - 1/2))`. -/
noncomputable def cayTan (t : ℝ) : ℝ := Real.tan (Real.pi * (t - 1 / 2))

/-- The Cayley map `s ↦ (1 + i s) / (i s - 1)` onto the unit circle minus `1`. -/
noncomputable def cay (s : ℝ) : ℂ := (1 + s * Complex.I) / (s * Complex.I - 1)

lemma measurable_cayTan : Measurable cayTan := by
  have : Measurable fun t : ℝ =>
      Real.sin (Real.pi * (t - 1 / 2)) / Real.cos (Real.pi * (t - 1 / 2)) := by fun_prop
  have e : cayTan = fun t : ℝ =>
      Real.sin (Real.pi * (t - 1 / 2)) / Real.cos (Real.pi * (t - 1 / 2)) := by
    funext t
    rw [cayTan, Real.tan_eq_sin_div_cos]
  rw [e]
  exact this

private noncomputable def psi (s : ℝ) : ℝ := Real.arctan s / Real.pi + 1 / 2

private lemma hasDerivAt_psi (s : ℝ) : HasDerivAt psi (cauchyDensity s) s := by
  have h := ((Real.hasDerivAt_arctan s).div_const Real.pi).add_const (1 / 2 : ℝ)
  have e : cauchyDensity s = 1 / (1 + s ^ 2) / Real.pi := by
    unfold cauchyDensity
    have := Real.pi_pos
    field_simp
  rw [e]
  exact h

private lemma psi_injective : Function.Injective psi := by
  intro a b h
  have hp := Real.pi_ne_zero
  unfold psi at h
  exact Real.arctan_injective ((div_left_inj' hp).mp (add_right_cancel h))

private lemma cayTan_psi (s : ℝ) : cayTan (psi s) = s := by
  rw [cayTan, psi, show Real.pi * (Real.arctan s / Real.pi + 1 / 2 - 1 / 2) = Real.arctan s by
    field_simp; ring, Real.tan_arctan]

private lemma image_psi : psi '' univ = Ioo 0 1 := by
  ext t
  have hp := Real.pi_pos
  constructor
  · rintro ⟨s, -, rfl⟩
    have h1 := Real.neg_pi_div_two_lt_arctan s
    have h2 := Real.arctan_lt_pi_div_two s
    constructor
    · rw [psi]
      have : -(1 / 2 : ℝ) < Real.arctan s / Real.pi := by
        rw [lt_div_iff₀ hp]
        linarith
      linarith
    · rw [psi]
      have : Real.arctan s / Real.pi < 1 / 2 := by
        rw [div_lt_iff₀ hp]
        linarith
      linarith
  · rintro ⟨h1, h2⟩
    refine ⟨cayTan t, trivial, ?_⟩
    have h3 : -(Real.pi / 2) < Real.pi * (t - 1 / 2) := by nlinarith
    have h4 : Real.pi * (t - 1 / 2) < Real.pi / 2 := by nlinarith
    rw [psi, cayTan, Real.arctan_tan h3 h4]
    field_simp
    ring

/-- **The Cauchy law** of `tan (π (t - 1/2))` for `t` uniform on `[0, 1]`. -/
theorem measurePreserving_cayTan : MeasurePreserving cayTan unitM cauchyM := by
  refine ⟨measurable_cayTan, Measure.ext_of_lintegral _ fun g hg => ?_⟩
  rw [lintegral_map hg measurable_cayTan, unitM,
    Measure.restrict_congr_set (Ioo_ae_eq_Icc (a := (0 : ℝ)) (b := 1)).symm, ← image_psi,
    lintegral_image_eq_lintegral_abs_deriv_mul MeasurableSet.univ
      (fun s _ => (hasDerivAt_psi s).hasDerivWithinAt) psi_injective.injOn, setLIntegral_univ,
    cauchyM, lintegral_withDensity_eq_lintegral_mul _
      continuous_cauchyDensity.measurable.ennreal_ofReal hg]
  refine lintegral_congr fun s => ?_
  simp only [cayTan_psi, abs_of_pos (cauchyDensity_pos s), Pi.mul_apply]

instance : IsProbabilityMeasure cauchyM := by
  rw [← measurePreserving_cayTan.map_eq]
  exact (Measure.isProbabilityMeasure_map_iff measurable_cayTan.aemeasurable).mpr inferInstance

/-- On `(0, 1)` the circle point is the Cayley image of the parameter. -/
theorem circ_eq_cay {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : circ t = cay (cayTan t) := by
  set φ := Real.pi * (t - 1 / 2) with hφ
  have hc : Real.cos φ ≠ 0 := by
    refine (Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩).ne'
    · rw [hφ]; nlinarith [ht.1, Real.pi_pos]
    · rw [hφ]; nlinarith [ht.2, Real.pi_pos]
  have hcC : Complex.cos φ ≠ 0 := by
    rw [← Complex.ofReal_cos]
    exact_mod_cast hc
  have hden : (Real.tan φ : ℂ) * Complex.I - 1 ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
  have e : circ t = -(Complex.cos φ + Complex.sin φ * Complex.I) ^ 2 := by
    have h2 : (2 * Real.pi * t * Complex.I : ℂ) = (φ * Complex.I + φ * Complex.I) +
        Real.pi * Complex.I := by
      rw [hφ]
      push_cast
      ring
    rw [circ, h2, Complex.exp_add, Complex.exp_add, Complex.exp_mul_I, Complex.exp_pi_mul_I]
    ring
  have hcs : Complex.cos φ ^ 2 + Complex.sin φ ^ 2 = 1 := Complex.cos_sq_add_sin_sq _
  have key : circ t * (Complex.sin φ * Complex.I - Complex.cos φ) =
      Complex.cos φ + Complex.sin φ * Complex.I := by
    rw [e]
    linear_combination (Complex.cos φ + Complex.sin φ * Complex.I) * hcs -
      (Complex.cos φ + Complex.sin φ * Complex.I) * Complex.sin φ ^ 2 * Complex.I_sq
  rw [cay, cayTan, ← hφ, eq_div_iff hden, Real.tan_eq_sin_div_cos]
  push_cast
  field_simp
  linear_combination key

end Boyd
