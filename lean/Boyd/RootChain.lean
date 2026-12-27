/-
Copyright (c) 2026 the authors of boyd-strict-hierarchy-atg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Boyd.RootSlices
public import Boyd.PiDensity

/-!
# The root part of a Mahler measure is a sum of Kontsevich–Zagier integrals

For a nonzero integer polynomial `P` in `n + 1` variables,
`2 πⁿ ∫ ∑_α log⁺ |α| dθ = ∑_{k = 1}^{D} ∫_{rootSetFin k} dy / (y₀ ∏ (1 + y_{j+1}²))`,
and every term on the right is a Kontsevich–Zagier integral in `n + 1` variables.
-/

@[expose] public section

namespace Boyd

open MeasureTheory Set MvPolynomial OAI.NumberTheory.Transcendence

variable {n : ℕ}

/-- The integrand on `ℝ × ℝⁿ`. -/
noncomputable def hInt (x : ℝ × (Fin n → ℝ)) : ℝ := 1 / (x.1 * ∏ j : Fin n, (1 + x.2 j ^ 2))

lemma kzIntegrand_eq (y : Fin (n + 1) → ℝ) : kzIntegrand y = hInt (splitT n y) := rfl

lemma measurable_hInt : Measurable (hInt (n := n)) := by
  unfold hInt
  fun_prop

lemma ofReal_cauchy_prod_mul (s : Fin n → ℝ) {t : ℝ} (_ht : 0 < t) :
    (∏ j, ENNReal.ofReal (cauchyDensity (s j))) * ENNReal.ofReal t⁻¹ =
      ENNReal.ofReal (Real.pi⁻¹) ^ n * ENNReal.ofReal (hInt (t, s)) := by
  have hp := Real.pi_pos
  have e1 : ∀ j, ENNReal.ofReal (cauchyDensity (s j)) =
      ENNReal.ofReal Real.pi⁻¹ * ENNReal.ofReal (1 + s j ^ 2)⁻¹ := fun j => by
    rw [← ENNReal.ofReal_mul (by positivity), cauchyDensity, one_div, mul_inv]
  have hpos : ∀ j, 0 ≤ (1 + s j ^ 2)⁻¹ := fun j => by positivity
  simp_rw [e1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [mul_assoc, ← ENNReal.ofReal_prod_of_nonneg fun j _ => hpos j, ← ENNReal.ofReal_mul
    (Finset.prod_nonneg fun j _ => hpos j), hInt]
  congr 2
  rw [one_div, mul_inv, Finset.prod_inv_distrib, mul_comm]

variable [Geo.SA.QE]

/-- The integral of the root sums in terms of the root-count sets, as extended reals. -/
theorem ofReal_rootSum_integral {P : MvPolynomial (Fin (n + 1)) ℤ} (hP : P ≠ 0) :
    ENNReal.ofReal (2 * Real.pi ^ n *
        ∫ θ, rootSum (slice (map (Int.castRingHom ℂ) P) θ) ∂cubeM n) =
      ∑ k ∈ Finset.Icc 1 (dZ P), ∫⁻ y, (rootSetFin (dZ P) (cZ P) k).indicator
        (fun y => ENNReal.ofReal (kzIntegrand y)) y := by
  set Pc := map (Int.castRingHom ℂ) P with hPc
  have hPc0 : Pc ≠ 0 := (map_ne_zero_iff _ (map_injective _ Int.cast_injective)).mpr hP
  set G : (Fin n → ℝ) → ENNReal := fun s => ∑ k ∈ Finset.Icc 1 (dZ P),
    ∫⁻ t, (rootSet (dZ P) (cZ P) k).indicator (fun x => ENNReal.ofReal x.1⁻¹) (t, s) with hG_def
  have hind (k : ℕ) : Measurable ((rootSet (dZ P) (cZ P) k).indicator
      (fun x : ℝ × (Fin n → ℝ) => ENNReal.ofReal x.1⁻¹)) :=
    (measurable_inv.ennreal_ofReal.comp measurable_fst).indicator (measurableSet_rootSet _ _ k)
  have hG : Measurable G :=
    Finset.measurable_sum _ fun k _ => (hind k).lintegral_prod_left'
  -- 1. the integral as a lower integral
  have hint := integrable_rootSum hPc0
  have hnn : 0 ≤ᵐ[cubeM n] fun θ => 2 * rootSum (slice Pc θ) :=
    .of_forall fun θ => mul_nonneg zero_le_two (rootSum_nonneg _)
  have h1 : ENNReal.ofReal (2 * Real.pi ^ n * ∫ θ, rootSum (slice Pc θ) ∂cubeM n) =
      ENNReal.ofReal (Real.pi ^ n) * ∫⁻ θ, ENNReal.ofReal (2 * rootSum (slice Pc θ)) ∂cubeM n := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hint.const_mul 2) hnn, integral_const_mul,
      ← ENNReal.ofReal_mul (by positivity)]
    ring_nf
  -- 2. Cayley coordinates, almost everywhere
  have hIoo : ∀ᵐ θ ∂cubeM n, ∀ j, θ j ∈ Ioo (0 : ℝ) 1 := by
    have h0 : ∀ᵐ x ∂unitM, x ∈ Ioo (0 : ℝ) 1 := by
      rw [unitM, ← Measure.restrict_congr_set Ioo_ae_eq_Icc]
      exact ae_restrict_mem measurableSet_Ioo
    exact ae_all_iff.mpr fun j =>
      (measurePreserving_eval (fun _ : Fin n => unitM) j).quasiMeasurePreserving.ae h0
  have h2 : ∫⁻ θ, ENNReal.ofReal (2 * rootSum (slice Pc θ)) ∂cubeM n =
      ∫⁻ θ, G (fun j => cayTan (θ j)) ∂cubeM n := by
    refine lintegral_congr_ae ?_
    filter_upwards [hIoo, ae_eval_ne_zero (leadP_ne_zero hPc0)] with θ hθ hl
    rw [hPc, slice_eq_qpoly P hθ]
    rw [hPc, eval_leadP_eq P hθ] at hl
    exact ofReal_two_rootSum_eq hl
  -- 3. the Cauchy law
  have hmp : MeasurePreserving (fun (θ : Fin n → ℝ) j => cayTan (θ j)) (cubeM n)
      (Measure.pi fun _ => cauchyM) :=
    measurePreserving_pi _ _ fun _ => measurePreserving_cayTan
  have hρ : Measurable fun s : ℝ => ENNReal.ofReal (cauchyDensity s) :=
    continuous_cauchyDensity.measurable.ennreal_ofReal
  have : SigmaFinite ((volume : Measure ℝ).withDensity fun s => ENNReal.ofReal (cauchyDensity s)) :=
    (inferInstance : SigmaFinite cauchyM)
  have hρP : Measurable fun s : Fin n → ℝ => ∏ j, ENNReal.ofReal (cauchyDensity (s j)) :=
    Finset.measurable_prod _ fun j _ => hρ.comp (measurable_pi_apply j)
  have h3 : ∫⁻ θ, G (fun j => cayTan (θ j)) ∂cubeM n =
      ∫⁻ s, (∏ j, ENNReal.ofReal (cauchyDensity (s j))) * G s := by
    rw [hmp.lintegral_comp hG, cauchyM, pi_withDensity hρ,
      lintegral_withDensity_eq_lintegral_mul _ hρP hG]
    rfl
  -- 4. expand and change to the coordinates of `ℝ^(n+1)`
  have hsplit : MeasurePreserving (splitT n) (volume : Measure (Fin (n + 1) → ℝ))
      ((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ))) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => (volume : Measure ℝ)) 0
  have hH (k : ℕ) : Measurable ((rootSet (dZ P) (cZ P) k).indicator
      (fun x : ℝ × (Fin n → ℝ) => ENNReal.ofReal (hInt x))) :=
    measurable_hInt.ennreal_ofReal.indicator (measurableSet_rootSet _ _ k)
  have h4 (k : ℕ) : ∫⁻ s, (∏ j, ENNReal.ofReal (cauchyDensity (s j))) *
      ∫⁻ t, (rootSet (dZ P) (cZ P) k).indicator (fun x => ENNReal.ofReal x.1⁻¹) (t, s) =
      ENNReal.ofReal (Real.pi⁻¹) ^ n * ∫⁻ y, (rootSetFin (dZ P) (cZ P) k).indicator
        (fun y => ENNReal.ofReal (kzIntegrand y)) y := by
    have e1 : ∀ s : Fin n → ℝ, (∏ j, ENNReal.ofReal (cauchyDensity (s j))) *
        ∫⁻ t, (rootSet (dZ P) (cZ P) k).indicator (fun x => ENNReal.ofReal x.1⁻¹) (t, s) =
        ENNReal.ofReal (Real.pi⁻¹) ^ n * ∫⁻ t, (rootSet (dZ P) (cZ P) k).indicator
          (fun x => ENNReal.ofReal (hInt x)) (t, s) := fun s => by
      rw [← lintegral_const_mul' _ _ (ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top),
        ← lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)]
      refine lintegral_congr fun t => ?_
      by_cases hm : (t, s) ∈ rootSet (dZ P) (cZ P) k
      · rw [indicator_of_mem hm, indicator_of_mem hm]
        exact ofReal_cauchy_prod_mul s (zero_lt_one.trans hm.1)
      · rw [indicator_of_notMem hm, indicator_of_notMem hm, mul_zero, mul_zero]
    have e2 : ∫⁻ y, (rootSetFin (dZ P) (cZ P) k).indicator
        (fun y => ENNReal.ofReal (kzIntegrand y)) y =
        ∫⁻ x, (rootSet (dZ P) (cZ P) k).indicator (fun x => ENNReal.ofReal (hInt x)) x
          ∂((volume : Measure ℝ).prod volume) := by
      rw [← hsplit.lintegral_comp (hH k)]
      rfl
    simp_rw [e1]
    rw [lintegral_const_mul _ ((hH k).lintegral_prod_left'), e2, lintegral_prod _
      (hH k).aemeasurable, lintegral_lintegral_swap (f := fun t s =>
        (rootSet (dZ P) (cZ P) k).indicator (fun x => ENNReal.ofReal (hInt x)) (t, s))
        (hH k).aemeasurable]
  have h5 : ENNReal.ofReal (Real.pi ^ n) * ENNReal.ofReal (Real.pi⁻¹) ^ n = 1 := by
    rw [← ENNReal.ofReal_pow (inv_nonneg.mpr Real.pi_pos.le), ← ENNReal.ofReal_mul
      (by positivity), ← mul_pow, mul_inv_cancel₀ Real.pi_ne_zero, one_pow, ENNReal.ofReal_one]
  rw [h1, h2, h3]
  simp_rw [hG_def, Finset.mul_sum]
  have hm (k : ℕ) : Measurable fun s : Fin n → ℝ => (∏ j, ENNReal.ofReal (cauchyDensity (s j))) *
      ∫⁻ t, (rootSet (dZ P) (cZ P) k).indicator (fun x => ENNReal.ofReal x.1⁻¹) (t, s) :=
    hρP.mul (hind k).lintegral_prod_left'
  rw [lintegral_finsetSum _ fun k _ => hm k, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [h4 k, ← mul_assoc, h5, one_mul]

/-- **The root part is a sum of Kontsevich–Zagier integrals in `n + 1` variables.** -/
theorem rootSum_integral_kz {P : MvPolynomial (Fin (n + 1)) ℤ} (hP : P ≠ 0) :
    ∃ v : ℕ → ℝ, (∀ k, KZ.IsRealPeriodIn (n + 1) (v k)) ∧
      2 * Real.pi ^ n * ∫ θ, rootSum (slice (map (Int.castRingHom ℂ) P) θ) ∂cubeM n =
        ∑ k ∈ Finset.Icc 1 (dZ P), v k := by
  have hE := ofReal_rootSum_integral hP
  have hmeas (k : ℕ) := measurableSet_rootSetFin (dZ P) (cZ P) k
  have hkz : Measurable (kzIntegrand (n := n)) := measurable_hInt.comp (splitT n).measurable
  have hfin (k : ℕ) (hk : k ∈ Finset.Icc 1 (dZ P)) :
      ∫⁻ y, (rootSetFin (dZ P) (cZ P) k).indicator (fun y => ENNReal.ofReal (kzIntegrand y)) y
        ≠ ⊤ := by
    have htot : ∑ k ∈ Finset.Icc 1 (dZ P), ∫⁻ y, (rootSetFin (dZ P) (cZ P) k).indicator
        (fun y => ENNReal.ofReal (kzIntegrand y)) y ≠ ⊤ := hE ▸ ENNReal.ofReal_ne_top
    refine ne_top_of_le_ne_top htot ?_
    exact Finset.single_le_sum (f := fun k => ∫⁻ y, (rootSetFin (dZ P) (cZ P) k).indicator
      (fun y => ENNReal.ofReal (kzIntegrand y)) y) (fun _ _ => zero_le) hk
  have hnn (k : ℕ) : ∀ y ∈ rootSetFin (dZ P) (cZ P) k, 0 ≤ kzIntegrand y := fun y hy => by
    have h1 : 1 < y 0 := hy.1
    unfold kzIntegrand
    have : 0 < ∏ j : Fin n, (1 + y j.succ ^ 2) := Finset.prod_pos fun j _ => by positivity
    positivity
  let v : ℕ → ℝ := fun k => if k ∈ Finset.Icc 1 (dZ P) then
    ∫ y in rootSetFin (dZ P) (cZ P) k, kzIntegrand y else 0
  have hint (k : ℕ) (hk : k ∈ Finset.Icc 1 (dZ P)) :
      IntegrableOn kzIntegrand (rootSetFin (dZ P) (cZ P) k) := by
    refine ⟨hkz.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal ((ae_restrict_iff' (hmeas k)).mpr (.of_forall (hnn k))),
      ← lintegral_indicator (hmeas k)]
    exact lt_top_iff_ne_top.mpr (hfin k hk)
  have hv (k : ℕ) (hk : k ∈ Finset.Icc 1 (dZ P)) :
      ENNReal.ofReal (v k) = ∫⁻ y, (rootSetFin (dZ P) (cZ P) k).indicator
        (fun y => ENNReal.ofReal (kzIntegrand y)) y := by
    simp only [v, hk, ↓reduceIte]
    rw [ofReal_integral_eq_lintegral_ofReal (hint k hk)
      ((ae_restrict_iff' (hmeas k)).mpr (.of_forall (hnn k))), lintegral_indicator (hmeas k)]
  have hv0 (k : ℕ) : 0 ≤ v k := by
    simp only [v]
    split_ifs
    · exact setIntegral_nonneg (hmeas k) (hnn k)
    · exact le_rfl
  refine ⟨v, fun k => ?_, ?_⟩
  · by_cases hk : k ∈ Finset.Icc 1 (dZ P)
    · simp only [v, hk, ↓reduceIte]
      exact isRealPeriodIn_rootSetFin _ _ k (hint k hk)
    · simp only [v, hk, ↓reduceIte]
      exact ⟨⟨[], 0, 1⟩, ⟨one_ne_zero, by simp [KZ.Presentation.domain]⟩,
        by simp [KZ.Presentation.value, KZ.Presentation.domain]⟩
  · have hsum : ENNReal.ofReal (∑ k ∈ Finset.Icc 1 (dZ P), v k) =
        ∑ k ∈ Finset.Icc 1 (dZ P), ∫⁻ y, (rootSetFin (dZ P) (cZ P) k).indicator
          (fun y => ENNReal.ofReal (kzIntegrand y)) y := by
      rw [ENNReal.ofReal_sum_of_nonneg fun k _ => hv0 k]
      exact Finset.sum_congr rfl fun k hk => hv k hk
    rw [← hsum] at hE
    have h0 : 0 ≤ 2 * Real.pi ^ n *
        ∫ θ, rootSum (slice (map (Int.castRingHom ℂ) P) θ) ∂cubeM n :=
      mul_nonneg (by positivity) (integral_nonneg fun θ => rootSum_nonneg _)
    exact (ENNReal.ofReal_eq_ofReal_iff h0 (Finset.sum_nonneg fun k _ => hv0 k)).mp hE

end Boyd
