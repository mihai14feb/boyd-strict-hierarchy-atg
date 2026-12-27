/-
Copyright (c) 2026 the authors of boyd-strict-hierarchy-atg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Boyd.RootIntegral
public import Boyd.RootSetSA

/-!
# Slices in Cayley coordinates

For an integer polynomial `P` in `n + 1` variables, the slice of `P` over a torus point with
coordinates in `(0, 1)` is the polynomial `qpoly P s` with coefficients `c_j (cay s)`, where
`c_j` are the integer coefficient polynomials of `P` in the first variable and `s = tan (π (θ - 1/2))`.
Its root sum is a sum over `k` of integrals of indicators of the semialgebraic sets `rootSet`.
-/

@[expose] public section

namespace Boyd

open MeasureTheory Set MvPolynomial OAI.NumberTheory.Transcendence

variable {n : ℕ}

/-- The coefficient polynomials in the first variable. -/
noncomputable abbrev cZ (P : MvPolynomial (Fin (n + 1)) ℤ) (j : ℕ) : MvPolynomial (Fin n) ℤ :=
  (finSuccEquiv ℤ n P).coeff j

/-- The degree in the first variable. -/
noncomputable abbrev dZ (P : MvPolynomial (Fin (n + 1)) ℤ) : ℕ := (finSuccEquiv ℤ n P).natDegree

/-- The Cayley point. -/
noncomputable def cayPt (s : Fin n → ℝ) : Fin n → ℂ := fun l => cay (s l)

/-- The slice in Cayley coordinates. -/
noncomputable def qpoly (P : MvPolynomial (Fin (n + 1)) ℤ) (s : Fin n → ℝ) : Polynomial ℂ :=
  (finSuccEquiv ℤ n P).map (eval₂Hom (Int.castRingHom ℂ) (cayPt s))

lemma qpoly_coeff (P : MvPolynomial (Fin (n + 1)) ℤ) (s : Fin n → ℝ) (j : ℕ) :
    (qpoly P s).coeff j = aeval (cayPt s) (cZ P j) := by
  rw [qpoly, Polynomial.coeff_map, aeval_def, algebraMap_int_eq]
  rfl

lemma finSuccEquiv_map_int (P : MvPolynomial (Fin (n + 1)) ℤ) :
    finSuccEquiv ℂ n (map (Int.castRingHom ℂ) P) =
      (finSuccEquiv ℤ n P).map (map (Int.castRingHom ℂ)) := by
  have h : ((finSuccEquiv ℂ n : MvPolynomial (Fin (n + 1)) ℂ →+*
      Polynomial (MvPolynomial (Fin n) ℂ)).comp (map (Int.castRingHom ℂ))) =
      (Polynomial.mapRingHom (map (Int.castRingHom ℂ))).comp
        (finSuccEquiv ℤ n : MvPolynomial (Fin (n + 1)) ℤ →+*
          Polynomial (MvPolynomial (Fin n) ℤ)) := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
    · simp
    · refine Fin.cases ?_ (fun j => ?_) i
      · simp [finSuccEquiv_X_zero]
      · simp [finSuccEquiv_X_succ]
  exact RingHom.congr_fun h P

lemma torusPoint_eq_cayPt {θ : Fin n → ℝ} (hθ : ∀ j, θ j ∈ Ioo (0 : ℝ) 1) :
    torusPoint θ = cayPt (fun j => cayTan (θ j)) := by
  funext j
  exact circ_eq_cay (hθ j)

lemma slice_eq_qpoly (P : MvPolynomial (Fin (n + 1)) ℤ) {θ : Fin n → ℝ}
    (hθ : ∀ j, θ j ∈ Ioo (0 : ℝ) 1) :
    slice (map (Int.castRingHom ℂ) P) θ = qpoly P (fun j => cayTan (θ j)) := by
  rw [slice, finSuccEquiv_map_int, Polynomial.map_map, qpoly, ← torusPoint_eq_cayPt hθ]
  congr 1
  ext q : 2 <;> simp

lemma eval_leadP_eq (P : MvPolynomial (Fin (n + 1)) ℤ) {θ : Fin n → ℝ}
    (hθ : ∀ j, θ j ∈ Ioo (0 : ℝ) 1) :
    eval (torusPoint θ) (leadP (map (Int.castRingHom ℂ) P)) =
      aeval (cayPt fun j => cayTan (θ j)) (cZ P (dZ P)) := by
  rw [leadP, finSuccEquiv_map_int, Polynomial.leadingCoeff_map_of_injective
    (map_injective _ Int.cast_injective), torusPoint_eq_cayPt hθ, eval_map, aeval_def,
    algebraMap_int_eq]
  rfl

lemma qpoly_natDegree {P : MvPolynomial (Fin (n + 1)) ℤ} {s : Fin n → ℝ}
    (h : aeval (cayPt s) (cZ P (dZ P)) ≠ 0) : (qpoly P s).natDegree = dZ P := by
  refine Polynomial.natDegree_map_of_leadingCoeff_ne_zero _ ?_
  rwa [aeval_def, algebraMap_int_eq] at h

lemma qpoly_leadingCoeff {P : MvPolynomial (Fin (n + 1)) ℤ} {s : Fin n → ℝ}
    (h : aeval (cayPt s) (cZ P (dZ P)) ≠ 0) :
    (qpoly P s).leadingCoeff = aeval (cayPt s) (cZ P (dZ P)) := by
  rw [Polynomial.leadingCoeff, qpoly_natDegree h, qpoly_coeff]

/-- Membership in the semialgebraic root-count set. -/
lemma mem_rootSet_iff {P : MvPolynomial (Fin (n + 1)) ℤ} {s : Fin n → ℝ}
    (h : aeval (cayPt s) (cZ P (dZ P)) ≠ 0) {t : ℝ} (ht : 1 < t) (k : ℕ) :
    (t, s) ∈ rootSet (dZ P) (cZ P) k ↔ k ≤ rootCount (qpoly P s) t := by
  have hl := qpoly_leadingCoeff h
  rw [le_rootCount_iff (qpoly_natDegree h) (hl ▸ h), hl]
  simp only [qpoly_coeff]
  constructor
  · intro hx
    exact hx.2.2
  · intro hx
    exact ⟨ht, h, hx⟩

lemma rootCount_le {p : Polynomial ℂ} {D : ℕ} (hD : p.natDegree = D) (t : ℝ) :
    rootCount p t ≤ D :=
  (Multiset.card_le_card (Multiset.filter_le _ _)).trans (hD ▸ p.card_roots')

/-- **The root sum as a sum of integrals over the root-count sets.** -/
theorem ofReal_two_rootSum_eq [Geo.SA.QE] {P : MvPolynomial (Fin (n + 1)) ℤ} {s : Fin n → ℝ}
    (h : aeval (cayPt s) (cZ P (dZ P)) ≠ 0) :
    ENNReal.ofReal (2 * rootSum (qpoly P s)) =
      ∑ k ∈ Finset.Icc 1 (dZ P), ∫⁻ t, (rootSet (dZ P) (cZ P) k).indicator
        (fun x => ENNReal.ofReal x.1⁻¹) (t, s) := by
  have e1 : 2 * rootSum (qpoly P s) =
      ((qpoly P s).roots.map fun a => Real.posLog (Complex.normSq a)).sum := by
    rw [rootSum, Multiset.sum_map_mul_left.symm]
    congr 1
    exact Multiset.map_congr rfl fun a _ => (posLog_normSq a).symm
  rw [e1, ofReal_sum_posLog_eq, ← lintegral_finsetSum]
  · rw [← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun t => ?_
    by_cases ht : 1 < t
    · rw [indicator_of_mem (show t ∈ Ioi (1 : ℝ) from ht)]
      have hc : ((rootCount (qpoly P s) t : ℕ) : ENNReal) =
          ∑ k ∈ Finset.Icc 1 (dZ P), if k ≤ rootCount (qpoly P s) t then 1 else 0 := by
        rw [Finset.sum_boole, Nat.cast_inj]
        have hle := rootCount_le (qpoly_natDegree h) t
        rw [show (Finset.Icc 1 (dZ P)).filter (· ≤ rootCount (qpoly P s) t) =
          Finset.Icc 1 (rootCount (qpoly P s) t) by
            ext k; simp only [Finset.mem_filter, Finset.mem_Icc]; omega, Nat.card_Icc]
        omega
      change ((rootCount (qpoly P s) t : ℕ) : ENNReal) * ENNReal.ofReal t⁻¹ = _
      rw [hc, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : k ≤ rootCount (qpoly P s) t
      · simp only [hk, ↓reduceIte, one_mul]
        rw [indicator_of_mem ((mem_rootSet_iff h ht k).mpr hk)]
      · simp only [hk, ↓reduceIte, zero_mul]
        rw [indicator_of_notMem (fun hm => hk ((mem_rootSet_iff h ht k).mp hm))]
    · rw [indicator_of_notMem (show t ∉ Ioi (1 : ℝ) from ht)]
      symm
      refine Finset.sum_eq_zero fun k _ => indicator_of_notMem (fun hm => ht hm.1) _
  · intro k _
    exact (measurable_inv.ennreal_ofReal.comp measurable_fst).indicator
      (measurableSet_rootSet _ _ k) |>.comp (measurable_id.prodMk measurable_const)

end Boyd
