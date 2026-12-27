/-
Copyright (c) 2026 the authors of boyd-strict-hierarchy-atg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import Mathlib.RingTheory.Polynomial.Vieta
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Counting roots by a first-order formula

For a complex polynomial `p` of degree exactly `D`, the number of roots (with multiplicity) with
`t < |α|²` is at least `k` if and only if there are `β : Fin D → ℂ` with
`coeff p j = lead p · (-1)^(D - j) e_{D - j}(β)` for all `j ≤ D` and a set `S` of at least `k`
indices with `t < |β_i|²`. The right side is a first-order formula in the coefficients.
-/

@[expose] public section

namespace Boyd

open Polynomial Finset

/-- The integer polynomial `(-1)^(D - j) e_{D - j}`, whose value at `β` is the coefficient of
`X^j` in `∏ (X - β_i)`. -/
noncomputable def vietaPoly (D j : ℕ) : MvPolynomial (Fin D) ℤ :=
  (-1) ^ (D - j) * MvPolynomial.esymm (Fin D) ℤ (D - j)

/-- The number of roots with `t < |α|²`, with multiplicity. -/
noncomputable def rootCount (p : ℂ[X]) (t : ℝ) : ℕ :=
  (p.roots.filter fun a => t < Complex.normSq a).card

lemma coeff_prod_eq_vieta {D : ℕ} (β : Fin D → ℂ) {j : ℕ} (hj : j ≤ D) :
    ((univ.val.map β).map fun a => X - C a).prod.coeff j =
      MvPolynomial.aeval β (vietaPoly D j) := by
  rw [Multiset.prod_X_sub_C_coeff _ (by simpa using hj), vietaPoly, map_mul, map_pow, map_neg,
    map_one, MvPolynomial.aeval_esymm_eq_multiset_esymm]
  simp

lemma eq_of_vieta {p : ℂ[X]} {D : ℕ} (hD : p.natDegree = D) (β : Fin D → ℂ)
    (h : ∀ j : Fin (D + 1), p.coeff j = p.leadingCoeff * MvPolynomial.aeval β (vietaPoly D j)) :
    p = C p.leadingCoeff * ((univ.val.map β).map fun a => X - C a).prod := by
  ext j
  rw [coeff_C_mul]
  rcases le_or_gt j D with hj | hj
  · rw [coeff_prod_eq_vieta β hj]
    exact h ⟨j, by omega⟩
  · have h1 : p.coeff j = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    have h2 : ((univ.val.map β).map fun a => X - C a).prod.coeff j = 0 := by
      refine coeff_eq_zero_of_natDegree_lt ?_
      rw [natDegree_multiset_prod_X_sub_C_eq_card]
      simpa using hj
    rw [h1, h2, mul_zero]

/-- **Root counting by a first-order formula.** -/
theorem le_rootCount_iff {p : ℂ[X]} {D : ℕ} (hD : p.natDegree = D) (hp : p.leadingCoeff ≠ 0)
    (k : ℕ) (t : ℝ) :
    k ≤ rootCount p t ↔ ∃ β : Fin D → ℂ,
      (∀ j : Fin (D + 1), p.coeff j = p.leadingCoeff * MvPolynomial.aeval β (vietaPoly D j)) ∧
      ∃ S : Finset (Fin D), k ≤ S.card ∧ ∀ i ∈ S, t < Complex.normSq (β i) := by
  have hp0 : p ≠ 0 := leadingCoeff_ne_zero.mp hp
  constructor
  · intro hk
    have hcard : p.roots.card = D := by
      rw [← hD]
      exact (IsAlgClosed.splits p).natDegree_eq_card_roots.symm
    set L := p.roots.toList with hL
    have hlen : L.length = D := by rw [hL, Multiset.length_toList, hcard]
    let β : Fin D → ℂ := fun i => L.get (i.cast hlen.symm)
    have hβ : univ.val.map β = p.roots := by
      rw [Fin.univ_val_map]
      conv_rhs => rw [← Multiset.coe_toList p.roots]
      congr 1
      rw [← hL]
      apply List.ext_get
      · simp [hlen]
      · intro i h1 h2
        simp [β]
    refine ⟨β, fun j => ?_, univ.filter fun i => t < Complex.normSq (β i), ?_, ?_⟩
    · have e := C_leadingCoeff_mul_prod_multiset_X_sub_C (hcard.trans hD.symm)
      conv_lhs => rw [← e]
      rw [coeff_C_mul, ← hβ, coeff_prod_eq_vieta β (by omega)]
    · rw [rootCount, ← hβ, Multiset.filter_map, Multiset.card_map] at hk
      simpa [Finset.card, Finset.filter_val] using hk
    · intro i hi
      exact (mem_filter.mp hi).2
  · rintro ⟨β, hβ, S, hS, hSt⟩
    have e := eq_of_vieta hD β hβ
    have hroots : p.roots = univ.val.map β := by
      rw [e, roots_C_mul _ hp, roots_multiset_prod_X_sub_C]
    rw [rootCount, hroots, Multiset.filter_map, Multiset.card_map]
    refine hS.trans ?_
    have hsub : S ⊆ univ.filter fun i => t < Complex.normSq (β i) := fun i hi =>
      mem_filter.mpr ⟨mem_univ _, hSt i hi⟩
    calc S.card ≤ (univ.filter fun i => t < Complex.normSq (β i)).card := card_le_card hsub
      _ = _ := rfl

end Boyd
