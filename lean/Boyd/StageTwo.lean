/-
Copyright (c) 2026 the authors of boyd-strict-hierarchy-atg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Boyd.WeightGap
public import Boyd.KZWeight
public import Boyd.MahlerKZ
public import Boyd.WitnessDecomp
public import Boyd.StageOne
public import OAI.NumberTheory.Transcendence.MixedTate.OneGeometric

/-!
# Boyd's hierarchy is strict, for every `n`

* `dimensionWeight`: every value in `L_n` lies in `boundedWeightField (2 n)` (the form of
  Theorem 2.1 of `PROOF.md` used here), from `Boyd.MahlerKZ` and `Boyd.KZWeight`.
* `transcendental_witness`: `m(P_n)` is transcendental over `boundedWeightField (2 n)`, from the
  decomposition of `Boyd.WitnessDecomp` and the derivations of `Boyd.WeightGap`.
* `boyd_strict_hierarchy`: `L_n ⊊ L_{n+1}` for `n ≥ 1`.

The inputs from `openai/math` appear here as class and `Prop` hypotheses; they are supplied
without hypotheses in `Boyd.StageTwoMain`.
-/

@[expose] public section

namespace Boyd

open MeasureTheory MvPolynomial MultivariableMahlerMeasure
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.MixedTate
open OAI.NumberTheory.Transcendence.MumfordTate OAI.NumberTheory.Transcendence.Curves

section

variable [OneKummerTheory]

theorem pi_mem_boundedWeightField (hs : ShortF1) {W : ℤ} (hW : 2 ≤ W) :
    (Real.pi : ℂ) ∈ boundedWeightField W :=
  shortField_le_boundedWeightField hW (hs (pi_mem_of_logField_le MixedTate.logField_le_F1))

variable [HComparisonTheorem] [FrameMixed] [Geo.LogComparison] [KZ.CellCapture] [Geo.SA.QE]

/-- **Theorem 2.1, weight form**: `L_n ⊆ boundedWeightField (2 n)`. -/
theorem dimensionWeight (hs : ShortF1) {n : ℕ} (hn : 1 ≤ n) {x : ℝ}
    (hx : x ∈ intLogMahlerSet n) : (x : ℂ) ∈ boundedWeightField (2 * (n : ℤ)) :=
  intLogMahlerSet_subset_of_kz (pi_mem_boundedWeightField hs (by omega)) hn
    (fun m hm _ hy => boundedWeightField_mono (by omega) (kz_mem_boundedWeightField hy)) hx

end

/-- A derivation killing a field `K` and all Dirichlet values except the top one, applied to a
combination of Dirichlet values with coefficients in `K`. -/
lemma der_sum {D : CDer} {k : ℕ} {c : ℕ → ℂ} (hc : ∀ j, c j ∈ D.constField)
    {idx : ℕ → DLIndex} (hidx : ∀ j < k, D (idx j).val = 0) :
    D (∑ j ∈ Finset.range (k + 1), c j * (idx j).val) = c k * D (idx k).val := by
  rw [map_sum, Finset.sum_range_succ, Finset.sum_eq_zero, zero_add]
  · rw [Derivation.leibniz, CDer.mem_constField.mp (hc k), smul_zero, add_zero, smul_eq_mul]
  · intro j hj
    rw [Derivation.leibniz, CDer.mem_constField.mp (hc j), smul_zero, add_zero, smul_eq_mul,
      hidx j (Finset.mem_range.mp hj), mul_zero]

lemma transcendental_of_der {K : IntermediateField qbar ℂ} {x : ℂ}
    (h : ∃ D : CDer, K ≤ D.constField ∧ D x ≠ 0) : Transcendental K x := by
  obtain ⟨D, hK, hD⟩ := h
  have := CDer.algebraicIndependent_of_triangular (K := K) (x := fun _ : Unit => x)
    (fun _ => (0 : ℕ)) fun _ => ⟨D, hK, hD, fun j hj => absurd (Subsingleton.elim j _) hj⟩
  exact this.transcendental ()

variable [OneKummerTheory] [FreeLine] [GeometricGeneric] [HComparisonTheorem]

/-- **Theorem 1**: `m(P_n)` is transcendental over every subfield of
`boundedWeightField (2 n)`. -/
theorem transcendental_witness (hp : PathConjugates) (hs : ShortF1) {n : ℕ} (hn : 1 ≤ n)
    {K : IntermediateField qbar ℂ} (hK : K ≤ boundedWeightField (2 * (n : ℤ))) :
    Transcendental K ((logMahlerMeasure (witness ℂ n) : ℝ) : ℂ) := by
  have hπ := pi_mem_boundedWeightField hs (W := 2 * (n : ℤ)) (by omega)
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · -- `n = 2 k + 2` with `k' = k - 1`
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have hW : 2 * ((2 * (k + 1) : ℕ) : ℤ) < 2 * ((zetaIdx k).n : ℤ) := by
      rw [zetaIdx_n]; push_cast; omega
    obtain ⟨D, hD, hne, hzero⟩ := DLIndex.exists_der_bounded hp (zetaIdx k) hW
    obtain ⟨c, hck, hc, he⟩ := witness_decomp_even k (K := D.constField) (hD hπ)
    refine transcendental_of_der ⟨D, hK.trans hD, ?_⟩
    rw [show 2 * (k + 1) = 2 + 2 * k by ring, he,
      der_sum hc (fun j hj => hzero _ fun h => by
        have := congrArg DLIndex.n h; rw [zetaIdx_n, zetaIdx_n] at this; omega)]
    exact mul_ne_zero hck hne
  · have hW : 2 * ((2 * k + 1 : ℕ) : ℤ) < 2 * ((betaIdx k).n : ℤ) := by
      rw [betaIdx_n]; push_cast; omega
    obtain ⟨D, hD, hne, hzero⟩ := DLIndex.exists_der_bounded hp (betaIdx k) hW
    obtain ⟨c, hck, hc, he⟩ := witness_decomp_odd k (K := D.constField) (hD hπ)
    refine transcendental_of_der ⟨D, hK.trans hD, ?_⟩
    rw [show 2 * k + 1 = 1 + 2 * k by ring, he,
      der_sum hc (fun j hj => hzero _ fun h => by
        have := congrArg DLIndex.n h; rw [betaIdx_n, betaIdx_n] at this; omega)]
    exact mul_ne_zero hck hne

variable [FrameMixed] [Geo.LogComparison] [KZ.CellCapture] [Geo.SA.QE]

/-- **Boyd's strict hierarchy**: `L_n ⊊ L_{n+1}` for every `n ≥ 1`. -/
theorem boyd_strict_hierarchy (hp : PathConjugates) (hs : ShortF1) {n : ℕ} (hn : 1 ≤ n) :
    intLogMahlerSet n ⊂ intLogMahlerSet (n + 1) := by
  refine ⟨intLogMahlerSet_subset_succ n, fun hsub => ?_⟩
  have hmem := dimensionWeight hs hn (hsub (witness_mem_intLogMahlerSet n))
  exact transcendental_witness hp hs hn le_rfl (isAlgebraic_algebraMap (⟨_, hmem⟩ :
    boundedWeightField (2 * (n : ℤ))))

end Boyd
