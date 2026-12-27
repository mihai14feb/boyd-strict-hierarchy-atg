/-
Copyright (c) 2026 the authors of boyd-strict-hierarchy-atg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Boyd.Vieta
public import Boyd.Cayley
public import OAI.NumberTheory.Transcendence.MumfordTate.KZ.Ring

/-!
# The root-count sets are semialgebraic

For integer coefficient polynomials `c j` in `n` variables and a degree `D`, the set of `(t, s)`
with `1 < t`, `c D (cay s) ≠ 0`, and at least `k` roots `α` of `∑_{j ≤ D} c j (cay s) X^j` with
`t < |α|²` is written by Viète's formulas as a first-order formula over `ℝ` with integer
constants, hence is semialgebraic over the real algebraic numbers (`SA ∅`) in the calculus of
`openai/math`. By quantifier elimination it is then a Kontsevich–Zagier domain.
-/

@[expose] public section

namespace Boyd

open MvPolynomial OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Geo

lemma sa_cay : SA ∅ (fun s : ℝ => cay s) := by
  unfold cay
  sadef

lemma sa_aeval_int {X : Type*} [SACoord X] {ι : Type*} (p : MvPolynomial ι ℤ) {f : X → ι → ℂ}
    (hf : SA ∅ f) : SA ∅ (fun x => aeval (f x) p) :=
  SA.mv_aeval p hf fun d => by
    simpa using (SA.intCast (k := ∅) (X := Unit) (Y := ℂ) (coeff d p))

/-- The root-count set, written with Viète's formulas. -/
def rootSet {n : ℕ} (D : ℕ) (c : ℕ → MvPolynomial (Fin n) ℤ) (k : ℕ) :
    Set (ℝ × (Fin n → ℝ)) :=
  {x | 1 < x.1 ∧ aeval (fun l => cay (x.2 l)) (c D) ≠ 0 ∧
    ∃ β : Fin D → ℂ, (∀ j : Fin (D + 1), aeval (fun l => cay (x.2 l)) (c j) =
        aeval (fun l => cay (x.2 l)) (c D) * aeval β (vietaPoly D j)) ∧
      ∃ S : Finset (Fin D), k ≤ S.card ∧ ∀ i ∈ S, x.1 < Complex.normSq (β i)}

theorem sa_rootSet {n : ℕ} (D : ℕ) (c : ℕ → MvPolynomial (Fin n) ℤ) (k : ℕ) :
    SA ∅ (fun x => x ∈ rootSet D c k) := by
  have hcay := sa_cay
  have hc : SA ∅ (fun x : ℝ × (Fin n → ℝ) => fun l => cay (x.2 l)) := by sadef
  have h1 (p : MvPolynomial (Fin n) ℤ) :
      SA ∅ (fun x : ℝ × (Fin n → ℝ) => aeval (fun l => cay (x.2 l)) p) := sa_aeval_int p hc
  have h2 (p : MvPolynomial (Fin D) ℤ) : SA ∅ (fun β : Fin D → ℂ => aeval β p) :=
    sa_aeval_int p SA.self
  simp only [rootSet, Set.mem_ofPred_eq]
  sadef

/-- Coordinates `y ↦ (y 0, (y (j + 1))_j)`. -/
noncomputable def splitT (n : ℕ) : (Fin (n + 1) → ℝ) ≃ᵐ ℝ × (Fin n → ℝ) :=
  MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0

lemma splitT_apply {n : ℕ} (y : Fin (n + 1) → ℝ) : splitT n y = (y 0, fun j => y j.succ) := rfl

lemma sa_splitT (n : ℕ) : SA ∅ (splitT n) :=
  (SA.self.app _).prod_mk (SA.pi fun _ => SA.self.app _)

/-- The root-count set in the coordinates of `ℝ^(n+1)`. -/
def rootSetFin {n : ℕ} (D : ℕ) (c : ℕ → MvPolynomial (Fin n) ℤ) (k : ℕ) :
    Set (Fin (n + 1) → ℝ) :=
  splitT n ⁻¹' rootSet D c k

theorem sa_rootSetFin {n : ℕ} (D : ℕ) (c : ℕ → MvPolynomial (Fin n) ℤ) (k : ℕ) :
    SA ∅ (fun y => y ∈ rootSetFin D c k) := by
  have h := sa_rootSet D c k
  have he := sa_splitT n
  simp only [rootSetFin, Set.mem_preimage]
  sadef

/-- The denominator `t ∏ (1 + s_j²)`. -/
noncomputable def kzDen (n : ℕ) : MvPolynomial (Fin (n + 1)) KZ.realAlg :=
  X 0 * ∏ j : Fin n, (1 + X j.succ ^ 2)

/-- The integrand `1 / (t ∏ (1 + s_j²))`. -/
noncomputable def kzIntegrand {n : ℕ} (y : Fin (n + 1) → ℝ) : ℝ :=
  1 / (y 0 * ∏ j : Fin n, (1 + y j.succ ^ 2))

lemma kzDen_ne_zero (n : ℕ) : kzDen n ≠ 0 := by
  intro h
  have := congrArg (aeval (fun _ : Fin (n + 1) => (1 : ℝ))) h
  simp only [kzDen, map_mul, map_prod, map_add, map_one, map_pow, aeval_X, map_zero] at this
  norm_num at this

variable [SA.QE]

theorem qf_rootSetFin {n : ℕ} (D : ℕ) (c : ℕ → MvPolynomial (Fin n) ℤ) (k : ℕ) :
    SA.QF (algebraMap KZ.realAlg ℝ) (fun y => y ∈ rootSetFin D c k) :=
  (sa_rootSetFin D c k).qf_empty _

theorem measurableSet_rootSetFin {n : ℕ} (D : ℕ) (c : ℕ → MvPolynomial (Fin n) ℤ) (k : ℕ) :
    MeasurableSet (rootSetFin D c k) :=
  (sa_rootSetFin D c k).qf.measurableSet

theorem measurableSet_rootSet {n : ℕ} (D : ℕ) (c : ℕ → MvPolynomial (Fin n) ℤ) (k : ℕ) :
    MeasurableSet (rootSet D c k) := by
  exact (splitT n).measurableSet_preimage.mp (measurableSet_rootSetFin D c k)

/-- **The root-count integrals are Kontsevich–Zagier integrals in `n + 1` variables.** -/
theorem isRealPeriodIn_rootSetFin {n : ℕ} (D : ℕ) (c : ℕ → MvPolynomial (Fin n) ℤ) (k : ℕ)
    (hi : MeasureTheory.IntegrableOn kzIntegrand (rootSetFin D c k)) :
    KZ.IsRealPeriodIn (n + 1) (∫ y in rootSetFin D c k, kzIntegrand y) := by
  obtain ⟨P, hd, hn, hq⟩ := KZ.exists_presentation (qf_rootSetFin D c k) 1 (kzDen n)
  have hI : P.integrand = kzIntegrand := by
    funext y
    simp [KZ.Presentation.integrand, hn, hq, kzDen, kzIntegrand, map_prod]
  refine ⟨P, ⟨hq ▸ kzDen_ne_zero n, ?_⟩, ?_⟩
  · rw [hI, hd]
    exact hi
  · rw [KZ.Presentation.value, hI, hd]

end Boyd
