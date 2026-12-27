/-
Copyright (c) 2026 the authors of boyd-strict-hierarchy-atg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Boyd.MahlerDefs

/-!
# Boyd's value sets

`intLogMahlerSet` is copied verbatim from the `MultivariableMahlerMeasure` file of the
`google-deepmind/formal-conjectures` repository, which states the conjecture as
`intLogMahlerSet n ⊂ intLogMahlerSet (n + 1)` for all `n ≥ 1`.
-/

@[expose] public section

namespace MultivariableMahlerMeasure

open MeasureTheory MvPolynomial

/-- Boyd's value set $L_n = \{m(P) : P \in \mathbb{Z}[X_0, \dots, X_{n-1}] \setminus \{0\}\}$. -/
def intLogMahlerSet (n : ℕ) : Set ℝ :=
  {m : ℝ | ∃ P : MvPolynomial (Fin n) ℤ,
    P ≠ 0 ∧ m = logMahlerMeasure (MvPolynomial.map (Int.castRingHom ℂ) P)}

end MultivariableMahlerMeasure
