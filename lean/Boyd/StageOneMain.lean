/-
Copyright (c) 2026 the authors of boyd-strict-hierarchy-atg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Boyd.StageOne
import Boyd.OAIInputs

/-!
# Boyd's hierarchy is strict at the first step

Unconditional form: the inputs come from the proved theorems of the `openai/math` library.
-/

@[expose] public section

namespace Boyd

open MvPolynomial MultivariableMahlerMeasure
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.MixedTate

theorem logField_le_F1 : logField ≤ F1 :=
  haveI := OneKummerTheory.assembled
  MixedTate.logField_le_F1

/-- `m(y (1 + x) + (1 - x))` is transcendental over the field of one-motive periods. -/
theorem transcendence_P1_over_F1 :
    Transcendental F1 ((logMahlerMeasure (witness ℂ 1) : ℝ) : ℂ) :=
  transcendental_witness_one DirichletOverOne.assembled logField_le_F1

/-- **Boyd's hierarchy is strict at the first step**: `L₁ ⊊ L₂`. -/
theorem boyd_strict_hierarchy_one : intLogMahlerSet 1 ⊂ intLogMahlerSet 2 :=
  intLogMahlerSet_one_ssubset_two DirichletOverOne.assembled logField_le_F1

end Boyd
