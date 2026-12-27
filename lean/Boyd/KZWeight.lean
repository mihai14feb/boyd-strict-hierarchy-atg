/-
Copyright (c) 2026 the authors of boyd-strict-hierarchy-atg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Boyd.BoundedWeight
public import OAI.NumberTheory.Transcendence.MumfordTate.KZ.Capture
public import OAI.NumberTheory.Transcendence.Geo.Log.ComparisonSpec
public import OAI.NumberTheory.Transcendence.MumfordTate.G.ArchTheorem
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.ArchTheory
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.HodgeBounds
import OAI.NumberTheory.Transcendence.Geo.Deligne.HodgeOps
import OAI.NumberTheory.Transcendence.Geo.Deligne.Hodge
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.FrameRule

/-!
# Kontsevich–Zagier integrals in `d` variables have weight span at most `2 d`

By `KZ.CellCapture` of `openai/math`, a KZ integral in `d` variables lies in the ℚ-span of the
entries of inverse period matrices of cells of smooth affine varieties of dimension at most `d`,
in cohomological degrees at least `-d`. Their archimedean systems are geometric and have Hodge
filtration with `F⁰ = ⊤` and `F^{d+1} = ⊥` (as in `KZ.DegreeProof`), hence weights in `[0, 2 d]`
(`MHS.W_bot_of_F`, `MHS.W_top_of_F`).
-/

namespace OAI.NumberTheory.Transcendence.MixedTate

open Groups MumfordTate

@[expose] public section

/-- **Kontsevich–Zagier integrals in `d` variables lie in `boundedWeightField (2 d)`.** -/
theorem kz_mem_boundedWeightField [HComparisonTheorem] [FrameMixed] [Geo.LogComparison]
    [KZ.CellCapture] {d : ℕ} {x : ℝ} (hx : KZ.IsRealPeriodIn d x) :
    (x : ℂ) ∈ boundedWeightField (2 * (d : ℤ)) := by
  refine KZ.CellCapture.capture (algebraMap ℚ ℂ) hx
    ((boundedWeightField (2 * (d : ℤ))).toSubalgebra.toSubmodule.restrictScalars ℚ) ?_
  intro X hX n r a b
  have hgeo : HGeometric r.hsys := (archRule qbar).geometric_rat r
  have hmhs : r.hsys.IsMHS id := hgeo.hComparison.mhs
  have hF0 : r.hsys.F id 0 = ⊤ := by
    rw [r.hsys_F, Cell.Frames.F, X.F_eq_top _ _ le_rfl, Submodule.comap_top]
  have hFd : r.hsys.F id ((d : ℤ) + 1) = ⊥ := by
    rw [r.hsys_F, Cell.Frames.F, X.F_eq_bot_of_lt, Submodule.comap_bot,
      LinearMap.ker_eq_bot.mpr r.bijective_B.injective]
    exact fun i => by have := hX.ge i; omega
  have hW1 : r.hsys.W id (0 - 1) = ⊥ := hmhs.mhs.W_bot_of_F (a := 0) hF0 (by omega)
  have hW2 : r.hsys.W id (0 + 2 * (d : ℤ)) = ⊤ := hmhs.mhs.W_top_of_F (a := d) hFd (by omega)
  have hb : BoundedSystem HGeometric (2 * (d : ℤ)) r.hsys := ⟨hgeo, 0, hW1, hW2⟩
  have hmem : r.period⁻¹ a b ∈ matrixField qbar r.hsys.P := by
    rw [r.hsys_P, ← matrixField_inv]
    exact matrixField_mem qbar _ a b
  exact RSys.Pred.matrixField_le_periodField hb hmem

end

end OAI.NumberTheory.Transcendence.MixedTate
