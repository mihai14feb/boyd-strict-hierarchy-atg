/-
Copyright (c) 2026 the authors of boyd-strict-hierarchy-atg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Products of measures with density

`∏ⱼ (volume.withDensity f) = volume.withDensity (x ↦ ∏ⱼ f (x j))` on `Fin n → ℝ`.
-/

@[expose] public section

namespace Boyd

open MeasureTheory

lemma map_withDensity_equiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (e : α ≃ᵐ β)
    (ν : Measure α) {g : α → ENNReal} (hg : Measurable g) :
    (ν.withDensity g).map e = (ν.map e).withDensity (g ∘ e.symm) := by
  ext s hs
  rw [Measure.map_apply e.measurable hs, withDensity_apply _ (e.measurable hs),
    withDensity_apply _ hs, setLIntegral_map hs (hg.comp e.symm.measurable) e.measurable]
  refine setLIntegral_congr_fun (e.measurable hs) fun x _ => ?_
  simp

theorem pi_withDensity {n : ℕ} {f : ℝ → ENNReal} (hf : Measurable f)
    [SigmaFinite ((volume : Measure ℝ).withDensity f)] :
    Measure.pi (fun _ : Fin n => (volume : Measure ℝ).withDensity f) =
      (volume : Measure (Fin n → ℝ)).withDensity (fun x => ∏ j, f (x j)) := by
  induction n with
  | zero =>
    have h1 : (volume : Measure (Fin 0 → ℝ)) = Measure.pi fun _ => volume := rfl
    rw [h1, Measure.pi_of_empty, Measure.pi_of_empty]
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    exact (withDensity_one).symm
  | succ n ih =>
    have hF : Measurable fun x : Fin n → ℝ => ∏ j, f (x j) :=
      Finset.measurable_prod _ fun j _ => hf.comp (measurable_pi_apply j)
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
    have hp := (measurePreserving_piFinSuccAbove
      (fun _ : Fin (n + 1) => (volume : Measure ℝ).withDensity f) 0).symm
    have hv := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => (volume : Measure ℝ)) 0).symm
    rw [← hp.map_eq]
    change ((volume.withDensity f).prod (Measure.pi fun _ : Fin n => volume.withDensity f)).map
      e.symm = _
    have hm : Measurable fun z : ℝ × (Fin n → ℝ) => f z.1 * ∏ j, f (z.2 j) :=
      (hf.comp measurable_fst).mul (hF.comp measurable_snd)
    rw [ih, prod_withDensity hf hF, map_withDensity_equiv e.symm _ hm]
    have hvol : (volume.prod (volume : Measure (Fin n → ℝ))).map e.symm =
        (volume : Measure (Fin (n + 1) → ℝ)) := hv.map_eq
    rw [hvol]
    congr 1
    funext x
    simp [e, Fin.prod_univ_succ, Fin.tail]

end Boyd
