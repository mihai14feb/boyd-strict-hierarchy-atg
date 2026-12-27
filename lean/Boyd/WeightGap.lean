/-
Copyright (c) 2026 the authors of boyd-strict-hierarchy-atg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Most of this file is adapted from the `openai/math` repository (Apache 2.0), commit
25d68c071b4859f800ddbe07a3d51f37830104d2, files
`OAI/NumberTheory/Transcendence/MixedTate/ArchVelocity.lean`,
`OAI/NumberTheory/Transcendence/MixedTate/Dirichlet/Velocity.lean` and
`OAI/NumberTheory/Transcendence/MixedTate/Dirichlet/Proof.lean`.
-/
module

public import Boyd.BoundedWeight
public import OAI.NumberTheory.Transcendence.MixedTate.Dirichlet.Velocity
public import OAI.NumberTheory.Transcendence.MixedTate.OverOne
import OAI.NumberTheory.Transcendence.MixedTate.Dirichlet.Li
import OAI.NumberTheory.Transcendence.Arith.Local.ModCyc
import OAI.NumberTheory.Transcendence.Fields.TopAuto
import OAI.NumberTheory.Transcendence.Fields.Kaehler
import OAI.NumberTheory.Transcendence.Groups.RSys.Match
import OAI.NumberTheory.Transcendence.Groups.Hodge.Action
import OAI.NumberTheory.Transcendence.Groups.Lie.Generate
import Mathlib.Analysis.Fourier.ZMod

/-!
# Weight-gap separation of Dirichlet values

The derivations of `openai/math` that separate a Dirichlet value of weight `k` from all one-motive
periods kill, by `RSys.VelocityPart.zero_low`, every period of a geometric system whose weights lie
in an interval of width `W < 2 k`. We record this stronger conclusion.

The proofs are those of `openai/math`. The changes are: `velocity_bridge_tate_bounded` (the bound
`WeightVelocity.short_le` is replaced by `WeightVelocity.bounded_le`), the structure
`BoundedPolylogVelocity` (no `mzv` field, `one` replaced by `bounded`) and `DLIndex.probe`.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate

open Groups RSys

/-! ## The bridge -/

section Bridge

open Groups MumfordTate Matrix
attribute [local instance 100] LieRing.ofAssociativeRing

private lemma bridge_symbol {n : Type} [DecidableEq n] [Fintype n]
    {d : n → ℤ} {A : GL n ℂ} {x : ℂ} (h : TriDeg d x A.val) (hx : x ≠ 0)
    {M : Matrix n n ℂ} {k : ℤ} (hM : ShiftHomog d d k M) :
    (x ^ k)⁻¹ • shiftPart d d k (A.val * M * (A⁻¹).val) = M := by
  have hi := h.inv hx
  conv_lhs => arg 2; rw [show k = 0 + k + 0 by simp]
  rw [(h.ge.mul hM.ge).part_mul hi.ge, h.ge.part_mul hM.ge, h.part, hi.part, hM.part_eq]
  ext i j
  rw [Matrix.smul_apply, mul_diagonal, diagonal_mul, smul_eq_mul]
  by_cases e : d i - d j = k
  · rw [_root_.inv_zpow, mul_right_comm (x ^ d i), ← div_eq_mul_inv, ← zpow_sub₀ hx, e,
      inv_mul_cancel_left₀ (zpow_ne_zero _ hx)]
  · rw [hM e, mul_zero, zero_mul, mul_zero]

/-- `velocity_bridge_tate` of `openai/math`, with the short-system bound replaced by the
bounded-weight bound: the derivation kills all periods of geometric systems of weight
span `W < 2 k`. -/
theorem velocity_bridge_tate_bounded [GeometricGeneric] [HComparisonTheorem]
    (σ : GalC) {k W : ℤ} (hW : W < 2 * k) (D : CDer) :
    ∃ E : CDer, boundedWeightField W ≤ E.constField ∧
      ∀ {n : Type} [DecidableEq n] [Fintype n] {p q : TMatrix n},
        p.deg = q.deg → HConjugate σ p.toSys q.toSys →
        p.toSys.velocityR E = shiftPart q.deg q.deg k (q.toSys.velocityR D) := by
  let x : ℂ := tatePeriod * σ tatePeriod⁻¹
  have hx : x ≠ 0 := mul_ne_zero tatePeriod_ne_zero
    ((map_ne_zero σ).mpr (inv_ne_zero tatePeriod_ne_zero))
  obtain ⟨D₁,h₁⟩ := WeightVelocity.exists_of_generic geometric_generic.toIsGeneric (-2*k) D
  obtain ⟨D₂,h₂⟩ := velocity_bridge σ D₁
  obtain ⟨D₃,h₃⟩ := WeightVelocity.exists_of_generic geometric_generic.toIsGeneric (-2*k) D₂
  refine ⟨(x ^ k)⁻¹ • D₃, fun z hz => ?_, ?_⟩
  · change (_ : ℂ) • D₃ z = 0
    rw [CDer.mem_constField.mp (h₃.bounded_le (by omega) hz), smul_zero]
  intro n _ _ p q hd h
  rw [map_smul, TMatrix.velocity_part_even (h₃ h.fst), h₂ h,
    TMatrix.velocity_part_even (h₁ h.snd), ← hd]
  refine bridge_symbol ?_ hx shiftHomog_shiftPart
  rw [← twist_inv]
  exact p.triangular.mul (p.triangular_inv.map σ.toRingHom)


end Bridge

/-! ## Polylogarithm velocities -/

section Polylog

open Matrix Curves Groups MumfordTate Hoffman
open scoped ComplexConjugate

namespace Paths

private lemma step_formula (d : ℕ) (y : ℂ) (D : CDer)
    (h : (TMatrix.step d y).toSys.velocity D =
      ((TMatrix.step d y).toSys.wtInf id).map conj) :
    ((TMatrix.step d y).toSys.velocityR D) 0 1 =
      2 * (d+1 : ℂ) * (y - (-1 : ℂ)^(d+1) * conj y) := by
  let t := tatePeriod^(d+1)
  have ht : t ≠ 0 := pow_ne_zero _ tatePeriod_ne_zero
  have he : ((TMatrix.step d y).P⁻¹).val = !![t⁻¹,-y*t⁻¹; 0,1] := by
    have hmul : !![t⁻¹,-y*t⁻¹; 0,1] * (TMatrix.step d y).P.val = 1 := by
      change _ * !![t,y; 0,1] = (1 : Matrix (Fin 2) (Fin 2) ℂ)
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, ht]
      ring
    rw [← one_mul ((TMatrix.step d y).P⁻¹).val, ← hmul, mul_assoc, Units.mul_inv, mul_one]
  have hc : conj t = (-1 : ℂ)^(d+1) * t := by
    unfold t; rw [map_pow, conj_tatePeriod, neg_pow]
  have hci : (conj t)⁻¹ = (-1 : ℂ)^(d+1) * t⁻¹ := by
    rw [hc, mul_inv, ← inv_pow, inv_neg, inv_one]
  let w : ℂ := -2 * (d+1 : ℂ)
  have ewt : (TMatrix.step d y).toSys.wtInf id =
      !![w,t⁻¹*w*y; 0,0] := by
    rw [TMatrix.wtInf_eq, he, TMatrix.step_deg,
      show (TMatrix.step d y).P.val = !![t,y; 0,1] from rfl]
    ext i j
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [w]
    field_simp
  have ew : conj w = w := by simp [w,map_ofNat]
  rw [← RSys.dR_velocity, h, RSys.dR, ewt, TMatrix.toSys_P, he,
    show (TMatrix.step d y).P.val = !![t,y; 0,1] from rfl]
  simp only [Matrix.mul_apply, Matrix.map_apply, Fin.sum_univ_two]
  simp [hci, ew]
  unfold w
  field_simp
  ring


private lemma shifted {x y : ℂ} {d k : ℕ} (hk : 2 ≤ k) {D E : CDer}
    (eq : (TMatrix.step d x).toSys.velocityR E = shiftPart (TMatrix.step d y).deg
      (TMatrix.step d y).deg k ((TMatrix.step d y).toSys.velocityR D))
    (h : (TMatrix.step d y).toSys.velocity D =
      ((TMatrix.step d y).toSys.wtInf id).map conj) :
    E x = if d+1=k then 2 * (d+1 : ℂ) * (y - (-1 : ℂ)^(d+1) * conj y) else 0 := by
  change (TMatrix.step d x).toSys.P.val.map E 0 1 = _
  rw [← RSys.velocityR_mul_P, eq, Matrix.mul_apply,
    Fin.sum_univ_two, shiftPart_apply, shiftPart_apply]
  rw [sub_self, ite_eq_right (by omega), zero_mul, zero_add, step_formula _ _ _ h,
    show (TMatrix.step d x).toSys.P 1 1 = 1 by rfl, mul_one]
  simp only [TMatrix.step_deg, cons_val_zero, cons_val_one, sub_zero]
  have : ((d : ℤ) + 1 = (k:ℤ)) ↔ d+1=k := by omega
  simp only [this]

end Paths

/-- A family of derivations for weight `k`, indexed by all automorphisms, killing all periods of
geometric systems of weight span at most `W`. -/
structure BoundedPolylogVelocity (W : ℤ) (k : ℕ) (V : GalC → CDer) : Prop where
  bounded (σ) : boundedWeightField W ≤ (V σ).constField
  formula (σ : GalC) (d : ℕ) {ξ η : ℂˣ} (he : σ ξ = η)
      (hq : ξ.val ∈ qbar) (ho : IsOfFinOrder ξ) :
    V σ (pathLi d ξ) =
      if d+1 = k then 2 * (d+1 : ℂ) *
        (pathLi d η - (-1 : ℂ)^(d+1) * conj (pathLi d η)) else 0

theorem BoundedPolylogVelocity.exists [FreeLine] [GeometricGeneric] [HComparisonTheorem]
    (hp : PathConjugates) {k : ℕ} (hk : 2 ≤ k) {W : ℤ} (hW : W < 2 * (k : ℤ)) :
    ∃ V, BoundedPolylogVelocity W k V := by
  obtain ⟨D,hD⟩ := geometric_generic.velocity_map_weight
    (AddMonoidHom.toRatLinearMap (starRingEnd ℂ).toAddMonoidHom)
  obtain ⟨V,hV⟩ := Classical.axiomOfChoice
    (fun σ => velocity_bridge_tate_bounded σ (k := (k:ℤ)) (W := W) hW D)
  refine ⟨V, fun σ => (hV σ).1, ?_⟩
  intro σ d ξ η he hq ho
  have hm := Paths.pathLi_match hp he hq ho d
  exact Paths.shifted hk ((hV σ).2
    ((TMatrix.step_deg d (pathLi d ξ)).trans (TMatrix.step_deg d (pathLi d η)).symm) hm) (hD hm.snd)

end Polylog

/-! ## Dirichlet values -/

section Dirichlet

open Curves DirichletCharacter Groups MumfordTate
open scoped ComplexConjugate

namespace DLIndex

variable {N M : ℕ}

def gal (χ : DirichletCharacter ℂ N) : GQ →* ℂ where
  toFun σ := χ (modCyc N σ)
  map_one' := by rw [map_one,Units.val_one,map_one]
  map_mul' _ _ := by rw [map_mul,Units.val_mul,map_mul]

lemma gal_injective [NeZero N] : Function.Injective (@gal N) := by
  intro χ ψ h
  rw [MulChar.ext_iff,(Arith.Local.modCyc_surjective N).forall]
  exact DFunLike.congr_fun h

lemma gal_one : gal (1 : DirichletCharacter ℂ N) = 1 :=
  DFunLike.ext _ _ fun _ => MulChar.one_apply (Units.isUnit _)

lemma gal_lift [NeZero M] (χ : DirichletCharacter ℂ N) (h : N ∣ M) :
    gal (changeLevel h χ) = gal χ := by
  ext σ
  change (changeLevel _ _) _ = _
  rw [changeLevel_eq_cast_of_dvd, cast_modCyc h]
  rfl

lemma conductor_eq [NeZero N] [NeZero M] {χ : DirichletCharacter ℂ N}
    {ψ : DirichletCharacter ℂ M} (h : gal χ = gal ψ) :
    χ.conductor = ψ.conductor := by
  have h' : changeLevel (Nat.dvd_mul_right N M) χ = changeLevel (Nat.dvd_mul_left M N) ψ :=
    gal_injective (by rw [gal_lift, gal_lift, h])
  simpa only [conductor_changeLevel] using congrArg conductor h'

lemma eq_gal {i j : DLIndex} (e : i.n = j.n) (h : gal i.χ = gal j.χ) : i = j := by
  have eN := i.prim.symm.trans ((conductor_eq h).trans j.prim)
  rcases i with ⟨n,N,_,_,hn,_⟩
  rcases j with ⟨m,M,_,_,_,_⟩
  dsimp only at e h eN
  subst m M
  have : NeZero N := ⟨hn.ne'⟩
  cases gal_injective h
  rfl

section Fourier

open ZMod

/-- Sign convention to match Mathlib's dft. -/
def r (a : ZMod N) : ℂˣ :=
  Units.mk0 (tateChar N (-a)) (by exact_mod_cast tateChar_ne_zero (-a))

lemma r_mem (a : ZMod N) : (r a).val ∈ qbar := (tateChar N (-a)).property

variable [NeZero N]

lemma r_val (a : ZMod N) : (r a).val = stdAddChar (-a) := coe_tateChar (-a)

lemma r_order (a : ZMod N) : IsOfFinOrder (r a) := by
  rw [isOfFinOrder_iff_pow_eq_one]
  refine ⟨N,NeZero.pos _, Units.ext ?_⟩
  change (tateChar N (-a) : ℂ)^N = 1
  exact_mod_cast tateChar_pow _

lemma r_norm (a : ZMod N) : ‖(r a : ℂ)‖ = 1 := by
  rw [r_val]
  simp

lemma r_conj (a : ZMod N) : conj (r a : ℂ) = r (-a) := by
  simp [r_val, AddChar.map_neg_eq_conj]

omit [NeZero N] in
lemma r_map {σ : GQ} {τ : GalC} (hτ : ∀ x : qbar, τ x = σ x) (a : ZMod N) :
    τ (r a) = r ((modCyc N σ).val * a) := by
  change τ (tateChar N _) = _
  rw [hτ,gal_tateChar,mul_neg]; rfl

variable (i : DLIndex)

def amp : ZMod i.N → ℂ := 𝓕⁻ i.χ

lemma amp_transform (b : ZMod i.N) (m : ℕ) :
    ∑ a, i.amp a * (r (b*a) : ℂ)^m = i.χ b * i.χ m := by
  have h : 𝓕 i.amp = i.χ := dft.apply_symm_apply _
  rw [← map_mul, ← h, dft_apply]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [r_val, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_neg,
    show (m : ZMod i.N) * (b*a) = a*(b*m) from by ring, smul_eq_mul, mul_comm]

public lemma dir_mem (χ : DirichletCharacter ℂ N) (a : ZMod N) : χ a ∈ qbar := by
  by_cases h : IsUnit a
  · obtain ⟨u,rfl⟩ := h
    apply IsIntegral.of_pow (orderOf_pos u)
    rw [← map_pow, ← Units.val_pow_eq_pow_val, pow_orderOf_eq_one, Units.val_one, map_one]
    exact isIntegral_one
  · rw [χ.map_nonunit h]
    exact qbar.zero_mem

lemma amp_mem (a : ZMod i.N) : i.amp a ∈ qbar := by
  rw [amp, invDFT_apply]
  refine qbar.mul_mem (qbar.inv_mem (qbar.natCast_mem _)) (sum_mem fun b _ => ?_)
  rw [← coe_tateChar]
  exact qbar.mul_mem (tateChar _ _).property (dir_mem ..)

lemma d_one : i.n - 1 + 1 = i.n := Nat.sub_add_cancel (Nat.le_of_lt i.two_le)

def li (a : ZMod i.N) : ℂ := pathLi (i.n - 1) (r a)

lemma li_sum (a : ZMod i.N) :
    HasSum (fun m : ℕ => (r a : ℂ)^m / (m : ℂ)^i.n) (i.li a) := by
  have := hasSum_pathLi (r_norm a).le (i.n - 1) (Nat.sub_pos_of_lt i.two_le)
  simpa only [li, d_one] using this

lemma li_conj (a : ZMod i.N) : conj (i.li a) = i.li (-a) :=
  (i.li_sum a).star.unique ((i.li_sum _).congr_fun (fun m => by simp [r_conj]))

lemma transform (b : ZMod i.N) :
    ∑ a, i.amp a * i.li (b*a) = i.χ b * i.val := by
  refine (hasSum_sum (fun a _ => (i.li_sum (b*a)).mul_left (i.amp a))).unique ?_
  refine (i.hasSum.mul_left (i.χ b)).congr_fun (fun m => ?_)
  simp only [← mul_div_assoc, ← Finset.sum_div, amp_transform]

lemma expansion : i.val = ∑ a, i.amp a * i.li a := by
  simpa only [map_one, one_mul] using (i.transform 1).symm

/-- Application to algebra membership. -/
public lemma val_mem (R : Subalgebra qbar ℂ)
    (h : ∀ ξ : ℂˣ, ξ.val ∈ qbar → IsOfFinOrder ξ → pathLi (i.n - 1) ξ ∈ R) :
    i.val ∈ R := by
  rw [i.expansion]
  exact sum_mem fun a _ => R.mul_mem (R.algebraMap_mem ⟨_,i.amp_mem a⟩)
    (h _ (r_mem a) (r_order a))

end Fourier

lemma velocity {W : ℤ} {k : ℕ} {V : GalC → CDer} (h : BoundedPolylogVelocity W k V)
    {σ : GQ} {τ : GalC} (hτ : ∀ x : qbar, τ x = σ x)
    (i : DLIndex) :
    V τ i.val =
      if i.n = k then (4 * (i.n : ℂ) * i.val) * gal i.χ σ else 0 := by
  let b : ZMod i.N := modCyc i.N σ
  have f (a : ZMod i.N) :
      V τ (i.amp a * i.li a) =
        i.amp a * (if i.n = k then
          2 * (i.n : ℂ) * (i.li (b*a) - (-1 : ℂ)^i.n * i.li (-b*a)) else 0) := by
    rw [Derivation.leibniz, CDer.eq_zero_qbar _ (i.amp_mem _), smul_zero, add_zero,
      smul_eq_mul, neg_mul, ← li_conj]
    simp only [li, h.formula τ (i.n-1) (r_map hτ a) (r_mem a) (r_order a),
      ← Nat.cast_add_one, d_one, b]
  conv_lhs => rw [i.expansion, map_sum]
  simp only [f]
  split
  · have hc : (-1 : ℂ)^i.n * i.χ (-b) = -i.χ b := by
      rw [← neg_one_mul b, map_mul, i.parity, ← mul_assoc]
      conv_lhs => lhs; lhs; rw [← i.d_one, pow_succ']
      rw [mul_assoc (-1), ← mul_pow, neg_one_mul (-1:ℂ), neg_neg, one_pow, mul_one, neg_one_mul]
    calc
      _ = 2 * (i.n : ℂ) * ((∑ a, i.amp a * i.li (b*a)) -
          (-1 : ℂ)^i.n * (∑ a, i.amp a * i.li (-b*a))) := by
            simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl (fun a _ => by ring)
      _ = _ := by
        rw [transform, transform, ← mul_assoc ((-1 : ℂ)^i.n), hc,
          show gal i.χ σ = i.χ b from rfl]
        ring
  · simp

lemma probe [FreeLine] [GeometricGeneric] [HComparisonTheorem] (hp : PathConjugates)
    (i : DLIndex) {W : ℤ} (hW : W < 2 * (i.n : ℤ)) :
    ∃ D : CDer, boundedWeightField W ≤ D.constField ∧
      D i.val ≠ 0 ∧ ∀ j : DLIndex, j ≠ i → D j.val = 0 := by
  classical
  obtain ⟨V,hV⟩ := BoundedPolylogVelocity.exists hp i.two_le hW
  choose e he using Fields.exists_extend_qbar
  let d : GQ → CDer := fun σ => V (e σ).toRingEquiv
  obtain ⟨L,hL⟩ := Fields.exists_linearMap (linearIndependent_monoidHom GQ ℂ)
    (fun χ => if χ = gal i.χ then (1:ℂ) else 0)
  let D := CDer.combine L d
  have val (j : DLIndex) :
      D j.val = if j = i then 4 * (j.n : ℂ) * j.val else 0 := by
    rw [CDer.combine_apply]
    have s (σ : GQ) := velocity hV (τ := (e σ).toRingEquiv) (he σ) j
    simp only [d,s]
    by_cases hn : j.n = i.n
    · simp only [ite_eq_left hn]
      change L ((_ : ℂ) • ⇑(gal j.χ)) = _
      rw [map_smul, hL, smul_eq_mul]
      by_cases hji : j = i
      · subst j; simp
      · rw [ite_eq_right (mt (eq_gal hn) hji), ite_eq_right hji, mul_zero]
    · simp only [ite_eq_right hn, ite_eq_right (show j ≠ i from mt (congrArg DLIndex.n) hn)]
      exact map_zero L
  refine ⟨D, ?_, ?_, fun j ne => (val j).trans (ite_eq_right ne)⟩
  · intro z hz
    have : (fun σ => d σ z) = 0 := funext (fun _ => hV.bounded _ hz)
    rw [CDer.mem_constField, CDer.combine_apply, this, map_zero]
  · have npos : i.n ≠ 0 := Nat.ne_zero_of_lt (show 1 < i.n from i.two_le)
    rw [val, ite_eq_left rfl]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast npos)) i.val_ne_zero

end DLIndex

/-- **Weight-gap separation.** For a Dirichlet value of weight `k = i.n` and any `W < 2 k` there is
a derivation of `ℂ` that kills every period of a geometric system of weight span at most `W` and
every other value of the family, but not the given value. -/
public theorem DLIndex.exists_der_bounded [FreeLine] [GeometricGeneric] [HComparisonTheorem]
    (hp : PathConjugates) (i : DLIndex) {W : ℤ} (hW : W < 2 * (i.n : ℤ)) :
    ∃ D : CDer, boundedWeightField W ≤ D.constField ∧
      D i.val ≠ 0 ∧ ∀ j : DLIndex, j ≠ i → D j.val = 0 :=
  DLIndex.probe hp i hW

end Dirichlet

end OAI.NumberTheory.Transcendence.MixedTate
