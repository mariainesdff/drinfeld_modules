/-
Copyright (c) 2026 María Inés de Frutos-Fernández, Xavier Généreux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: María Inés de Frutos-Fernández, Xavier Généreux
-/
import DrinfeldModules.Place.Basic
import Mathlib.Data.Finsupp.Order

/-! # Divisors on function fields -/

namespace FunctionField

variable (k F : Type*) [Field k] [Field F] [Algebra k F]

/-
Note: in the following def, we use an abbrev to easily access declarations such as `Finsupp.single`.
This is convenient but has some drawbacks: For example, `(Finsupp.single P 1).degree` unifies
with the wrong degree so we write `degree (Finsupp.single P 1 : Divisor k F)` or
`P.toDivisor.degree` (see `Place.toDivisor`).
-/

/-- A divisor on `F/k`: a finitely supported `ℤ`-valued function on places (Rosen,
Chapter 5). -/
abbrev Divisor := Place k F →₀ ℤ

namespace Divisor

variable {k F} (D C : Divisor k F)

/-- The degree of a divisor. -/
noncomputable def degree : ℤ := D.sum fun w n ↦ n * w.degree

lemma degree_eq_sum : D.degree = D.sum fun w n ↦ n * w.degree := rfl

variable (k F) in
/-- The degree of a divisor, as an additive group homomorphism. -/
noncomputable def degreeHom : Divisor k F →+ ℤ where
  toFun := degree
  map_zero' := Finsupp.sum_zero_index
  map_add' _ _ := Finsupp.sum_add_index' (fun _ ↦ zero_mul _) fun _ _ _ ↦ add_mul _ _ _

@[simp]
lemma degree_zero : degree (0 : Divisor k F) = 0 := map_zero (degreeHom k F)

@[simp]
lemma degree_add : (D + C).degree = D.degree + C.degree := map_add (degreeHom k F) D C

@[simp]
lemma degree_neg : (-D).degree = -D.degree := map_neg (degreeHom k F) D

@[simp]
lemma degree_sub : (D - C).degree = D.degree - C.degree := map_sub (degreeHom k F) D C

@[simp]
lemma degree_single (w : Place k F) (n : ℤ) : degree (Finsupp.single w n) = n * w.degree := by
  rw [degree_eq_sum, Finsupp.sum_single_index (zero_mul _)]

@[simp]
lemma degree_zsmul (m : ℤ) : (m • D).degree = m * D.degree :=
  (map_zsmul (degreeHom k F) m D).trans (smul_eq_mul m D.degree)

@[simp]
lemma degree_nsmul (m : ℕ) : (m • D).degree = m * D.degree :=
  (map_nsmul (degreeHom k F) m D).trans (nsmul_eq_mul m D.degree)

lemma nonneg_iff {D : Divisor k F} : 0 ≤ D ↔ ∀ w, 0 ≤ D w := by
  simp [Finsupp.le_def]

lemma coeff_nonneg {D : Divisor k F} (hD : 0 ≤ D) (w : Place k F) : 0 ≤ D w :=
  hD w

lemma single_le_iff_of_nonneg {D : Divisor k F} (hD : 0 ≤ D) {w : Place k F} {n : ℤ} :
    Finsupp.single w n ≤ D ↔ n ≤ D w := by
  refine ⟨fun h ↦ by simpa using h w, fun h v ↦ ?_⟩
  obtain rfl | hv := eq_or_ne v w <;> simp_all [Finsupp.single_eq_of_ne, coeff_nonneg]

/-- A place, viewed as the divisor with coefficient `1` at that place. -/
@[coe]
noncomputable def _root_.Place.toDivisor (P : Place k F) : Divisor k F := Finsupp.single P 1

noncomputable instance : Coe (Place k F) (Divisor k F) := ⟨Place.toDivisor⟩

lemma _root_.Place.toDivisor_def (P : Place k F) : P.toDivisor = Finsupp.single P 1 := rfl

@[simp]
lemma _root_.Place.toDivisor_apply_self (P : Place k F) : P.toDivisor P = 1 :=
  Finsupp.single_eq_same

lemma _root_.Place.toDivisor_apply_of_ne {w P : Place k F} (h : w ≠ P) : P.toDivisor w = 0 :=
  Finsupp.single_eq_of_ne h

@[simp]
lemma _root_.Place.toDivisor_nonneg (P : Place k F) : 0 ≤ P.toDivisor :=
  Finsupp.single_nonneg.mpr zero_le_one

@[simp]
lemma degree_toDivisor (P : Place k F) : P.toDivisor.degree = P.degree := by
  simp [Place.toDivisor_def]

lemma _root_.Place.toDivisor_le_iff_of_nonneg {D : Divisor k F} (hD : 0 ≤ D) {P : Place k F} :
    P.toDivisor ≤ D ↔ 1 ≤ D P :=
  single_le_iff_of_nonneg hD

lemma add_toDivisor_apply_of_ne {D : Divisor k F} {w P : Place k F} (hw : w ≠ P) :
    (D + P.toDivisor) w = D w := by
  simp [Place.toDivisor_apply_of_ne hw]

lemma degree_nonneg {D : Divisor k F} (hD : 0 ≤ D) : 0 ≤ D.degree :=
  Finset.sum_nonneg fun w _ ↦ mul_nonneg (coeff_nonneg hD w) (Int.natCast_nonneg _)

lemma degree_mono {D C : Divisor k F} (h : D ≤ C) : D.degree ≤ C.degree := by
  simpa [degree_sub] using degree_nonneg (sub_nonneg.mpr h)

/-- Induction on effective divisors, adding one place at a time. -/
@[elab_as_elim]
theorem induction_effective {p : ∀ D : Divisor k F, 0 ≤ D → Prop} (zero : p 0 le_rfl)
    (add_single : ∀ D (w : Place k F) hD, p D hD →
      p (D + w.toDivisor) (add_nonneg hD (by simp)))
    (D : Divisor k F) (hD : 0 ≤ D) : p D hD := by
  induction D using Finsupp.induction₂ with
  | zero => exact zero
  | add_single w n D hw hn ih =>
    clear hn
    have hDw : D w = 0 := Finsupp.notMem_support_iff.mp hw
    have hDn : 0 ≤ D := nonneg_iff.mpr fun v ↦ by
      rcases eq_or_ne v w with rfl | hv
      · exact hDw.ge
      · simpa [Finsupp.single_eq_of_ne hv] using coeff_nonneg hD v
    lift n to ℕ using by simpa [hDw] using coeff_nonneg hD w
    induction n with
    | zero => simpa using ih hDn
    | succ n ihn =>
      simpa [add_assoc, Place.toDivisor_def] using
        add_single _ w (add_nonneg hDn (by simp)) (ihn _)

end Divisor

end FunctionField
