/-
Copyright (c) 2026 María Inés de Frutos-Fernández, Xavier Généreux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: María Inés de Frutos-Fernández, Xavier Généreux
-/
import Mathlib.Algebra.GroupWithZero.Range

/-! # The range of a MonoidWithZeroHom -/

-- In #43675

namespace MonoidWithZeroHom

variable {A B : Type*} [MonoidWithZero A]

@[simp]
theorem ValueGroup₀.restrict₀_inj [GroupWithZero B] {f : A →*₀ B} {a b : A} :
    restrict₀ f a = restrict₀ f b ↔ f a = f b := by
  simp only [restrict₀_apply]
  aesop

variable [CommGroupWithZero B]

theorem exists_mk (f : A →*₀ B) (x : valueGroup f) :
    ∃ r s hr hs, x = valueGroup.mk f r s hr hs := by
  have hx := x.2
  rw [mem_valueGroup_iff_of_comm'] at hx
  obtain ⟨r, hr, s, hs, hrs⟩ := hx
  refine ⟨r, s, hr, hs,  by
    simp only [valueGroup.mk]
    ext
    simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0]
    simp [← hrs, mul_comm, mul_assoc, CommGroupWithZero.mul_inv_cancel (f r) hr]⟩

theorem mem_valueGroup_iff_exists_mk_of_comm (f : A →*₀ B) {y : Bˣ} :
    y ∈ valueGroup f ↔ ∃ r s hr hs, y = valueGroup.mk f r s hr hs := by
  refine ⟨fun hy ↦ ?_, fun ⟨r, s, hr, hs, hy⟩ ↦ by aesop⟩
  obtain ⟨r, s, hr, hs, h⟩ := exists_mk f ⟨y, hy⟩
  exact ⟨r, s, hr, hs, Subtype.ext_iff.mp h⟩

end MonoidWithZeroHom
