/-
Copyright (c) 2026 María Inés de Frutos-Fernández, Xavier Généreux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: María Inés de Frutos-Fernández, Xavier Généreux
-/
import Mathlib.Algebra.Order.GroupWithZero.Canonical

/-! # Lemmas about `exp` and `log` -/

namespace WithZero

-- Rename to log_inj
-- [Mathlib.Algebra.GroupWithZero.WithZero]
lemma log_eq_log {M : Type*} [AddMonoid M] {x y : Mᵐ⁰} (hx : x ≠ 0) (hy : y ≠ 0) :
    log x = log y ↔ x = y := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  rwa [← WithZero.exp_inj, WithZero.exp_log hx, WithZero.exp_log hy] at h

-- [Mathlib.Algebra.Order.GroupWithZero.Canonical]
lemma log_eq_zero_iff {M : Type*} [AddMonoid M] (x : Mᵐ⁰) :
    log x = 0 ↔ x = 0 ∨ x = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rcases h with h | h <;> simp [h]⟩
  by_cases hx : x = 0
  · exact Or.inl hx
  · rw [← WithZero.exp_inj, WithZero.exp_log hx, WithZero.exp_zero] at h
    exact Or.inr h

section exp

variable {M : Type*} [AddMonoid M] [Preorder M] {a : M}

-- [Mathlib.Algebra.Order.GroupWithZero.Canonical]
lemma exp_le_one : exp a ≤ 1 ↔ a ≤ 0 := by rw [← exp_zero, exp_le_exp]

lemma one_le_exp : 1 ≤ exp a ↔ 0 ≤ a := by rw [← exp_zero, exp_le_exp]

lemma exp_lt_one : exp a < 1 ↔ a < 0 := by rw [← exp_zero, exp_lt_exp]

lemma one_lt_exp : 1 < exp a ↔ 0 < a := by rw [← exp_zero, exp_lt_exp]

end exp

end WithZero
