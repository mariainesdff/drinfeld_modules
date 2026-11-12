/-
Copyright (c) 2026 María Inés de Frutos-Fernández, Xavier Généreux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: María Inés de Frutos-Fernández, Xavier Généreux
-/
import Mathlib.Algebra.Order.GroupWithZero.Canonical

/-! # Lemmas about `exp` and `log` -/

namespace WithZero

variable {M : Type*} [AddMonoid M] {x y : Mᵐ⁰}

-- [Mathlib.Algebra.GroupWithZero.WithZero]
lemma log_inj (hx : x ≠ 0) (hy : y ≠ 0) :
    log x = log y ↔ x = y := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  rwa [← WithZero.exp_inj, WithZero.exp_log hx, WithZero.exp_log hy] at h

-- [Mathlib.Algebra.Order.GroupWithZero.Canonical]
lemma log_eq_zero_iff : log x = 0 ↔ x = 0 ∨ x = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rcases h with h | h <;> simp [h]⟩
  by_cases hx : x = 0
  · exact Or.inl hx
  · rw [← WithZero.exp_inj, WithZero.exp_log hx, WithZero.exp_zero] at h
    exact Or.inr h

-- [Mathlib.Algebra.Order.GroupWithZero.Canonical]
lemma lt_exp_add_one_iff {x : ℤᵐ⁰} {n : ℤ} : x < exp (n + 1) ↔ x ≤ exp n := by
  rw [exp_add, lt_mul_exp_iff_le exp_ne_zero]

end WithZero
