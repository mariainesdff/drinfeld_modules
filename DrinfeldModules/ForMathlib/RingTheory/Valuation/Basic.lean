/-
Copyright (c) 2026 María Inés de Frutos-Fernández, Xavier Généreux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: María Inés de Frutos-Fernández, Xavier Généreux
-/
import Mathlib.RingTheory.Valuation.Basic

/-! # Lemmas about valuations -/

namespace Valuation

variable {R Γ₀ : Type*} [Ring R] [LinearOrderedCommMonoidWithZero Γ₀]

-- [Mathlib.RingTheory.Valuation.Basic]
/-- Opposite elements have the same valuation. -/
theorem map_eq_of_add_eq_zero (v : Valuation R Γ₀) {a b : R} (h : a + b = 0) : v a = v b := by
  rw [eq_neg_of_add_eq_zero_left h, map_neg]

end Valuation
