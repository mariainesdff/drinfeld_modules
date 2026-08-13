/-
Copyright (c) 2026 María Inés de Frutos-Fernández, Xavier Généreux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: María Inés de Frutos-Fernández, Xavier Généreux
-/
import Mathlib.RingTheory.Algebraic.Basic

-- In #42668
/-! # Transcendental elements are nonzero -/

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A] {r : A} [Nontrivial R]

@[grind →]
theorem Transcendental.ne_zero (ht : Transcendental R r) : r ≠ 0 := by
  rintro ⟨rfl⟩
  apply ht isAlgebraic_zero
