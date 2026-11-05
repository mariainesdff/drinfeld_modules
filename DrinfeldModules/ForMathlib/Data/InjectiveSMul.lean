/-
Copyright (c) 2026 María Inés de Frutos-Fernández, Xavier Généreux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: María Inés de Frutos-Fernández, Xavier Généreux
-/

import Mathlib.Algebra.Notation.Defs

/-! # InjectiveSMul -/

section

/-- Auxiliary class used to conclude injecivity of the ring homomorphism associated to a
`MulSemiringAction (Multiplicative ℕ) R`. -/
class InjectiveSMul (M R : Type*) [Zero R] [SMul M R] : Prop where
  /-- If scalar multiplication yields zero, the vector was zero. -/
  eq_zero_of_smul_eq_zero : ∀ {c : M} {x : R}, c • x = 0 → x = 0

end
