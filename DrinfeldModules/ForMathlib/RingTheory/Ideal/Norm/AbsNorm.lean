/-
Copyright (c) 2026 María Inés de Frutos-Fernández, Xavier Généreux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: María Inés de Frutos-Fernández, Xavier Généreux
-/
import Mathlib.RingTheory.Ideal.Norm.AbsNorm

/-!
### `Nat.card` versions of `Submodule.cardQuot` lemmas.
-/

/-- `Nat.card` version of `cardQuot_pow_of_prime`. -/
lemma natCard_quotient_pow_of_prime {A : Type*} [CommRing A] [IsDedekindDomain A]
    {P : Ideal A} [P.IsPrime] (hP : P ≠ ⊥) (n : ℕ) :
    Nat.card (A ⧸ P ^ n) = (Nat.card (A ⧸ P)) ^ n := by
  simp only [← Submodule.cardQuot_apply, cardQuot_pow_of_prime hP]
