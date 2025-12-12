import DrinfeldModules.ForMathlib.Algebra.SkewPolynomial.Basic

set_option autoImplicit false -- DO NOT DELETE BEFORE PRing

universe u

/-  This file recovers the polynomial ring `R[X]` as a special case of `SkewPolynomial R`, where
the action is trivial (induced by the identity on `R`).

MI: I think this might be worth discussing when we write up a paper.
-/

noncomputable section

open Function Multiplicative Set

section SkewPolynomial

open Multiplicative

variable (R : Type*) [CommRing R]

instance iterateFrobenius.MulSemiringAction  :
    MulSemiringAction (Multiplicative ℕ) R :=
  MulSemiringAction.compHom _ (powersHom _ (RingHom.id R))

lemma iterateFrobenius_smul_def (m : Multiplicative ℕ) (b : R) :
    m • b = (RingHom.id R)^[toAdd m] b := rfl

lemma iterateFrobenius_smul_def' (m : Multiplicative ℕ) (b : R) :
    m • b = b := by
  simp [iterateFrobenius_smul_def]

instance : Semiring (SkewPolynomial R) := inferInstance

instance : Ring (SkewPolynomial R) := inferInstance

end SkewPolynomial
