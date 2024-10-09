import Mathlib.Algebra.CharP.ExpChar
import Mathlib.NumberTheory.FunctionField
import DrinfeldModules.ForMathlib.Algebra.SkewPolynomial.Basic

set_option autoImplicit false -- DO NOT DELETE BEFORE PRing

section MulSemiringAction

open Multiplicative

-- TODO: PR to Mathlib
def RingHom.toMulSemiringAction  {R : Type*} [Semiring R] (φ : R →+* R) :
    MulSemiringAction (Multiplicative ℕ) R where
  smul      := fun n r ↦ φ^[toAdd n] r
  one_smul  := fun r ↦ rfl
  mul_smul  := fun n m r ↦ by
    simp only [HSMul.hSMul, toAdd_mul, Function.iterate_add, Function.comp_apply]
  smul_zero := fun n ↦ by simp only [HSMul.hSMul, iterate_map_zero]
  smul_add  := fun n r s ↦ by simp only [HSMul.hSMul, iterate_map_add]
  smul_one  := fun n ↦ by simp only [HSMul.hSMul, iterate_map_one]
  smul_mul  := fun n r s ↦ by simp only [HSMul.hSMul, iterate_map_mul]

end MulSemiringAction

open Multiplicative

class RingFrobData (R : Type*) (p k : outParam ℕ) where

-- The fact that `Fq` and `F` live in `Type` is forced by Mathlib
variable (R : Type*) (p k : ℕ) [CommRing R] [RingFrobData R p k] [CharP R p] [Fact (Nat.Prime p)]
  (Fq : Type) [Field Fq] [Fintype Fq] (h_card : Fintype.card Fq = p^k)
  (F : Type) [Field F] [Algebra (RatFunc Fq) F] [FunctionField Fq F]
  (v : Valuation F ℤₘ₀) -- TODO: this needs to be a discrete valuation, trivial on Fq
  (A : Subring F) -- TODO: define as the subring  of elements in F regular away from v
  (ι : A →+* R)

-- Q: it might be worth it to define a qth power Frobenius. TODO: discuss with authors.

noncomputable instance iterateFrobenius.MulSemiringAction [RingFrobData R p k] :
    MulSemiringAction (Multiplicative ℕ) R :=
  RingHom.toMulSemiringAction (iterateFrobenius R p k)

lemma iterateFrobenius_smul_def (m : Multiplicative ℕ) (b : R) :
    m • b = (iterateFrobenius R p k)^[toAdd m] b := rfl

-- Sanity check: this is indeed what we had before, although the proof is not rfl
example (m : Multiplicative ℕ) (b : R):
    (iterateFrobenius R p k)^[toAdd m] b = iterateFrobenius R p (k * Multiplicative.toAdd m) b := by
  simp only [iterateFrobenius, RingHom.coe_mk]
  simp only [powMonoidHom_apply]
  erw [pow_iterate]
  simp only [← pow_mul', mul_comm]

noncomputable instance : Semiring (SkewPolynomial R) := SkewPolynomial.semiring
