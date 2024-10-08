import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.CharP.ExpChar
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.FunctionField
import DrinfeldModules.ForMathlib.Algebra.SkewPolynomial.Basic

set_option autoImplicit false -- DO NOT DELETE BEFORE PRing

open Multiplicative

class RingFrobData (R : Type*) extends CommRing R where
  p : ℕ
  k : ℕ

variable (R : Type*) [RingFrobData R]

-- The fact that `Fq` and `F` live in `Type` is forced by Mathlib
variable (R : Type*) [hR : RingFrobData R] [CharP R hR.p] [h : Fact (Nat.Prime hR.p)]
  (Fq : Type) [Field Fq] [Fintype Fq] --{p k : ℕ} [h : Fact (Nat.Prime p)]
  (h_card : Fintype.card Fq = hR.p^hR.k)
  (F : Type) [Field F] [Algebra (RatFunc Fq) F] [FunctionField Fq F]
  (v : Valuation F ℤₘ₀) -- TODO: this needs to be a discrete valuation, trivial on Fq
  (A : Subring F) -- TODO: define as the subring  of elements in F regular away from v
  (ι : A →+* R)

-- Q: it might be worth it to define a qth power Frobenius. TODO: discuss with authors.

noncomputable instance iterateFrobenius.MulSemiringAction :
    MulSemiringAction (Multiplicative ℕ) R where
smul      := fun a b ↦ iterateFrobenius R hR.p (hR.k * Multiplicative.toAdd a) b
-- To avoid using the log, it might be worth it to either give `p` and `k` such that `q=p^k`
-- explicitly (as in `DrinfeldData` above, or to use `FiniteField.card'`.)
one_smul  := fun b ↦ by aesop (add norm [HSMul.hSMul, iterateFrobenius]);
mul_smul  := fun x y b ↦ by simp only [HSMul.hSMul, iterateFrobenius, toAdd_mul, RingHom.coe_mk,
  powMonoidHom_apply, mul_add, ←pow_mul, ← pow_add, add_comm]
smul_zero := fun a ↦ by aesop (add norm [HSMul.hSMul])
smul_add  := by aesop (add norm [HSMul.hSMul])
smul_one  := by aesop (add norm [HSMul.hSMul])
smul_mul  := by aesop (add norm [HSMul.hSMul])

lemma iterateFrobenius_smul_def (m : Multiplicative ℕ) (b : R) :
    m • b = iterateFrobenius R hR.p (hR.k * Multiplicative.toAdd m) b := rfl

noncomputable instance : Semiring (SkewPolynomial R) := SkewPolynomial.semiring

#exit

section DrinfeldData

open Multiplicative

structure DrinfeldData where
  Fq : Type -- Forced by Mathlib
  Fq_field : Field Fq
  Fq_fin : Fintype Fq
  p : ℕ
  k : ℕ
  Fq_card : Fintype.card Fq = p^k
  F : Type -- Forced by Mathlib
  F_field : Field F
  F_algebra : Algebra (RatFunc Fq) F
  F_functionField : FunctionField Fq F
  v : Valuation F ℤₘ₀ -- TODO: this needs to be a discrete valuation, trivial on Fq
  A : Subring F -- TODO: define as the subring  of elements in F regular away from v
  R : Type*
  R_comm : CommRing R
  map : A →+* R

end DrinfeldData

namespace DrinfeldModule

structure ADomain where
  R : Type
  A : Type

variable (T : ADomain) [Fintype T.A] --[Field T.A]
variable [CommRing T.R] --[IsDomain T.R] [Algebra T.A T.R]
variable [h : Fact (Nat.Prime (ringChar T.R))]

-- Q: it might be worth it to define a qth power Frobenius. TODO: discuss with authors.

noncomputable instance iterateFrobenius.MulSemiringAction :
    MulSemiringAction (Multiplicative ℕ) T.R where
smul      := fun a b ↦ iterateFrobenius T.R (ringChar T.R)
  ((Nat.log (ringChar T.R) (Fintype.card T.A)) * Multiplicative.toAdd a) b
-- To avoid using the log, it might be worth it to either give `p` and `k` such that `q=p^k`
-- explicitly (as in `DrinfeldData` above, or to use `FiniteField.card'`.)
one_smul  := fun b ↦ by aesop (add norm [HSMul.hSMul, iterateFrobenius]);
mul_smul  := fun x y b ↦ by simp only [HSMul.hSMul, iterateFrobenius, toAdd_mul, RingHom.coe_mk,
  powMonoidHom_apply, mul_add, ←pow_mul, ← pow_add, add_comm]
smul_zero := fun a ↦ by aesop (add norm [HSMul.hSMul])
smul_add  := by aesop (add norm [HSMul.hSMul])
smul_one  := by aesop (add norm [HSMul.hSMul])
smul_mul  := by aesop (add norm [HSMul.hSMul])

lemma iterateFrobenius_smul_def (m : Multiplicative ℕ) (b : T.R) :
    m • b = iterateFrobenius T.R (ringChar T.R)
      ((Nat.log (ringChar T.R) (Fintype.card T.A)) * Multiplicative.toAdd m) b := rfl

noncomputable instance : Semiring (SkewPolynomial T.R) := SkewPolynomial.semiring
