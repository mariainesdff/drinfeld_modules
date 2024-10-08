import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.CharP.ExpChar
import Mathlib.FieldTheory.Finite.Basic
import DrinfeldModules.ForMathlib.Algebra.SkewMonoidAlgebra.SkewPolynomial

namespace DrinfeldModule

variable {F : Type*} [Field F] [Fintype F]
variable (R : Type) [CommRing R] [IsDomain R] [Algebra F R]
variable [h : Fact (Nat.Prime (ringChar R))]

/- If `q = p ^ n` then this should be `n * (toAdd a)`. -/
noncomputable instance iterateFrobenius.MulSemiringAction :
    MulSemiringAction (Multiplicative ℕ) R where
smul := fun a b ↦ iterateFrobenius R (ringChar R) (Multiplicative.toAdd a) b
one_smul := fun b ↦ by aesop (add norm [HSMul.hSMul, iterateFrobenius]);
mul_smul := fun x y b ↦ by simp [HSMul.hSMul, iterateFrobenius, ← pow_add, ← pow_mul, add_comm]
smul_zero := fun a ↦ by aesop (add norm [HSMul.hSMul])
smul_add := by aesop (add norm [HSMul.hSMul])
smul_one := by aesop (add norm [HSMul.hSMul])
smul_mul := by aesop (add norm [HSMul.hSMul])

lemma iterateFrobenius_smul_def (m : Multiplicative ℕ) (b : R) :
    m • b = iterateFrobenius R (ringChar R) (Multiplicative.toAdd m) b := rfl

noncomputable instance : Semiring (SkewPolynomial R) := SkewPolynomial.semiring

instance : SMulCommClass (Multiplicative ℕ) F R where
  smul_comm := by
    intro m a r
    simp_all only [Algebra.smul_def, smul_mul', iterateFrobenius_smul_def, iterateFrobenius, RingHom.coe_mk,
      powMonoidHom_apply, mul_eq_mul_right_iff, pow_eq_zero_iff', ne_eq, toAdd_eq_zero, not_and, Decidable.not_not]
    constructor
    · rw [← map_pow]
      congr
      rw [← Algebra.ringChar_eq F R]
      convert FiniteField.pow_card_pow (Multiplicative.toAdd m) a
      sorry

noncomputable instance : Algebra F (SkewPolynomial R) := SkewPolynomial.algebra

variable (m : AlgHom F (Polynomial F) (SkewPolynomial R)) (a : Polynomial F)

#check m a

/- TODO:
  - Replace `Polynomial F` by the ring of integers of a function field.
  - (Maybe) Turn `SkewPolynomial.coeff` into an `AlgHom`.
  -/

structure DrinfeldModule' (γ : AlgHom F (Polynomial F) R) extends
    AlgHom F (Polynomial F) (SkewPolynomial R) where
  prop1 := (fun (a : Polynomial F) ↦ SkewPolynomial.coeff (toFun a) 0) = γ.toFun
  prop2 := sorry
