import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.CharP.ExpChar
import DrinfeldModules.ForMathlib.Algebra.SkewMonoidAlgebra.SkewPolynomial

  

namespace DrinfeldModule

  

variable {F : Type*} (K : Type*) {R : Type*}

  

variable [Field F] [Fintype F]

  

local notation "q" => Fintype.card F

  

local notation "A" => Polynomial F

  

variable [Field K] [Algebra F K]

  

/- Not necessary-/

structure AField (γ : AlgHom F A K) where

toField := K

toAlgHom := γ

  

/- Need the ring of FlinPoly-/

/- TODO: Replace 2 with q? -/

variable (p : ℕ) [Fact (Nat.Prime p)] [ExpChar K p]

  

def iterateFrobenius.smul : SMul (Multiplicative ℕ) K where

smul := fun a b ↦

iterateFrobenius K p (Multiplicative.toAdd a) b

  

--theorem smul_def (a : Multiplicative ℕ) (b : K) : a • b =

-- iterateFrobenius K p (Multiplicative.toAdd a) b := rfl

set_option synthInstance.checkSynthOrder false in

instance iterateFrobenius.MulSemiringAction : MulSemiringAction (Multiplicative ℕ) K where
smul := fun a b ↦ iterateFrobenius K p (Multiplicative.toAdd a) b
one_smul := by
intro b
simp [HSMul.hSMul, iterateFrobenius]
mul_smul := by
intro x y b
simp [HSMul.hSMul, iterateFrobenius]
simp [← pow_add, ← pow_mul, add_comm];
smul_zero := by intro a; simp [HSMul.hSMul, iterateFrobenius, Ne.symm (NeZero.ne' p)];
smul_add := by aesop (add norm [HSMul.hSMul, (NeZero.ne' p)])
smul_one := by aesop (add norm [HSMul.hSMul, (NeZero.ne' p)])
smul_mul := by aesop (add norm [HSMul.hSMul, (NeZero.ne' p)])

  

#check iterateFrobenius.MulSemiringAction K p

  

scoped[Polynomial] notation:9000 K "τ" => SkewPolynomial K

  

/- I think we need to define what exactly is the action coming in from `[Algebra F K]`-/

def SmulCommClass (p : ℕ) (hp : p ≠ 0) : SMulCommClass (Multiplicative ℕ) F K where

smul_comm := by aesop (add norm [smul_def])

  

instance d : Algebra F (SkewPolynomial K) := SkewPolynomial.algebra

  

#check algebraMap K (SkewPolynomial K)

example : algebraMap K (SkewPolynomial K) := by exact?

  

variable (m : AlgHom F A (SkewPolynomial K))

#check fun a : A ↦ m a

  
  

structure DrinfeldModule (γ : AlgHom F A K) :=

map := AlgHom F A (SkewPolynomial K)

prop1 := fun a ↦ SkewPolynomial.coeff (map a) 0 = γ

prop2 := sorry
