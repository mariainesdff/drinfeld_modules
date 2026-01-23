/-
Copyright (c) 2025 María Inés de Frutos-Fernández, Xavier Généreux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: María Inés de Frutos-Fernández, Xavier Généreux
-/
import Mathlib.Algebra.Algebra.Pi
import Mathlib.Algebra.Algebra.Prod
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Algebra.Algebra.Tower
import DrinfeldModules.ForMathlib.Algebra.SkewPolynomial.Basic
import DrinfeldModules.ForMathlib.Algebra.SkewPolynomial.Coeff
import DrinfeldModules.ForMathlib.Algebra.SkewPolynomial.Degree.Definitions
import DrinfeldModules.ForMathlib.Algebra.SkewPolynomial.Degree.Domain
import DrinfeldModules.ForMathlib.Algebra.SkewPolynomial.Degree.Operations
import DrinfeldModules.ForMathlib.Algebra.SkewPolynomial.Degree.Support
import DrinfeldModules.ForMathlib.Algebra.SkewPolynomial.Degree.Units
--import Mathlib.Algebra.Polynomial.Eval.Algebra
--import Mathlib.Algebra.Polynomial.Eval.Degree
import DrinfeldModules.ForMathlib.Algebra.SkewPolynomial.Eval.Defs
import DrinfeldModules.ForMathlib.Algebra.SkewPolynomial.Monomial

/-!
# Theory of univariate polynomials

TODO: rewrite docs

We show that `SkewPolynomial A` is an R-algebra when `A` is an R-algebra.
We promote `eval₂` to an algebra hom in `aeval`.

## Main definitions

- `Polynomial.aeval`: given a valuation `x` of the variable in an `R`-algebra `A`, `aeval R A x` is
the unique `R`-algebra homomorphism from `SkewPolynomial R` to `A` sending `X` to `x`.

- `Polynomial.mapAlgHom` : given `φ : S →ₐ[R] S'`, `mapAlgHom φ` applies `φ` on the
coefficients of a polynomial in `SkewPolynomial S`.

-/

set_option autoImplicit false -- DO NOT DELETE BEFORE PRing

--assert_not_exists Ideal

noncomputable section

open Finset

open SkewPolynomial

namespace SkewPolynomial

universe u v w z

variable {R : Type u} {S : Type v} {T : Type w} {A : Type z} {A' B : Type*} {a b : R} {n : ℕ}

section CommSemiring

variable [CommSemiring R] [Semiring A] [MulSemiringAction (Multiplicative ℕ) A]
  [Algebra R A] [SMulCommClass (Multiplicative ℕ) R A] [Semiring B] [Algebra R B]
  {p q r : SkewPolynomial R}

instance instAlgebra : Algebra R (SkewPolynomial A) :=
  SkewMonoidAlgebra.instAlgebraOfSMulCommClass

@[simp]
theorem algebraMap_apply (r : R) : algebraMap R (SkewPolynomial A) r = C (algebraMap R A r) := rfl

/-- When we have `[CommSemiring R]`, the function `C` is the same as
  `algebraMap R (SkewPolynomial R)`.

(But note that `C` is defined when `R` is not necessarily commutative, in which case
`algebraMap` is not available.)

-- NOTE: This requires `SkewPolynomial R` to be commutative (so only applies in the trivial case).
-/
theorem C_eq_algebraMap [MulSemiringAction (Multiplicative ℕ) R]
    [SMulCommClass (Multiplicative ℕ) R R] (r : R) :  C r = algebraMap R (SkewPolynomial R) r :=
  rfl

@[simp]
theorem algebraMap_eq [MulSemiringAction (Multiplicative ℕ) R]
    [SMulCommClass (Multiplicative ℕ) R R] :
    algebraMap R (SkewPolynomial R) = CRingHom := rfl

/-- `SkewPolynomial.C` as an `AlgHom`. -/
@[simps! apply]
def CAlgHom : A →ₐ[R] (SkewPolynomial A) where
  toRingHom := CRingHom
  commutes' _ := rfl

/-- Extensionality lemma for algebra maps out of `A'[X]` over a smaller base ring than `A'`
-/
@[ext 1100]
theorem algHom_ext' {f g : (SkewPolynomial A) →ₐ[R] B}
    (hC : f.comp CAlgHom = g.comp CAlgHom)
    (hX : f X = g X) : f = g :=
  AlgHom.coe_ringHom_injective (ringHom_ext' (congr_arg AlgHom.toRingHom hC) hX)

instance subalgebraNontrivial [Nontrivial A] : Nontrivial (Subalgebra R (SkewPolynomial A)) :=
  ⟨⟨⊥, ⊤, by
      rw [Ne, SetLike.ext_iff, not_forall]
      refine ⟨X, ?_⟩
      simp only [Algebra.mem_bot, not_exists, Set.mem_range, iff_true, Algebra.mem_top,
        algebraMap_apply]
      intro x
      rw [ext_iff, not_forall]
      refine ⟨1, ?_⟩
      simp⟩⟩

@[simp]
theorem algHom_eval₂_algebraMap {R A B : Type*} [CommSemiring R] [Semiring A] [Semiring B]
    [MulSemiringAction (Multiplicative ℕ) A] [MulSemiringAction (Multiplicative ℕ) B]
    [Algebra R A] [Algebra R B] (p : (SkewPolynomial R)) {f : A →ₐ[R] B}
    (hf : ∀ (n : Multiplicative ℕ) (a : A), f (n • a) = n • f a) (a : A) :
    f (eval₂ (algebraMap R A) a p) = eval₂ (algebraMap R B) (f a) p := by
  simp only [eval₂_eq_sum, sum_def]
  simp only [map_sum, map_mul, AlgHom.commutes]
  congr
  ext d
  congr
  induction d with
  | zero => simp
  | succ d hd =>
    simp only [Function.iterate_succ', Function.comp_apply]
    simp [hf, hd]


-- these used to be about `algebraMap ℤ R`, but now the simp-normal form is `Int.castRingHom R`.
@[simp]
theorem ringHom_eval₂_intCastRingHom {R S : Type*} [Ring R] [MulSemiringAction (Multiplicative ℕ) R]
    [Ring S] [MulSemiringAction (Multiplicative ℕ) S] (p : SkewPolynomial ℤ) (f : R →+* S)
    (hf : ∀ (n : Multiplicative ℕ) (r : R), f (n • r) = n • f r) (r : R) :
    f (eval₂ (Int.castRingHom R) r p) = eval₂ (Int.castRingHom S) (f r) p :=
  algHom_eval₂_algebraMap p (f := f.toIntAlgHom) hf r


end CommSemiring

end SkewPolynomial
