/-
Copyright (c) 2026 María Inés de Frutos-Fernández, Xavier Généreux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: María Inés de Frutos-Fernández, Xavier Généreux
-/
import DrinfeldModules.ForMathlib.Algebra.SkewPolynomial.Eval.Defs
import DrinfeldModules.ForMathlib.Algebra.SkewPolynomial.Monomial
import Mathlib.Algebra.Algebra.Subalgebra.Lattice

/-!
# Theory of univariate skew polynomials

We show that `SkewPolynomial A` is an R-algebra when `A` is an R-algebra, assuming that `A` is
endowed with a `MulSemiringAction (Multiplicative ℕ) A` which commutes with the `R`-action on `A`.
.

## Main results

* `SkewPolynomial.algHom_eval₂_algebraMap`: given `p : R{τ}` and `f : A →ₐ[R] B` such that
  `∀ (n : Multiplicative ℕ) (a : A), f (n • a) = n • f a`, then for all `a : A` we have
  `f (eval₂ (algebraMap R A) a p) = eval₂ (algebraMap R B) (f a) p`. That is, `eval₂` commutes with
  compatible `R`-algebra maps to `A` and `B`.

-/

noncomputable section

open Finset

open SkewPolynomial

namespace SkewPolynomial

section Semiring

variable {R : Type*} [Semiring R] [MulSemiringAction (Multiplicative ℕ) R]

instance instMulSemiringAction : MulSemiringAction (Multiplicative ℕ) (SkewPolynomial R) where
  one_smul r := by simp
  mul_smul n m p := by
    induction p using SkewPolynomial.induction_on with
    | C r => simp [mul_smul n m r]
    | add p q hp hq => simp [hp, hq]
    | monomial k r h =>
      by_cases hr : r = 0
      · simp [hr]
      · simp only [smul_def, sum_def]
        by_cases hmr : m • r = 0
        · simp [mul_smul n m r, hmr]
        · simp [support_monomial _ hmr, mul_smul n m r, coeff_monomial, support_C_mul_X_pow _ hr]
  smul_zero r := by simp
  smul_add n p q := by simp
  smul_one n := by simp [← C_1]
  smul_mul n p q := by
    ext d
    simp only [coeff_smul, coeff_mul, Finset.smul_sum, smul_mul']
    apply Finset.sum_congr rfl (fun k _ ↦ ?_)
    congr 1
    induction k.1 with
    | zero => simp
    | succ k hk =>
      simp [-Function.iterate_succ, Function.iterate_succ', ← hk, ← mul_smul, mul_comm]

lemma φ_X : φ (X : SkewPolynomial R) = X := by
  simp [MulSemiringAction.toRingHom_apply, smul_X]

lemma iterate_φ_X (n : ℕ) : φ^[n] (X : SkewPolynomial R) = X := by
  induction n with
  | zero => simp
  | succ n hn => simp [hn]

end Semiring

section CommSemiring

variable {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
  [MulSemiringAction (Multiplicative ℕ) A] [SMulCommClass (Multiplicative ℕ) R A]

/-- The instance `Algebra R (SkewPolynomial A) ` whenever we have `Algebra R A`, and that `A` is
endowed with a `MulSemiringAction (Multiplicative ℕ) A` which commutes with the `R`-action on `A`.
In particular this provides the instance `Algebra R (SkewPolynomial R)`. -/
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
theorem algebraMap_eq_C [MulSemiringAction (Multiplicative ℕ) R]
    [SMulCommClass (Multiplicative ℕ) R R] (r : R) : algebraMap R (SkewPolynomial R) r = C r :=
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

/-- Extensionality lemma for algebra maps out of `SkewPolynomial A` over a smaller
  base ring than `A`. -/
@[ext 1100]
theorem algHom_ext' {B : Type*} [Semiring B] [Algebra R B] {f g : SkewPolynomial A →ₐ[R] B}
    (hC : f.comp CAlgHom = g.comp CAlgHom) (hX : f X = g X) : f = g :=
  AlgHom.toRingHom_injective (ringHom_ext' (congr_arg AlgHom.toRingHom hC) hX)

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


/-- Given `p : R{τ}` and `f : A →ₐ[R] B` which commutes with the action of `Multiplicative ℕ`,
  we have for all `a : A` the equality
  `f (eval₂ (algebraMap R A) a p) = eval₂ (algebraMap R B) (f a) p`.
  That is, `eval₂` commutes with compatible `R`-algebra maps to `A` and `B`. -/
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

@[simp]
theorem ringHom_eval₂_intCastRingHom {R S : Type*} [Ring R] [MulSemiringAction (Multiplicative ℕ) R]
    [Ring S] [MulSemiringAction (Multiplicative ℕ) S] (p : SkewPolynomial ℤ) (f : R →+* S)
    (hf : ∀ (n : Multiplicative ℕ) (r : R), f (n • r) = n • f r) (r : R) :
    f (eval₂ (Int.castRingHom R) r p) = eval₂ (Int.castRingHom S) (f r) p :=
  algHom_eval₂_algebraMap p (f := f.toIntAlgHom) hf r

end CommSemiring

end SkewPolynomial
