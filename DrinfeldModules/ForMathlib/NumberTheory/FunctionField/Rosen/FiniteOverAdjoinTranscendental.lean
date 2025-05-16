import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.NumberTheory.FunctionField

/-
We formalise here the second step of the set up in
Rosen's Number Theory in Function Field. (p.46)

That is, we show that, when `y` is transcendental over `F` then
`K/F(y)` is a finite extension. -/

noncomputable section

section WithPolynomial
/-
Here the idea is to get the following composition of maps
`F(x)[Y] → F[X][Y] → F[Y][X] → F(y)[X]`
where the first and the last map are given by something like `map (aeval x).toRingHom p`
and the middle map is `Polynomial.evalEval Y X`
-/

namespace Algebra

open Polynomial
variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
/-
Xavier : The following definition is simple but I can't prove
`Algebra.Equiv_range_aeval_adjoin_singleton_apply` with it. -/
example (x : A) : (aeval (R := R) x).range ≃ₐ[R] adjoin R {x} := by
  rw [Algebra.adjoin_singleton_eq_range_aeval]

open Function in
def Equiv_range_aeval_adjoin_singleton  (x : A) :
  (aeval (R := R) x).range ≃ₐ[R] adjoin R {x} where
    toFun a := ⟨a.val, by simp [adjoin_singleton_eq_range_aeval _ x]⟩
    invFun a := ⟨a.val, by rw [← adjoin_singleton_eq_range_aeval _ x]; simp⟩
    left_inv := by unfold LeftInverse; simp
    right_inv := by unfold RightInverse LeftInverse; simp
    map_mul' := by simp
    map_add' := by simp
    commutes' r := by simp; rfl

@[simp]
theorem Equiv_range_aeval_adjoin_singleton_apply (x a : A)
    {h : a ∈ (aeval (R := R) x).range} :
    Equiv_range_aeval_adjoin_singleton x ⟨a, h⟩ =
      ⟨a, by rwa [adjoin_singleton_eq_range_aeval]⟩ := rfl

end Algebra

namespace Polynomial
open Polynomial.Bivariate Algebra

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

abbrev aevalAeval (x y : A) : R[X][Y] →ₐ[R] A :=
  ((aeval (R := A) x).restrictScalars R).comp
  (letI := Polynomial.algebra; (aeval (R := R[X]) (C y)).restrictScalars R)

theorem aevalAeval_eq_evalEval (x y : A) : ⇑(aevalAeval x y) = evalEval x y := by
  ext p; simp [aevalAeval, evalEval, aeval, eval, ofId]

def Bivariate.swap : R[X][Y] ≃ₐ[R] R[X][Y] := by
  apply AlgEquiv.ofAlgHom (aevalAeval (Y : R[X][Y]) (C X)) (aevalAeval (Y : R[X][Y]) (C X))
  · unfold aevalAeval
    ext n m <;> simp
  · unfold aevalAeval
    ext n m <;> simp

/-
Now we should have that `aeval y x p.swap = aeval x y p`. -/
theorem Bivariate.aevalAeval_swap (x y : A) (p : R[X][Y]):
    aevalAeval x y (swap p) = aevalAeval y x p := by
  unfold swap aevalAeval at *
  induction' p using Polynomial.induction_on' with p q hp hq
  · aesop
  · next n a =>
      simp_all
      induction' a using Polynomial.induction_on' with p q hp hq m b
      · aesop (add norm add_mul)
      · aesop

attribute [local instance] Polynomial.algebra in
theorem Bivariate.aveal_eq (x : A) (p : R[X][Y]) :
    aeval (C x) p = map (aeval x).toRingHom (swap p) := by
  simp only [AlgHom.toRingHom_eq_coe, swap, aevalAeval]
  induction' p using Polynomial.induction_on' with p q hp hq
  · aesop
  · next n a =>
      simp_all
      induction' a using Polynomial.induction_on' with p q hp hq m b
      · aesop (add norm add_mul)
      · aesop (add norm C_mul_X_pow_eq_monomial)

abbrev Transcendental.EquivPolynomial_range_aeval (x : A) (hx : Transcendental R x) :
    R[X] ≃ₐ[R] (aeval (R := R) x).range := by
  apply AlgEquiv.ofInjective _ <| transcendental_iff_injective.mp hx

theorem Transcendental.EquivPolynomial_range_aeval_def (x : A) (hx : Transcendental R x) (p : R[X]) :
    EquivPolynomial_range_aeval x hx p = aeval (R := R) x p := rfl

theorem Transcendental.EquivPolynomial_range_aeval_def' (x : A) (hx : Transcendental R x) (p : R[X]) :
    EquivPolynomial_range_aeval x hx p = (⟨aeval (R := R) x p, by simp⟩: (aeval x).range) := rfl

abbrev Transcendental.EquivPolynomial_adjoin (x : A) (hx : Transcendental R x) :
    R[X] ≃ₐ[R] adjoin R {x} := by
  apply (EquivPolynomial_range_aeval x hx).trans (Equiv_range_aeval_adjoin_singleton x)

abbrev Bivariate.instFirstEquiv (x : A) (hx : Transcendental R x) :
    R[X][Y] ≃ₐ[R] (adjoin R {x})[X] := mapAlgEquiv (Transcendental.EquivPolynomial_adjoin x hx)

lemma aeval_rangeRestrict (x : A) (p : R[X]) :
    (aeval x).rangeRestrict p = (⟨aeval x p, by simp⟩ : (aeval x).range) := rfl

theorem Bivariate.instFirstEquiv_apply (x : A) (hx : Transcendental R x) (p : R[X][Y]) :
  instFirstEquiv x hx p = mapAlgHom
    ((Equiv_range_aeval_adjoin_singleton x).toAlgHom.comp (aeval x).rangeRestrict) p := rfl

attribute [local instance] algebra in
theorem Bivariate.instFirstEquiv_swap_eq_aeval (x : A) (p : R[X][Y]) (hx : Transcendental R x) :
    instFirstEquiv x hx (swap p) = aeval (C ⟨x, self_mem_adjoin_singleton R x⟩) p := by
  simp only [AlgHom.toRingHom_eq_coe, swap, aevalAeval, instFirstEquiv_apply]
  induction p using Polynomial.induction_on' with
  | add => aesop
  | monomial n a =>
      simp_all
      induction a using Polynomial.induction_on' with
      | add => aesop (add norm add_mul)
      | monomial =>
          aesop (add norm [aeval_rangeRestrict, C_mul_X_pow_eq_monomial])

variable {B : Type*} [CommRing B] [Algebra A B] [Algebra R B] [IsScalarTower R A B]

attribute [local instance] Polynomial.algebra in
theorem Bivariate.aeval_aeval_eq_aeval_instFirstEquiv (x : A) (y : B) (hx : Transcendental R x)
    (p : R[X][Y]) : aeval (algebraMap A B x)
    (aeval (C (⟨y, self_mem_adjoin_singleton R y⟩ : adjoin R {y})) p) =
    aeval y (instFirstEquiv x hx p) := by
  unfold instFirstEquiv
  induction p using Polynomial.induction_on' with
  | add => simp_all only [map_add]
  | monomial n a =>
      simp_all
      induction a using Polynomial.induction_on' with
      | add => simp_all only [map_add, add_mul]
      | monomial => simp [aeval_monomial, Transcendental.EquivPolynomial_range_aeval_def',
                      Subalgebra.algebraMap_eq, IsScalarTower.algebraMap_apply R A B]

theorem Bivariate.alg_adjoin (x : A) (y : B) (hx : Transcendental R x) (hy : Transcendental R y)
    (h : IsAlgebraic (adjoin R {x}) y) :
    IsAlgebraic (adjoin R {y}) (algebraMap A B x) := by
  obtain ⟨f, hnezero, halg⟩ := h
  unfold IsAlgebraic
  use (instFirstEquiv y hy) (swap ((instFirstEquiv x hx).symm f))
  constructor
  · simp_rw [← AlgEquiv.trans_apply]
    rwa [map_ne_zero_iff _ (by apply AlgEquiv.injective)]
  simp [← halg, instFirstEquiv_swap_eq_aeval, aeval_aeval_eq_aeval_instFirstEquiv x y hx]

end Polynomial

section FunctionField

open IntermediateField RatFunc

variable {Fq K : Type*} [Field Fq] [Field K] [Algebra Fq K] [Algebra (RatFunc Fq) K]
  [IsScalarTower Fq (RatFunc Fq) K] [FunctionField Fq K]

variable {y : K} (hy : y ∉ algebraicClosure Fq K)

-- TODO: rename Transcendental to IsTranscendental.
lemma RatFunc.isTranscendental_X : Transcendental Fq (X : RatFunc Fq) := by sorry

example : FiniteDimensional Fq⟮y⟯ K := by
  have : Algebra (RatFunc ↥(algebraicClosure Fq K)) K := sorry
  have : IsAlgebraic (RatFunc (algebraicClosure Fq K)) y := sorry
  have : IsAlgebraic (RatFunc Fq) y := sorry
  have : FiniteDimensional Fq⟮y⟯ Fq⟮y⟯⟮(algebraMap _ K (RatFunc.X : RatFunc Fq))⟯ := sorry
  have : FiniteDimensional Fq⟮y⟯⟮(algebraMap _ K (RatFunc.X : RatFunc Fq))⟯ K := sorry
  exact FiniteDimensional.trans Fq⟮y⟯ Fq⟮y⟯⟮(algebraMap _ K (RatFunc.X : RatFunc Fq))⟯ K

end FunctionField
