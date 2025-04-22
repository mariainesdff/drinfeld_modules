import Mathlib

/-
We formalise here the second step of the set up in
Rosen's Number Theory in Function Field. (p.46)

That is, we show that, when `y` is transcendental over `F` then
`K/F(y)` is a finite extension.

-/

noncomputable section
section algebraic

variable (Fq F : Type*) [Field Fq] [Field F] [Algebra (RatFunc Fq) F]
variable [FunctionField Fq F] (y : F)

open Polynomial Algebra

def Polynomial.toAdjoin {R : Type*} [CommSemiring R] : R[X] → R[X]
  | p => Polynomial.aeval Polynomial.X p

def Polynomial.EquivAdjoinX {R : Type*} [CommSemiring R] :
    adjoin R {(X : R[X])} = R[X] := by
  rw [Algebra.adjoin_singleton_eq_range_aeval]
  have : Function.Surjective (Polynomial.aeval (R := R) (Polynomial.X : R[X])) := by
    sorry
  sorry


instance : Algebra Fq F :=
  ((algebraMap (RatFunc Fq) F).comp (algebraMap Fq (RatFunc Fq))).toAlgebra

#check Polynomial.aeval

example (h : IsAlgebraic (adjoin Fq {(RatFunc.X : RatFunc Fq)}) y) :
  IsAlgebraic (adjoin Fq {y}) ((algebraMap (RatFunc Fq) F) RatFunc.X) := by
  obtain ⟨f,hnezero,halg⟩ := h
  unfold IsAlgebraic
  sorry

#synth IsFractionRing Fq[X] (RatFunc Fq)


#synth Algebra Fq[X] (RatFunc Fq)

#check RatFunc.instIsFractionRingPolynomial Fq

instance : Algebra Fq[X] F :=
  ((algebraMap (RatFunc Fq) F).comp (algebraMap Fq[X] (RatFunc Fq))).toAlgebra

#check Polynomial.aeval

open IntermediateField

--example : y ∈ adjoin Fq {y} := by exact mem_adjoin_simple_self Fq y

-- The image of `X` under `algebraMap Fq[X] F`.
local notation "x" => algebraMap Fq[X] F X

example (h : IsAlgebraic Fq[X] y):
  IsAlgebraic (Algebra.adjoin Fq {y}) ((algebraMap Fq[X] F) X) := by
  obtain ⟨f,hnezero,halg⟩ := h
  unfold IsAlgebraic
  /-
  f : Fq[X][X]
  eval' f y : Adjoin Fq[X] {y}
  need : (Adjoin Fq {y}) [X]

  Fq[X][Y] = Fq[Y][X]
  -/


  --let g := Polynomial.aeval_Algebra y f
  --use f
  sorry


example (h : IsAlgebraic (Polynomial.aeval (R := Fq) ((algebraMap Fq[X] F) X)).range y):
  IsAlgebraic ((Polynomial.aeval (R := Fq) y).range) x := by
  obtain ⟨f,hnezero,halg⟩ := h
  sorry --use f


example (h : IsAlgebraic (MvPolynomial.aeval (R := Fq)
  (fun _ : Fin 1 ↦ ((algebraMap Fq[X] F) X))).range y):
  IsAlgebraic ((MvPolynomial.aeval (R := Fq) (fun _ : Fin 1 ↦ y)).range)
    ((algebraMap Fq[X] F) X) := by
  obtain ⟨f,hnezero,halg⟩ := h
  --use f
  sorry


variable (R : Type*) [Ring R]

def PolynomialPolynomial.swap : R[X][X] → R[X][X] := by
  intro p
  induction p using Polynomial.recOnHorner with
  | M0 => exact 0
  | MC p C hC hCnezero ha => sorry
  | MX => sorry


end algebraic

section WithPolynomial
/-
Here the idea is to get the following composition of maps
`F(x)[Y] → F[X][Y] → F[Y][X] → F(y)[X]`
where the first and the last map are given by something like `map (aeval x).toRingHom p`
and the middle map is `Polynomial.evalEval Y X`
-/

namespace Polynomial
open Polynomial.Bivariate

variable {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]

#check (Y : R[X][Y])

attribute [local instance] Polynomial.algebra
abbrev aevalAeval (x y : A) (p : R[X][Y]) : A := aeval x (aeval (C y) p)

def Bivariate.swap : R[X][Y] → R[X][Y] :=
  Polynomial.aevalAeval Y X

/-
Now if `aeval x y p = 0` then we should also have that `aeval y x p.swap = 0`.
-/

lemma test (x : A) (a b) :
    aeval x (algebraMap R[X] A[X] (monomial a b)) =
    aeval x (monomial a (algebraMap R A b)) := by
  --rw [Polynomial.algebraMap_def]
  sorry

attribute [-simp] coe_aeval_eq_eval

theorem Bivariate.aevalAeval_swap (x y : A) (p : R[X][Y]) (h : aevalAeval x y p = 0):
    aevalAeval y x (swap p) = 0 := by
  unfold swap aevalAeval at *
  rw [← h]
  clear h
  induction' p using Polynomial.induction_on' with p q hp hq
  · aesop
  · aesop
    induction' a using Polynomial.induction_on' with p q hp hq m b
    · aesop (add norm add_mul)
    · conv => right; left;
      sorry--rw [aeval_algebraMap_apply]


  -- nth_rewrite 6 [Polynomial.aeval_eq_sum_range]
  -- simp only [map_sum]
  -- conv => right; congr;
  --         · skip
  --         · ext x; rw [Polynomial.aeval_eq_sum_range]
  -- simp
  -- nth_rewrite 5 [Polynomial.aeval_eq_sum_range]
  -- let n := ((aeval (C x)) ((aeval Y) ((aeval (C Y)) p))).natDegree
  -- sorry


end Polynomial
end WithPolynomial

section Direct

/-
We can do instead
`F(x)[Y] → F[X][Y] → F[X](y) = F(y)[X]`
if we can prove the last equality
-/
open Polynomial Algebra
variable {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R[X] A]

instance : Algebra R A :=RingHom.toAlgebra (RingHom.comp (algebraMap R[X] A) C)

-- This is pretty much equivalent to showing `Bivariate.aevalAeval_swap`.
theorem Polynomial.adjoin_eq_polynomial_over_adjoin (y : A) :
    adjoin R[X] {y} = (adjoin R {y})[X] := by
  sorry

end Direct

section OldTry
/-
This is my first try. I keep it for reference. It does not work
because we can not do the pass through `F(x)[Y] → F(x,y) → F(y)[X]` as it these maps
are not isomorphisms.
-/

section RestrictedAeval
open IntermediateField Polynomial

variable (R : Type*) {A B : Type*} [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]

def Polynomial.aeval_Algebra (x : B) :=
  AlgHom.codRestrict (Polynomial.aeval (R := R) x) (Algebra.adjoin R {x}) (by
  intro x_1
  simp_all only [aeval_mem_adjoin_singleton])

theorem Polynomial.aeval_Algebra_surjective (x : B) :
    Function.Surjective (Polynomial.aeval_Algebra R x) := by
  rw [Function.Surjective]
  rintro ⟨a, hb⟩
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hb
  rcases hb with ⟨p, hp⟩
  use p; ext; exact hp

end RestrictedAeval

variable (Fq F : Type*) [Field Fq] [Field F] [Algebra (RatFunc Fq) F]
variable [FunctionField Fq F] (y : F)

open Polynomial

example (h : IsAlgebraic (Algebra.adjoin Fq {(algebraMap Fq[X] F) X}) y):
  IsAlgebraic (Algebra.adjoin Fq {y}) ((algebraMap Fq[X] F) X) := by
  obtain ⟨f,hnezero,halg⟩ := h
  unfold IsAlgebraic
  let g := aeval_Algebra _ y f
  let g' : Subalgebra.restrictScalars Fq (Algebra.adjoin ↥(Algebra.adjoin Fq {(algebraMap Fq[X] F) X}) {y}) :=
    ⟨g, by simp⟩
  rw [← Algebra.adjoin_union_eq_adjoin_adjoin, Set.union_comm,
    Algebra.adjoin_union_eq_adjoin_adjoin] at g'
  let g'' : (Algebra.adjoin ↥(Algebra.adjoin Fq {y}) {(algebraMap Fq[X] F) X}) :=
    ⟨g', by simp⟩
  have hpnezero : ∃ p ≠ 0, (Polynomial.aeval_Algebra (Algebra.adjoin Fq {y})
    ((algebraMap Fq[X] F) X) p = 0) := by
    by_contra!
    sorry
  obtain ⟨p, hpnezero, hp⟩ := hpnezero
  use p
  constructor
  · exact hpnezero
  · have hp' : (aeval_Algebra (↥(Algebra.adjoin Fq {y}))
      ((algebraMap Fq[X] F) X)) p = (0 : F) := by
      norm_num; exact hp
    rw [← hp']
    rfl
