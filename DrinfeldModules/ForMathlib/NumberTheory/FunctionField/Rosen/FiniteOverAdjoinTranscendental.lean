import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.NumberTheory.FunctionField
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import DrinfeldModules.ForMathlib.NumberTheory.FunctionField.Rosen.ConstantExtensions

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

open Polynomial Algebra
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

#check Algebra.ofId

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

abbrev aevalAeval (x y : A) : R[X][Y] →ₐ[R] A :=
  ((aeval (R := A) x).restrictScalars R).comp
  (letI := Polynomial.algebra; (aeval (R := R[X]) (C y)).restrictScalars R)

theorem aevalAeval_eq_evalEval (x y : A) : ⇑(aevalAeval x y) = evalEval x y := by
  ext p; simp [aevalAeval, evalEval, aeval, eval, Algebra.ofId]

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
    R[X] ≃ₐ[R] Algebra.adjoin R {x} := by
  apply (EquivPolynomial_range_aeval x hx).trans (Algebra.Equiv_range_aeval_adjoin_singleton x)

abbrev Bivariate.instFirstEquiv (x : A) (hx : Transcendental R x) :
    R[X][Y] ≃ₐ[R] (Algebra.adjoin R {x})[X] := mapAlgEquiv (Transcendental.EquivPolynomial_adjoin x hx)

lemma aeval_rangeRestrict (x : A) (p : R[X]) :
    (aeval x).rangeRestrict p = (⟨aeval x p, by simp⟩ : (aeval x).range) := rfl

theorem Bivariate.instFirstEquiv_apply (x : A) (hx : Transcendental R x) (p : R[X][Y]) :
  instFirstEquiv x hx p = mapAlgHom
    ((Algebra.Equiv_range_aeval_adjoin_singleton x).toAlgHom.comp (aeval x).rangeRestrict) p := rfl

attribute [local instance] algebra in
theorem Bivariate.instFirstEquiv_swap_eq_aeval (x : A) (p : R[X][Y]) (hx : Transcendental R x) :
    instFirstEquiv x hx (swap p) = aeval (C ⟨x, Algebra.self_mem_adjoin_singleton R x⟩) p := by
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
    (aeval (C (⟨y, Algebra.self_mem_adjoin_singleton R y⟩ : Algebra.adjoin R {y})) p) =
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
    (h : IsAlgebraic (Algebra.adjoin R {x}) y) :
    IsAlgebraic (Algebra.adjoin R {y}) (algebraMap A B x) := by
  obtain ⟨f, hnezero, halg⟩ := h
  unfold IsAlgebraic
  use (instFirstEquiv y hy) (swap ((instFirstEquiv x hx).symm f))
  constructor
  · simp_rw [← AlgEquiv.trans_apply]
    rwa [map_ne_zero_iff _ (by apply AlgEquiv.injective)]
  simp [← halg, instFirstEquiv_swap_eq_aeval, aeval_aeval_eq_aeval_instFirstEquiv x y hx]


theorem _root_.Bivariate.alg_adjoin' (x y : A) (hx : Transcendental R x) (hy : Transcendental R y)
    (h : IsAlgebraic (Algebra.adjoin R {x}) y) :
    IsAlgebraic (Algebra.adjoin R {y}) (x) := by
  apply Bivariate.alg_adjoin x y hx hy h

end Polynomial

section IntermediateField

variable {A B C : Type*} [Field A] [Field B] [Field C] [Algebra A B] [Algebra B C] [Algebra A C]
variable [IsScalarTower A B C] (a : B)

open IntermediateField

def RingHom.adjoin_algebraMap : A⟮a⟯ →+* A⟮(Algebra.ofId B C).restrictScalars A a⟯ where
  toFun x := ⟨((Algebra.ofId B C).restrictScalars A) (IntermediateField.val A⟮a⟯ x), by
    simp only [← Set.image_singleton]
    rw [← IntermediateField.adjoin_map A {a}, ←  IntermediateField.mem_carrier]
    simp
    use x
    simp⟩
  map_one' := by ext; simp
  map_mul' := by simp
  map_zero' := by ext; simp
  map_add' := by simp

instance : Algebra A⟮a⟯ A⟮(Algebra.ofId B C).restrictScalars A a⟯ :=
  RingHom.toAlgebra (RingHom.adjoin_algebraMap a)

instance : Algebra A⟮a⟯ A⟮(algebraMap B C) a⟯ :=
  RingHom.toAlgebra (RingHom.adjoin_algebraMap a)

instance : IsScalarTower A⟮a⟯ A⟮(Algebra.ofId B C).restrictScalars A a⟯ C := by
  apply IsScalarTower.of_algebraMap_eq' (by rfl)

instance : IsScalarTower A⟮a⟯ A⟮(algebraMap B C) a⟯ C := by
  apply IsScalarTower.of_algebraMap_eq' (by rfl)

end IntermediateField

section FunctionField

open IntermediateField RatFunc

variable {Fq K : Type*} [Field Fq] [Field K] [Algebra Fq K] [Algebra (RatFunc Fq) K]
  [IsScalarTower Fq (RatFunc Fq) K] [FunctionField Fq K]

variable {y : K} (hy : y ∉ algebraicClosure Fq K)

#check Algebra.algHom Fq (Polynomial Fq) (RatFunc Fq) 0

-- TODO: rename Transcendental to IsTranscendental.
lemma RatFunc.isTranscendental_X : Transcendental Fq (X : RatFunc Fq) := by
  rw [← RatFunc.algebraMap_X, transcendental_algebraMap_iff]
  · exact Polynomial.transcendental_X Fq
  · exact algebraMap_injective Fq

local instance : Algebra (Polynomial (algebraicClosure Fq K)) K :=
  RingHom.toAlgebra (Polynomial.aeval (R := (algebraicClosure Fq K)) (algebraMap (RatFunc Fq) K RatFunc.X))

example : Algebra.adjoin Fq {(Polynomial.X : Polynomial Fq)} = ⊤ := by exact Polynomial.adjoin_X
example : Polynomial Fq ≃ₐ[Fq] Algebra.adjoin Fq {(Polynomial.X : Polynomial Fq)}   := by
  refine Polynomial.Transcendental.EquivPolynomial_adjoin Polynomial.X ?_
  exact Polynomial.transcendental_X Fq

--TODO:
def FiniteDimensional.adjoin_X : FiniteDimensional Fq⟮(X : RatFunc Fq)⟯ K := by
  have : FiniteDimensional Fq⟮(X : RatFunc Fq)⟯ (RatFunc Fq) := by
    let instFin : Module.Finite Fq⟮(X : RatFunc Fq)⟯ Fq⟮(X : RatFunc Fq)⟯ := by exact Module.Finite.self _
    apply FiniteDimensional.of_surjective (Algebra.ofId Fq⟮(X : RatFunc Fq)⟯ (RatFunc Fq)).toLinearMap
    unfold Function.Surjective
    simp
    intro b; use b
    have : b ∈ IntermediateField.adjoin Fq {(X : RatFunc Fq)} := by
      refine (mem_adjoin_simple_iff Fq b).mpr ?_
      induction b using RatFunc.induction_on with
      | f a b hb =>
        use a, b
        simp_rw [← RatFunc.algebraMap_X]
        have (p : Polynomial Fq) : (algebraMap (Polynomial Fq) (RatFunc Fq)) p  =
          (Polynomial.aeval ((algebraMap (Polynomial Fq) (RatFunc Fq)) Polynomial.X)) p := by
          induction p using Polynomial.induction_on' with
          | add p q hp hq => simp_all
          | monomial n a => simp [← Polynomial.C_mul_X_pow_eq_monomial]
        simp_all
    use this
    rfl
  exact Module.Finite.trans (RatFunc Fq) K

def Algebra.isAlgebraic.adjoin_X : Algebra.IsAlgebraic (↥Fq⟮(X : RatFunc Fq)⟯) K := by
  letI := FiniteDimensional.adjoin_X (Fq := Fq) (K := K)
  apply Algebra.IsAlgebraic.of_finite

theorem FiniteDimensional.adjoin_algebraMap_X :
    FiniteDimensional (Fq⟮(algebraMap _ K (RatFunc.X : RatFunc Fq))⟯) K := by
letI := FiniteDimensional.adjoin_X (Fq := Fq) (K := K)
let alg : Algebra Fq⟮X⟯ (Fq⟮(algebraMap _ K (RatFunc.X : RatFunc Fq))⟯) := by
  exact instAlgebraSubtypeMemIntermediateFieldAdjoinSingletonSetCoeRingHomAlgebraMap_drinfeldModules X
have : IsScalarTower Fq⟮(RatFunc.X : RatFunc Fq)⟯ (Fq⟮(algebraMap _ K (RatFunc.X : RatFunc Fq))⟯) K := by
  exact instIsScalarTowerSubtypeMemIntermediateFieldAdjoinSingletonSetCoeRingHomAlgebraMap_drinfeldModules X
apply Module.Finite.of_restrictScalars_finite Fq⟮(X : RatFunc Fq)⟯ _ _

theorem Algebra.IsAlgebraic.adjoin_X  :
    Algebra.IsAlgebraic (Fq⟮(algebraMap _ K (RatFunc.X : RatFunc Fq))⟯) K := by
  letI := Algebra.isAlgebraic.adjoin_X (Fq := Fq) (K := K)
  let alg : Algebra Fq⟮X⟯ (Fq⟮(algebraMap _ K (RatFunc.X : RatFunc Fq))⟯) := by
    exact instAlgebraSubtypeMemIntermediateFieldAdjoinSingletonSetCoeRingHomAlgebraMap_drinfeldModules X
  let t : IsScalarTower Fq⟮(RatFunc.X : RatFunc Fq)⟯ (Fq⟮(algebraMap _ K (RatFunc.X : RatFunc Fq))⟯) K := by
    exact instIsScalarTowerSubtypeMemIntermediateFieldAdjoinSingletonSetCoeRingHomAlgebraMap_drinfeldModules X
  apply Algebra.IsAlgebraic.tower_top (K := Fq⟮(X : RatFunc Fq)⟯) (Fq⟮(algebraMap _ K (RatFunc.X : RatFunc Fq))⟯)



example (hy : Transcendental Fq y) : FiniteDimensional Fq⟮y⟯ K := by
  let Fqyx := restrictScalars Fq Fq⟮y⟯⟮(algebraMap _ K (RatFunc.X : RatFunc Fq))⟯
  let Fqxy := restrictScalars Fq Fq⟮(algebraMap _ K (RatFunc.X : RatFunc Fq))⟯⟮y⟯
  have : Algebra (RatFunc ↥(algebraicClosure Fq K)) K := by
    letI := instFaithfulSMulPolynomialSubtypeMemIntermediateField_drinfeldModules
      Fq K (algebraicClosure Fq K)
    apply Polynomial.Algebra.liftAlgebra
  --have : IsAlgebraic (RatFunc (algebraicClosure Fq K)) y := sorry
  --have : IsAlgebraic (RatFunc Fq) y := sorry
  have : IsAlgebraic Fq⟮y⟯ (algebraMap _ K (RatFunc.X : RatFunc Fq)) := by
    rw [IntermediateField.isAlgebraic_adjoin_iff]
    apply Bivariate.alg_adjoin'
    · rw [transcendental_algebraMap_iff]
      · exact RatFunc.isTranscendental_X
      · exact FaithfulSMul.algebraMap_injective (RatFunc Fq) K
    · exact hy
    · letI := Algebra.IsAlgebraic.adjoin_X (Fq := Fq) (K := K)
      rw [← IntermediateField.isAlgebraic_adjoin_iff]
      exact Algebra.IsAlgebraic.isAlgebraic y
  /-
  Here I need to use the fact that adjoin an algebraic element results in a FiniteDim ext.
  -/
  let alg1 : Algebra Fq⟮y⟯ Fqyx :=
    instAlgebraSubtypeMem_1 (↥Fq⟮y⟯)⟮(algebraMap (RatFunc Fq) K) X⟯
  let alg2 : Algebra Fq⟮(algebraMap _ K (RatFunc.X : RatFunc Fq))⟯ Fqxy :=
    instAlgebraSubtypeMem_1 Fq⟮(algebraMap _ K (RatFunc.X : RatFunc Fq))⟯⟮y⟯


  have : FiniteDimensional Fq⟮y⟯ Fqyx := by
    apply IntermediateField.adjoin.finiteDimensional
    exact isAlgebraic_iff_isIntegral.mp this
  /-
  Here I need to use that K/F(x) is a finite extension so what can I say?
  -/
  have : FiniteDimensional Fqyx K := by
    letI := FiniteDimensional.adjoin_algebraMap_X (Fq := Fq) (K := K)
    unfold Fqyx
    rw [adjoin_simple_comm]
    have : IsScalarTower (Fq⟮(algebraMap _ K (RatFunc.X : RatFunc Fq))⟯) Fqxy K := isScalarTower_mid' (Fq⟮(algebraMap (RatFunc Fq) K) X⟯)⟮y⟯
    apply FiniteDimensional.right (F := Fq⟮(algebraMap _ K (RatFunc.X : RatFunc Fq))⟯)
  have : IsScalarTower (↥Fq⟮y⟯) Fqyx K := isScalarTower_mid' (↥Fq⟮y⟯)⟮(algebraMap (RatFunc Fq) K) X⟯
  exact FiniteDimensional.trans Fq⟮y⟯ Fqyx K

end FunctionField
