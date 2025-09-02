import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.NumberTheory.FunctionField
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure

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


-- See #27637
@[simp]
theorem Subalgebra.algebraMap_apply_mk {B : Type*} [CommRing B] [Algebra A B]
    {S : Subalgebra R A} (a : A) (ha : a ∈ S) :
  algebraMap S B (⟨a, ha⟩ : S) = algebraMap A B a := rfl

-- See #27637
@[simp]
theorem Subalgebra.mk_algebraMap_apply {B : Type*} [CommRing B] [Algebra A B]
    {S : Subalgebra A B} (a : A) (ha : algebraMap A B a ∈ S) :
  ⟨(algebraMap A B) a, ha⟩ = (algebraMap A S) a := rfl

-- See #27637
theorem Subalgebra.algebraMap_def {R A B : Type*} [CommSemiring R] [CommSemiring A] [Semiring B]
    [Algebra R A] [Algebra A B] {S : Subalgebra R A} (a : S) :
  algebraMap S B a = algebraMap A B a := rfl

-- TODO: PR this and the following apply lemmas. (Needs #27637)
open Function in
def Equiv_range_aeval_adjoin_singleton (x : A) :
  (aeval (R := R) x).range ≃ₐ[R] adjoin R {x} where
    toFun a := ⟨a.val, by simp [adjoin_singleton_eq_range_aeval _ x]⟩
    invFun a := ⟨a.val, by simp [← adjoin_singleton_eq_range_aeval _ x]⟩
    left_inv := by simp [LeftInverse]
    right_inv := by simp [RightInverse, LeftInverse]
    map_mul' := by simp
    map_add' := by simp
    commutes' r := by simp

@[simp]
theorem Equiv_range_aeval_adjoin_singleton_apply (x a : A) {h : a ∈ (aeval (R := R) x).range} :
    Equiv_range_aeval_adjoin_singleton x ⟨a, h⟩ = ⟨a, by rwa [adjoin_singleton_eq_range_aeval]⟩ :=
  rfl

@[simp]
theorem Equiv_range_aeval_adjoin_singleton_apply' (x : A) {s : (aeval (R := R) x).range} :
    Equiv_range_aeval_adjoin_singleton x s = ⟨s, by simp_all [adjoin_singleton_eq_range_aeval]⟩ :=
  rfl

end Algebra

namespace Polynomial
open Polynomial.Bivariate Algebra

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

-- -- See #27636
-- abbrev aevalAeval (x y : A) : R[X][Y] →ₐ[R] A :=
--   ((aeval x).restrictScalars R).comp
--     (letI := Polynomial.algebra; (aeval (R := R[X]) (C y)).restrictScalars R)

-- -- See #27636
-- theorem aevalAeval_eq_evalEval (x y : A) : ⇑(aevalAeval x y) = evalEval x y := by
--   ext p; simp [aevalAeval, evalEval, aeval, eval, Algebra.ofId]

-- -- See #27636
-- def Bivariate.swap : R[X][Y] ≃ₐ[R] R[X][Y] := by
--   apply AlgEquiv.ofAlgHom (aevalAeval (Y : R[X][Y]) (C X)) (aevalAeval (Y : R[X][Y]) (C X))
--     <;> (ext n m <;> simp)

-- -- See #27636
-- /--
-- Evaluating `swap p` at `x`, `y` is the same as evaluating `p` at `y` `x`. -/
-- theorem Bivariate.aevalAeval_swap (x y : A) (p : R[X][Y]):
--     aevalAeval x y (swap p) = aevalAeval y x p := by
--   unfold swap aevalAeval at *
--   induction p using Polynomial.induction_on' with
--   | add => aesop
--   | monomial n a =>
--     simp_all
--     induction a using Polynomial.induction_on'
--       <;> aesop (add norm add_mul)

-- -- See #27636
-- attribute [local instance] Polynomial.algebra in
-- theorem Bivariate.aveal_eq (x : A) (p : R[X][Y]) :
--     aeval (C x) p = map (aeval x).toRingHom (swap p) := by
--   simp only [AlgHom.toRingHom_eq_coe, swap, aevalAeval]
--   induction' p using Polynomial.induction_on' with p q hp hq
--   · aesop
--   · next n a =>
--       simp_all
--       induction' a using Polynomial.induction_on' with p q hp hq m b
--         <;> aesop (add norm [add_mul, C_mul_X_pow_eq_monomial])

abbrev Transcendental.EquivPolynomial_range_aeval (x : A) (hx : Transcendental R x) :
    R[X] ≃ₐ[R] (aeval (R := R) x).range := by
  apply AlgEquiv.ofInjective _ <| transcendental_iff_injective.mp hx

@[simp]
theorem Transcendental.EquivPolynomial_range_aeval_def (x : A) (hx : Transcendental R x) (p : R[X]) :
    EquivPolynomial_range_aeval x hx p = aeval (R := R) x p := rfl

@[simp]
theorem Transcendental.EquivPolynomial_range_aeval_def' (x : A) (hx : Transcendental R x) (p : R[X]) :
    EquivPolynomial_range_aeval x hx p = (⟨aeval (R := R) x p, by simp⟩: (aeval x).range) := rfl

def Transcendental.EquivPolynomial_adjoin (x : A) (hx : Transcendental R x) :
    R[X] ≃ₐ[R] Algebra.adjoin R {x} := by
  apply (EquivPolynomial_range_aeval x hx).trans (Algebra.Equiv_range_aeval_adjoin_singleton x)

@[simp]
theorem Transcendental.EquivPolynomial_adjoin_def (x : A) (hx : Transcendental R x) (p : R[X]) :
    EquivPolynomial_adjoin x hx p = aeval (R := R) x p := rfl

@[simp]
theorem Transcendental.EquivPolynomial_adjoin_def' (x : A) (hx : Transcendental R x) (p : R[X]) :
    EquivPolynomial_adjoin x hx p = (⟨aeval (R := R) x p, by simp⟩: Algebra.adjoin R {x}) := rfl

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
  simp only [swap, aevalAeval, instFirstEquiv_apply]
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
      simp_all [aeval_algebraMap_apply]

theorem Bivariate.alg_adjoin (x : A) (y : B) (hx : Transcendental R x) (hy : Transcendental R y)
    (h : IsAlgebraic (Algebra.adjoin R {x}) y) :
    IsAlgebraic (Algebra.adjoin R {y}) (algebraMap A B x) := by
  obtain ⟨f, hnezero, halg⟩ := h
  unfold IsAlgebraic
  use (instFirstEquiv y hy) (swap ((instFirstEquiv x hx).symm f))
  constructor
  · simp_rw [← AlgEquiv.trans_apply]
    rwa [map_ne_zero_iff _ (by apply AlgEquiv.injective)]
  sorry
  --simp [← halg, instFirstEquiv_swap_eq_aeval, aeval_aeval_eq_aeval_instFirstEquiv x y hx]


theorem _root_.Bivariate.alg_adjoin' (x y : A) (hx : Transcendental R x) (hy : Transcendental R y)
    (h : IsAlgebraic (Algebra.adjoin R {x}) y) :
    IsAlgebraic (Algebra.adjoin R {y}) (x) := by
  apply Bivariate.alg_adjoin x y hx hy h

end Polynomial

section IntermediateField

variable {A B C : Type*} [Field A] [Field B] [Field C] [Algebra A B] [Algebra B C] [Algebra A C]
variable [IsScalarTower A B C] (a : B)

open IntermediateField

-- Xavier: How should we PR this? (Is there a more general statement that would subsume this?)
def RingHom.adjoin_algebraMap : A⟮a⟯ →+* A⟮((algebraMap B C) a)⟯ :=
  RingHom.codRestrict (((Algebra.ofId B C).restrictScalars A).comp (IntermediateField.val A⟮a⟯)) _
   (fun x ↦ by
    rw [show (algebraMap B C) a = (Algebra.ofId B C).restrictScalars A a by rfl,
      ← Set.image_singleton, ← IntermediateField.adjoin_map A {a}]
    use x
    simp)

instance instAlgebraAdjoin_algebraMap : Algebra A⟮a⟯ A⟮(algebraMap B C) a⟯ :=
  RingHom.toAlgebra (RingHom.adjoin_algebraMap a)

instance instIsScalarTowerAdjoin_algebraMap : IsScalarTower A⟮a⟯ A⟮(algebraMap B C) a⟯ C :=
  IsScalarTower.of_algebraMap_eq' (by rfl)

end IntermediateField

section FunctionField

open IntermediateField RatFunc

variable {Fq K : Type*} [Field Fq] [Field K] [Algebra (RatFunc Fq) K] [FunctionField Fq K]

-- TODO: rename Transcendental to IsTranscendental.
-- See #27823 (transcendental_X)
-- lemma RatFunc.isTranscendental_X : Transcendental Fq (X : RatFunc Fq) := by
--   rw [← RatFunc.algebraMap_X, transcendental_algebraMap_iff (algebraMap_injective Fq)]
--   exact Polynomial.transcendental_X Fq

-- -- See #27822
-- @[simp]
-- lemma RatFunc.algebraMap_monomial (n : ℕ) (a : Fq) :
--     (algebraMap (Polynomial Fq) (RatFunc Fq)) ((Polynomial.monomial n) a) = C a * X ^ n := by
--   simp [← Polynomial.C_mul_X_pow_eq_monomial]

-- -- See #27822 (aeval_X_left_eq_algebraMap)
-- lemma RatFunc.algebraMap_eq_aeval_X_left (p : Polynomial Fq) :
--     (algebraMap (Polynomial Fq) (RatFunc Fq)) p = (Polynomial.aeval (X : RatFunc Fq)) p := by
--   induction p using Polynomial.induction_on' <;> simp_all

-- TODO: rename the following lemmas.
/- Xavier: Should this be proved with `functionField_iff` by proving that
  `Fq⟮X⟯ ≃ (RatFunc Fq)` and that we get the necessary instances
  (`Algebra Fq[X] Fq⟮X⟯` and `IsFractionRing Fq[X] Fq⟮X⟯`) from the morphism.-/
lemma FiniteDimensional.adjoin_X : FiniteDimensional Fq⟮(X : RatFunc Fq)⟯ K := by
  have : FiniteDimensional Fq⟮(X : RatFunc Fq)⟯ (RatFunc Fq) := by
    let instFin : Module.Finite Fq⟮(X : RatFunc Fq)⟯ Fq⟮(X : RatFunc Fq)⟯ := Module.Finite.self _
    apply FiniteDimensional.of_surjective
      (Algebra.ofId Fq⟮(X : RatFunc Fq)⟯ (RatFunc Fq)).toLinearMap
    intro b
    use ⟨b, by
      rw [mem_adjoin_simple_iff Fq b]
      induction b using RatFunc.induction_on with
      | f a b hb => use a, b; simp_all [aeval_X_left_eq_algebraMap]⟩
    rfl
  exact Module.Finite.trans (RatFunc Fq) K

lemma Algebra.isAlgebraic.adjoin_X : Algebra.IsAlgebraic (↥Fq⟮(X : RatFunc Fq)⟯) K :=
  letI := FiniteDimensional.adjoin_X (Fq := Fq) (K := K)
  Algebra.IsAlgebraic.of_finite _ _

variable [Algebra Fq K] [IsScalarTower Fq (RatFunc Fq) K]

theorem FiniteDimensional.adjoin_algebraMap_X :
    FiniteDimensional (Fq⟮(algebraMap _ K (X : RatFunc Fq))⟯) K :=
  letI := FiniteDimensional.adjoin_X (Fq := Fq) (K := K)
  have : IsScalarTower Fq⟮(X : RatFunc Fq)⟯ (Fq⟮(algebraMap _ K (X : RatFunc Fq))⟯) K :=
    instIsScalarTowerAdjoin_algebraMap X
  Module.Finite.of_restrictScalars_finite Fq⟮(X : RatFunc Fq)⟯ _ _

-- We should not have this name and also Algebra.isAlgebraic.adjoin_X.
-- maybe `Algebra.IsAlgebraic.adjoin_algebraMap_X`?
theorem Algebra.IsAlgebraic.adjoin_X  :
    Algebra.IsAlgebraic (Fq⟮(algebraMap _ K (X : RatFunc Fq))⟯) K :=
  letI := Algebra.isAlgebraic.adjoin_X (Fq := Fq) (K := K)
  Algebra.IsAlgebraic.tower_top (K := Fq⟮(X : RatFunc Fq)⟯) _

variable {y : K}

-- TODO: rename Transcendental to IsTranscendental.
theorem FunctionField.IsAlgebraic_X_over_adjoin_Transcendental (hy : Transcendental Fq y) :
    IsAlgebraic Fq⟮y⟯ (algebraMap _ K (X : RatFunc Fq)) := by
  letI := Algebra.IsAlgebraic.adjoin_X (Fq := Fq) (K := K)
  exact IntermediateField.isAlgebraic_adjoin_iff.mpr <| Bivariate.alg_adjoin' _ _
    ((transcendental_algebraMap_iff (FaithfulSMul.algebraMap_injective
      (RatFunc Fq) K)).mpr transcendental_X) hy
    (IntermediateField.isAlgebraic_adjoin_iff.mp (Algebra.IsAlgebraic.isAlgebraic y))

/- typeclass inference of Module took 898ms
typeclass inference of SMul took 341ms
typeclass inference of Module took 732ms
tactic execution of Lean.Parser.Tactic.apply took 357ms
typeclass inference of SMul took 316ms
typeclass inference of Module took 747ms
elaboration took 177ms-/
--set_option profiler true in
lemma finiteDimensional_of_transcendental (hy : Transcendental Fq y) :
    FiniteDimensional Fq⟮y⟯ K :=
  -- Local Definitions for convenience
  let x := (algebraMap _ K (X : RatFunc Fq))
  let Fqyx := restrictScalars Fq Fq⟮y⟯⟮x⟯
  let Fqxy := restrictScalars Fq Fq⟮x⟯⟮y⟯
  let alg1 : Algebra Fq⟮y⟯ Fqyx := instAlgebraSubtypeMem_1 Fq⟮y⟯⟮x⟯
  let alg2 : Algebra Fq⟮x⟯ Fqxy := instAlgebraSubtypeMem_1 Fq⟮x⟯⟮y⟯
  have : FiniteDimensional Fq⟮y⟯ Fqyx := by
    apply adjoin.finiteDimensional
      (isAlgebraic_iff_isIntegral.mp (FunctionField.IsAlgebraic_X_over_adjoin_Transcendental hy))
  have : FiniteDimensional Fqyx K := by
    letI := FiniteDimensional.adjoin_algebraMap_X (Fq := Fq) (K := K)
    unfold Fqyx
    rw [adjoin_simple_comm]
    have : IsScalarTower Fq⟮x⟯ Fqxy K := isScalarTower_mid' Fq⟮x⟯⟮y⟯
    apply FiniteDimensional.right (F := Fq⟮x⟯)
  have : IsScalarTower Fq⟮y⟯ Fqyx K := isScalarTower_mid' Fq⟮y⟯⟮x⟯
  FiniteDimensional.trans Fq⟮y⟯ Fqyx K

end FunctionField

section reducehyp

variable {Fq K : Type*} [Field Fq] [Field K] [Algebra (RatFunc Fq) K] [FunctionField Fq K]

open IntermediateField

local instance : Algebra Fq K :=
  RingHom.toAlgebra <| (algebraMap (RatFunc Fq) K).comp (algebraMap Fq (RatFunc Fq))

local instance : IsScalarTower Fq (RatFunc Fq) K :=
  IsScalarTower.of_algebraMap_eq (congrFun rfl)

lemma finiteDimensional_of_transcendental' {y : K}
    (hy : Transcendental Fq y) : FiniteDimensional Fq⟮y⟯ K :=
  finiteDimensional_of_transcendental hy

end reducehyp
