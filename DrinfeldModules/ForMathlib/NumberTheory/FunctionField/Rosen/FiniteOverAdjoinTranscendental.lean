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

section AddHom

/-
These lemmas are currently use to speed up proofs.
It would be nice to be able to use `map_add` but it is quite slow.
-/

universe u v
variable (R A B : Type*)
variable [CommSemiring R] [Semiring A] [Semiring B] [Algebra R A] [Algebra R B]

lemma _root_.AlgEquiv.map_add (f : A ≃ₐ[R] B) (a b : A) : f (a + b) = f a + f b :=
  _root_.map_add f a b

lemma _root_.AlgHom.map_add (f : A →ₐ[R] B) (a b : A) : f (a + b) = f a + f b :=
  _root_.map_add f a b

end AddHom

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
open Polynomial.Bivariate Algebra Transcendental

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

abbrev Transcendental.equivPolynomialRangeAEval (x : A) (hx : Transcendental R x) :
    R[X] ≃ₐ[R] (aeval (R := R) x).range :=
  AlgEquiv.ofInjective _ <| transcendental_iff_injective.mp hx

@[simp]
theorem Transcendental.equivPolynomialRangeAEval_def (x : A) (hx : Transcendental R x) (p : R[X]) :
    equivPolynomialRangeAEval x hx p = aeval (R := R) x p := rfl

@[simp]
theorem Transcendental.equivPolynomialRangeAEval_def' (x : A) (hx : Transcendental R x) (p : R[X]) :
    equivPolynomialRangeAEval x hx p = (⟨aeval (R := R) x p, by simp⟩: (aeval x).range) := rfl

def Transcendental.equivPolynomialAdjoin (x : A) (hx : Transcendental R x) :
    R[X] ≃ₐ[R] Algebra.adjoin R {x} :=
  (equivPolynomialRangeAEval x hx).trans (Algebra.Equiv_range_aeval_adjoin_singleton x)

@[simp]
theorem Transcendental.equivPolynomialAdjoin_def (x : A) (hx : Transcendental R x) (p : R[X]) :
    equivPolynomialAdjoin x hx p = aeval (R := R) x p := rfl

@[simp]
theorem Transcendental.equivPolynomialAdjoin_def' (x : A) (hx : Transcendental R x) (p : R[X]) :
    equivPolynomialAdjoin x hx p = (⟨aeval (R := R) x p, by simp⟩ : Algebra.adjoin R {x}) := rfl

-- Should we rename to Bivariate.equivAdjoinOfTranscendental?
-- Should we inline this?
abbrev Bivariate.instFirstEquiv (x : A) (hx : Transcendental R x) :
    R[X][Y] ≃ₐ[R] (Algebra.adjoin R {x})[X] :=
  mapAlgEquiv (Transcendental.equivPolynomialAdjoin x hx)

lemma aeval_rangeRestrict (x : A) (p : R[X]) :
    (aeval x).rangeRestrict p = (⟨aeval x p, by simp⟩ : (aeval x).range) := rfl

theorem Bivariate.instFirstEquiv_apply (x : A) (hx : Transcendental R x) (p : R[X][Y]) :
  instFirstEquiv x hx p = mapAlgHom
    ((Algebra.Equiv_range_aeval_adjoin_singleton x).toAlgHom.comp (aeval x).rangeRestrict) p := rfl

theorem Bivariate.instFirstEquiv_apply' (x : A) (hx : Transcendental R x) (p : R[X][Y]) :
  instFirstEquiv x hx p = mapAlgHom
    ((Algebra.Equiv_range_aeval_adjoin_singleton x).toAlgHom.comp (aeval x).rangeRestrict) p := rfl

attribute [local instance] algebra in
/-
Notes:
- Unfolding the definitions too much is can cause to more slow downs.
  (For exmaple, unnecessary work for the simplifer)
- `map_add` is slow. Am I using `[LinearMap.map_add, AlgEquiv.map_add, AlgHom.map_add]`
  as a work around.
-/
theorem Bivariate.instFirstEquiv_swap_eq_aeval (x : A) (p : R[X][Y]) (hx : Transcendental R x) :
    instFirstEquiv x hx (swap p) = aeval (C ⟨x, Algebra.self_mem_adjoin_singleton R x⟩) p := by
  induction p using Polynomial.induction_on' with
  | add => simp_all only [AlgEquiv.map_add, AlgHom.map_add]
  | monomial n a =>
    induction a using Polynomial.induction_on' with
    | add p q => simp_all only [LinearMap.map_add, AlgEquiv.map_add, AlgHom.map_add]
    | monomial => simp_all [C_mul_X_pow_eq_monomial]

variable {B : Type*} [CommRing B] [Algebra A B] [Algebra R B] [IsScalarTower R A B]


/-
The proof of the following theorem used to be slow because it used `map_add` which required
`AddHomClass` to be synthesised for the different maps. This is slow (~2.5sec)

Adding the instances in the proof in the form of
`letI : AddHomClass (? →ₐ[?] ?) _ _ := ...`
does make things better but is inconvenient.

The other solution is to use less general theorems than `map_add` so that we don't chase
long synth diagrams.
Question: Why does `RingHom.map_add'` exist but not `AlgHom.map_add`.
-/
attribute [local instance] Polynomial.algebra in
theorem Bivariate.aeval_aeval_eq_aeval_instFirstEquiv (x : A) (y : B) (hx : Transcendental R x)
    (p : R[X][Y]) : aeval (algebraMap A B x)
    (aeval (C (⟨y, Algebra.self_mem_adjoin_singleton R y⟩ : Algebra.adjoin R {y})) p) =
    aeval y (instFirstEquiv x hx p) := by
  unfold instFirstEquiv
  induction p using Polynomial.induction_on' with
  | add =>
    --set_option trace.profiler true in
    simp_all only [AlgEquiv.map_add, aeval_add]
    -- letI : AddHomClass ((adjoin R {y})[X] →ₐ[adjoin R {y}] B) _ _ :=
    --   AlgHom.instNonUnitalAlgHomClassOfAlgHomClass.toAddHomClass
    -- letI : AddHomClass ((adjoin R {x})[X] →ₐ[adjoin R {x}] B) _ _ :=
    --   AlgHom.instNonUnitalAlgHomClassOfAlgHomClass.toAddHomClass
    -- letI : AddHomClass (R[X][Y] ≃ₐ[R] (adjoin R {x})[X]) _ _ :=
    --   AlgHom.instNonUnitalAlgHomClassOfAlgHomClass.toAddHomClass
    -- letI : Module R[X] (adjoin R {y})[X] := Algebra.toModule
    -- have AlgHom.map_add (R A B : Type*) [CommSemiring R] [Semiring A] [Semiring B]
    --   [Algebra R A] [Algebra R B] (f : A →ₐ[R] B) (a b : A) : f (a + b) = f a + f b := f.map_add _ _
    -- set_option trace.profiler true in
    -- simp_all only [map_add]
  | monomial n a => simp_all [aeval_algebraMap_apply]


-- This one seems a bit slow because of DefEq computations.
theorem Bivariate.alg_adjoin (x : A) (y : B) (hx : Transcendental R x) (hy : Transcendental R y)
    (h : IsAlgebraic (Algebra.adjoin R {x}) y) :
    IsAlgebraic (Algebra.adjoin R {y}) (algebraMap A B x) := by
  obtain ⟨f, hnezero, halg⟩ := h
  unfold IsAlgebraic
  use (instFirstEquiv y hy) (swap ((instFirstEquiv x hx).symm f))
  constructor
  · simpa only [map_ne_zero_iff _ (AlgEquiv.injective _)]
  rw [instFirstEquiv_swap_eq_aeval y _ hy]
  simpa [aeval_aeval_eq_aeval_instFirstEquiv x y hx]

theorem _root_.Bivariate.alg_adjoin' (x y : A) (hx : Transcendental R x) (hy : Transcendental R y)
    (h : IsAlgebraic (Algebra.adjoin R {x}) y) : IsAlgebraic (Algebra.adjoin R {y}) (x) := by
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
  RingHom.toAlgebra (RingHom.adjoin_algebraMap _)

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
-- Xavier: Is this ok as an instance? I think so.
instance FiniteDimensional.adjoin_X : FiniteDimensional Fq⟮(X : RatFunc Fq)⟯ K := by
  have : FiniteDimensional Fq⟮(X : RatFunc Fq)⟯ (RatFunc Fq) := by
    letI : Module Fq⟮X⟯ Fq⟮(X : RatFunc Fq)⟯ := Semiring.toModule -- speed
    -- Do we need this one?
    letI : Module.Finite Fq⟮(X : RatFunc Fq)⟯ Fq⟮(X : RatFunc Fq)⟯ := Module.Finite.self _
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
  letI : SMul Fq⟮(X : RatFunc Fq)⟯ Fq⟮(algebraMap (RatFunc Fq) K) X⟯ := Algebra.toSMul -- speed
  Module.Finite.of_restrictScalars_finite Fq⟮(X : RatFunc Fq)⟯ _ _

-- We should not have this name and also `Algebra.isAlgebraic.adjoin_X`.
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

lemma FunctionField.finiteDimensional_of_transcendental (hy : Transcendental Fq y) :
    FiniteDimensional Fq⟮y⟯ K :=
  -- Local Definitions for convenience
  let x := (algebraMap _ K (X : RatFunc Fq))
  let Fqyx := restrictScalars Fq Fq⟮y⟯⟮x⟯
  let Fqxy := restrictScalars Fq Fq⟮x⟯⟮y⟯
  -- Recalling instance to speed up search
  letI : Algebra Fq⟮y⟯ Fqyx := instAlgebraSubtypeMem_1 Fq⟮y⟯⟮x⟯
  letI : Module Fq⟮y⟯ Fqyx := Algebra.toModule
  letI : SMul Fq⟮y⟯ Fqyx := Algebra.toSMul
  letI : Algebra Fq⟮x⟯ Fqxy := instAlgebraSubtypeMem_1 Fq⟮x⟯⟮y⟯
  letI : Module Fq⟮x⟯ Fqxy := Algebra.toModule
  letI : SMul Fq⟮x⟯ Fqxy := Algebra.toSMul
  letI : FiniteDimensional Fq⟮y⟯ Fqyx := by
    exact adjoin.finiteDimensional
      (isAlgebraic_iff_isIntegral.mp (IsAlgebraic_X_over_adjoin_Transcendental hy))
  letI : FiniteDimensional Fqyx K := by
    letI := FiniteDimensional.adjoin_algebraMap_X (Fq := Fq) (K := K)
    unfold Fqyx
    rw [adjoin_simple_comm]
    letI : IsScalarTower Fq⟮x⟯ Fqxy K := isScalarTower_mid' Fq⟮x⟯⟮y⟯
    exact .right Fq⟮x⟯ Fqxy K
  letI : IsScalarTower Fq⟮y⟯ Fqyx K := isScalarTower_mid' Fq⟮y⟯⟮x⟯
  .trans Fq⟮y⟯ Fqyx K

end FunctionField

section reducehyp

variable {Fq K : Type*} [Field Fq] [Field K] [Algebra (RatFunc Fq) K] [FunctionField Fq K]

open IntermediateField

local instance : Algebra Fq K :=
  RingHom.toAlgebra <| (algebraMap (RatFunc Fq) K).comp (algebraMap Fq (RatFunc Fq))

local instance : IsScalarTower Fq (RatFunc Fq) K :=
  IsScalarTower.of_algebraMap_eq (congrFun rfl)

lemma finiteDimensional_of_transcendental' {y : K} (hy : Transcendental Fq y) :
    FiniteDimensional Fq⟮y⟯ K :=
  FunctionField.finiteDimensional_of_transcendental hy

end reducehyp
