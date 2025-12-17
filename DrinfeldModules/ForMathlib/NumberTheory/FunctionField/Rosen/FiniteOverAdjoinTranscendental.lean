import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.NumberTheory.FunctionField
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure

/-
We formalise here the second step of the set up in Rosen's "Number Theory in Function Fields".
(p.46)

That is, we show that, when `y` is transcendental over `F` then`K/F(y)` is a finite extension. -/
noncomputable section

section WithPolynomial
/-
Here the idea is to get the following composition of maps `F(x)[Y] → F[X][Y] → F[Y][X] → F(y)[X]`
where the first and the last map are given by `map (aeval x).toRingHom p`
and the middle map is `Polynomial.evalEval Y X`.
-/

section AddHom

/-
These lemmas are currently used to speed up proofs.
It would be nice to be able to use `map_add` but it is quite slow.
-/

universe u v
variable {R A B : Type*} [CommSemiring R] [Semiring A] [Semiring B] [Algebra R A] [Algebra R B]

protected lemma AlgEquiv.map_add (f : A ≃ₐ[R] B) (a b : A) : f (a + b) = f a + f b :=
  map_add f a b

protected lemma AlgHom.map_add (f : A →ₐ[R] B) (a b : A) : f (a + b) = f a + f b :=
  map_add f a b

end AddHom

namespace Algebra

open Polynomial Algebra

variable {R A : Type*} [CommSemiring R]
/-
Xavier : The following definition is simple but I can't prove
`Algebra.equivRangeAevalAdjoinSingleton_apply` with it.

If you still need this, you should write it out explicitly as in the second example (using
tactics in definitions is usually not a good idea).
-/
example (x : A) [Semiring A] [Algebra R A] : (aeval (R := R) x).range ≃ₐ[R] adjoin R {x} := by
  rw [Algebra.adjoin_singleton_eq_range_aeval]

example (x : A)[Semiring A] [Algebra R A] : (aeval (R := R) x).range ≃ₐ[R] adjoin R {x} where
  toFun x := ⟨x.1, by rw [Algebra.adjoin_singleton_eq_range_aeval]; exact x.2⟩
  invFun x := ⟨x.1, by rw [← Algebra.adjoin_singleton_eq_range_aeval]; exact x.2⟩
  left_inv x := by simp
  right_inv x := by simp
  map_mul' x y := by simp
  map_add' x y:= by simp
  commutes' x := by simp

section CommSemiring

variable [CommSemiring A] [Algebra R A] {B : Type*} [Semiring B] [Algebra A B]

-- See #27637
@[simp]
theorem Subalgebra.algebraMap_apply_mk {S : Subalgebra R A} (a : A) (ha : a ∈ S) :
  algebraMap S B (⟨a, ha⟩ : S) = algebraMap A B a := rfl

-- See #27637
@[simp]
theorem Subalgebra.mk_algebraMap_apply
    {S : Subalgebra A B} (a : A) (ha : algebraMap A B a ∈ S) :
  ⟨(algebraMap A B) a, ha⟩ = (algebraMap A S) a := rfl

-- See #27637
theorem Subalgebra.algebraMap_def {S : Subalgebra R A} (a : S) :
  algebraMap S B a = algebraMap A B a := rfl

end CommSemiring

variable [Semiring A] [Algebra R A]

-- TODO: PR this and the following apply lemmas. (Needs #27637)
open Function in
def equivRangeAevalAdjoinSingleton (x : A) :
  (aeval (R := R) x).range ≃ₐ[R] adjoin R {x} where
    toFun a := ⟨a.val, by simp [adjoin_singleton_eq_range_aeval _ x]⟩
    invFun a := ⟨a.val, by simp [← adjoin_singleton_eq_range_aeval _ x]⟩
    left_inv := by simp [LeftInverse]
    right_inv := by simp [RightInverse, LeftInverse]
    map_mul' := by simp
    map_add' := by simp
    commutes' r := by simp

@[simp]
theorem equivRangeAevalAdjoinSingleton_apply (x a : A) {h : a ∈ (aeval (R := R) x).range} :
    equivRangeAevalAdjoinSingleton x ⟨a, h⟩ = ⟨a, by rwa [adjoin_singleton_eq_range_aeval]⟩ := rfl

@[simp]
theorem equivRangeAevalAdjoinSingleton_apply' (x : A) {s : (aeval (R := R) x).range} :
    equivRangeAevalAdjoinSingleton x s = ⟨s, by simp_all [adjoin_singleton_eq_range_aeval]⟩ := rfl

end Algebra

namespace Polynomial

open Polynomial.Bivariate Algebra Transcendental

variable {R A : Type*} [CommRing R]

section Ring

variable [Ring A] [Algebra R A]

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
  (equivPolynomialRangeAEval x hx).trans (Algebra.equivRangeAevalAdjoinSingleton x)

@[simp]
theorem Transcendental.equivPolynomialAdjoin_def (x : A) (hx : Transcendental R x) (p : R[X]) :
    equivPolynomialAdjoin x hx p = aeval (R := R) x p := rfl

@[simp]
theorem Transcendental.equivPolynomialAdjoin_def' (x : A) (hx : Transcendental R x) (p : R[X]) :
    equivPolynomialAdjoin x hx p = (⟨aeval (R := R) x p, by simp⟩ : Algebra.adjoin R {x}) := rfl

abbrev Bivariate.equivAdjoinOfTranscendental (x : A) (hx : Transcendental R x) :
    R[X][Y] ≃ₐ[R] (Algebra.adjoin R {x})[X] :=
  mapAlgEquiv (Transcendental.equivPolynomialAdjoin x hx)

lemma aeval_rangeRestrict (x : A) (p : R[X]) :
    (aeval x).rangeRestrict p = (⟨aeval x p, by simp⟩ : (aeval x).range) := rfl

theorem Bivariate.equivAdjoinOfTranscendental_apply (x : A) (hx : Transcendental R x)
    (p : R[X][Y]) :
  equivAdjoinOfTranscendental x hx p = mapAlgHom
    ((Algebra.equivRangeAevalAdjoinSingleton x).toAlgHom.comp (aeval x).rangeRestrict) p := rfl

theorem Bivariate.equivAdjoinOfTranscendental_apply' (x : A) (hx : Transcendental R x)
    (p : R[X][Y]) :
  equivAdjoinOfTranscendental x hx p = mapAlgHom
    ((Algebra.equivRangeAevalAdjoinSingleton x).toAlgHom.comp (aeval x).rangeRestrict) p := rfl

attribute [local instance] algebra in
/-
Notes:
- Unfolding the definitions too much is can cause to more slow downs.
  (For exmaple, unnecessary work for the simplifer)
- `map_add` is slow. Am I using `[LinearMap.map_add, AlgEquiv.map_add, AlgHom.map_add]`
  as a work around.
-/
theorem Bivariate.equivAdjoinOfTranscendental_swap_eq_aeval (x : A) (p : R[X][Y])
    (hx : Transcendental R x) :
    equivAdjoinOfTranscendental x hx (swap p) =
      aeval (C ⟨x, Algebra.self_mem_adjoin_singleton R x⟩) p := by
  induction p using Polynomial.induction_on' with
  | add => simp_all only [AlgEquiv.map_add, AlgHom.map_add]
  | monomial n a =>
    induction a using Polynomial.induction_on' with
    | add p q => simp_all only [LinearMap.map_add, AlgEquiv.map_add, AlgHom.map_add]
    | monomial => simp_all [C_mul_X_pow_eq_monomial]

end Ring

section CommRing

variable [CommRing A] [Algebra R A]

variable {B : Type*} [CommRing B] [Algebra A B] [Algebra R B] [IsScalarTower R A B]

/-
The proof of the following theorem used to be slow because it used `map_add` which required
`AddHomClass` to be synthesised for the different maps. This is slow (~2.5sec)

Adding the instances in the proof in the form of
`let : AddHomClass (? →ₐ[?] ?) _ _ := ...`
does make things better but is inconvenient.

The other solution is to use less general theorems than `map_add` so that we don't chase
long synth diagrams.
Question: Why does `RingHom.map_add'` exist but not `AlgHom.map_add`.
-/
attribute [local instance] Polynomial.algebra in
theorem Bivariate.aeval_aeval_eq_aeval_equivAdjoinOfTranscendental (x : A) (y : B)
    (hx : Transcendental R x) (p : R[X][Y]) :
    aeval (algebraMap A B x) (aeval (C (⟨y, Algebra.self_mem_adjoin_singleton R y⟩ :
      Algebra.adjoin R {y})) p) = aeval y (equivAdjoinOfTranscendental x hx p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp_all [AlgEquiv.map_add, aeval_add]
  | monomial n a => simp_all [aeval_algebraMap_apply]

-- This one seems a bit slow because of DefEq computations.
-- MI: This is almost immediate on my laptop
theorem _root_.Bivariate.alg_adjoin {x : A} {y : B} (hx : Transcendental R x)
    (hy : Transcendental R y) (h : IsAlgebraic (Algebra.adjoin R {x}) y) :
    IsAlgebraic (Algebra.adjoin R {y}) (algebraMap A B x) := by
  obtain ⟨f, hnezero, halg⟩ := h
  refine ⟨(equivAdjoinOfTranscendental y hy) (swap ((equivAdjoinOfTranscendental x hx).symm f)),
    by simpa only [map_ne_zero_iff _ (AlgEquiv.injective _)], ?_⟩
  rw [equivAdjoinOfTranscendental_swap_eq_aeval y _ hy]
  simpa [aeval_aeval_eq_aeval_equivAdjoinOfTranscendental x y hx]

/- -- MI: I don't think this is needed
theorem Bivariate.alg_adjoin' (x y : A) (hx : Transcendental R x) (hy : Transcendental R y)
    (h : IsAlgebraic (Algebra.adjoin R {x}) y) : IsAlgebraic (Algebra.adjoin R {y}) (x) :=
  Bivariate.alg_adjoin x y hx hy h -/

end CommRing

end Polynomial

namespace IntermediateField

variable {A B C : Type*} [Field A] [Field B] [Field C] [Algebra A B] [Algebra B C] [Algebra A C]

variable [IsScalarTower A B C] (a : B)

-- Xavier: How should we PR this? (Is there a more general statement that would subsume this?)
-- I think this is ok, but it should be in the `IntermediateField` namespace (added)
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


-- TODO: rename the following lemmas.
/- Xavier: Should this be proved with `functionField_iff` by proving that
  `Fq⟮X⟯ ≃ (RatFunc Fq)` and that we get the necessary instances
  (`Algebra Fq[X] Fq⟮X⟯` and `IsFractionRing Fq[X] Fq⟮X⟯`) from the morphism.-/
-- Xavier: Is this ok as an instance? I think so.
instance FiniteDimensional.adjoin_X : FiniteDimensional Fq⟮(X : RatFunc Fq)⟯ K := by
  have : FiniteDimensional Fq⟮(X : RatFunc Fq)⟯ (RatFunc Fq) := by
    let : Module Fq⟮X⟯ Fq⟮(X : RatFunc Fq)⟯ := Semiring.toModule -- speed
    let : Module.Finite Fq⟮(X : RatFunc Fq)⟯ Fq⟮(X : RatFunc Fq)⟯ := Module.Finite.self _
    apply FiniteDimensional.of_surjective
      (Algebra.ofId Fq⟮(X : RatFunc Fq)⟯ (RatFunc Fq)).toLinearMap
    intro b
    use ⟨b, by
      rw [mem_adjoin_simple_iff Fq b]
      induction b using RatFunc.induction_on with
      | f a b hb => use a, b; simp_all [aeval_X_left_eq_algebraMap]⟩
    simp
  exact Module.Finite.trans (RatFunc Fq) K

lemma Algebra.IsAlgebraic.adjoin_X : Algebra.IsAlgebraic (↥Fq⟮(X : RatFunc Fq)⟯) K :=
  Algebra.IsAlgebraic.of_finite _ _

variable [Algebra Fq K] [IsScalarTower Fq (RatFunc Fq) K]

theorem FiniteDimensional.adjoin_algebraMap_X :
    FiniteDimensional (Fq⟮(algebraMap _ K (X : RatFunc Fq))⟯) K :=
  Module.Finite.of_restrictScalars_finite Fq⟮(X : RatFunc Fq)⟯ _ _

theorem Algebra.IsAlgebraic.adjoin_algebraMap_X  :
    Algebra.IsAlgebraic (Fq⟮(algebraMap _ K (X : RatFunc Fq))⟯) K :=
  Algebra.IsAlgebraic.tower_top (K := Fq⟮(X : RatFunc Fq)⟯) _

variable {y : K}

theorem FunctionField.IsAlgebraic_X_over_adjoin_Transcendental (hy : Transcendental Fq y) :
    IsAlgebraic Fq⟮y⟯ (algebraMap _ K (X : RatFunc Fq)) := by
  exact IntermediateField.isAlgebraic_adjoin_iff.mpr (Bivariate.alg_adjoin transcendental_X hy
    (IntermediateField.isAlgebraic_adjoin_iff.mp (Algebra.IsAlgebraic.isAlgebraic y)))

lemma FunctionField.finiteDimensional_of_transcendental (hy : Transcendental Fq y) :
    FiniteDimensional Fq⟮y⟯ K :=
  -- Local Definitions for convenience
  let x := (algebraMap _ K (X : RatFunc Fq))
  let Fqyx := restrictScalars Fq Fq⟮y⟯⟮x⟯
  let Fqxy := restrictScalars Fq Fq⟮x⟯⟮y⟯
  -- Recalling instance to speed up search
  let : Algebra Fq⟮y⟯ Fqyx := instAlgebraSubtypeMem_1 Fq⟮y⟯⟮x⟯
  let : Module Fq⟮y⟯ Fqyx := Algebra.toModule
  let : SMul Fq⟮y⟯ Fqyx := Algebra.toSMul
  let : Algebra Fq⟮x⟯ Fqxy := instAlgebraSubtypeMem_1 Fq⟮x⟯⟮y⟯
  let : Module Fq⟮x⟯ Fqxy := Algebra.toModule
  let : SMul Fq⟮x⟯ Fqxy := Algebra.toSMul
  let : FiniteDimensional Fq⟮y⟯ Fqyx := by
    exact adjoin.finiteDimensional
      (isAlgebraic_iff_isIntegral.mp (IsAlgebraic_X_over_adjoin_Transcendental hy))
  let : FiniteDimensional Fqyx K := by
    let := FiniteDimensional.adjoin_algebraMap_X (Fq := Fq) (K := K)
    unfold Fqyx
    rw [adjoin_simple_comm]
    let : IsScalarTower Fq⟮x⟯ Fqxy K := isScalarTower_mid' Fq⟮x⟯⟮y⟯
    exact .right Fq⟮x⟯ Fqxy K
  let : IsScalarTower Fq⟮y⟯ Fqyx K := isScalarTower_mid' Fq⟮y⟯⟮x⟯
  .trans Fq⟮y⟯ Fqyx K


lemma Algebra.IsAlgebraic_of_transcendental {y : K} (hy : Transcendental Fq y) :
    Algebra.IsAlgebraic Fq⟮y⟯ K := by
  have := FunctionField.finiteDimensional_of_transcendental hy
  apply Algebra.IsAlgebraic.of_finite

end FunctionField

section reducehyp

variable {Fq K : Type*} [Field Fq] [Field K] [Algebra Fq K] [Algebra (RatFunc Fq) K]
  [IsScalarTower Fq (RatFunc Fq) K] [FunctionField Fq K]

open IntermediateField

-- These should not be instances but assumptions
/- local instance : Algebra Fq K :=
  RingHom.toAlgebra <| (algebraMap (RatFunc Fq) K).comp (algebraMap Fq (RatFunc Fq))

local instance : IsScalarTower Fq (RatFunc Fq) K :=
  IsScalarTower.of_algebraMap_eq (congrFun rfl) -/

lemma finiteDimensional_of_transcendental' {y : K} (hy : Transcendental Fq y) :
    FiniteDimensional Fq⟮y⟯ K :=
  FunctionField.finiteDimensional_of_transcendental hy

end reducehyp
