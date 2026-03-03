import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.NumberTheory.FunctionField

/-
We formalise here the second step of the set up in Rosen's "Number Theory in Function Fields".
(p.46)

That is, we show that, when `y` is transcendental over `F` then`K/F(y)` is a finite extension. -/
noncomputable section

section WithPolynomial
/-
In this proof, the idea is to get the following composition of maps
`F(x)[Y] → F[X][Y] → F[Y][X] → F(y)[X]`
where the first and the last map are given by `map (aeval x).toRingHom p`
and the middle map is `Polynomial.evalEval Y X`.
-/

namespace Algebra

open Polynomial Algebra

variable {R A : Type*} [CommSemiring R]
variable [Semiring A] [Algebra R A]

/--
A version of `adjoin_singleton_eq_range_aeval` as an `R`-algebra isomorphism.

This is useful when rewriting using `adjoin_singleton_eq_range_aeval` fails. -/
def equivRangeAevalAdjoinSingleton (x : A) :
  (aeval (R := R) x).range ≃ₐ[R] adjoin R {x} where
    toFun a := ⟨a.val, by simp [adjoin_singleton_eq_range_aeval _ x]⟩
    invFun a := ⟨a.val, by simp [← adjoin_singleton_eq_range_aeval _ x]⟩
    left_inv := by simp [Function.LeftInverse]
    right_inv := by simp [Function.RightInverse, Function.LeftInverse]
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

/--
If `x` is a transcendental element over `R` then `R[X] ≃ (aeval (R := R) x).range`. -/
abbrev Transcendental.equivPolynomialRangeAEval (x : A) (hx : Transcendental R x) :
    R[X] ≃ₐ[R] (aeval (R := R) x).range :=
  AlgEquiv.ofInjective _ <| transcendental_iff_injective.mp hx

@[simp]
theorem Transcendental.equivPolynomialRangeAEval_def (x : A) (hx : Transcendental R x) (p : R[X]) :
    equivPolynomialRangeAEval x hx p = aeval (R := R) x p := rfl

@[simp]
theorem Transcendental.equivPolynomialRangeAEval_def' (x : A) (hx : Transcendental R x) (p : R[X]) :
    equivPolynomialRangeAEval x hx p = (⟨aeval (R := R) x p, by simp⟩: (aeval x).range) := rfl

/--
If `x` is a transcendental element over `R` then `R[X] ≃ R[x]`. -/
def Transcendental.equivPolynomialAdjoin (x : A) (hx : Transcendental R x) :
    R[X] ≃ₐ[R] Algebra.adjoin R {x} :=
  (equivPolynomialRangeAEval x hx).trans (Algebra.equivRangeAevalAdjoinSingleton x)

@[simp]
theorem Transcendental.equivPolynomialAdjoin_def (x : A) (hx : Transcendental R x) (p : R[X]) :
    equivPolynomialAdjoin x hx p = (⟨aeval (R := R) x p, by simp⟩ : Algebra.adjoin R {x}) := rfl

@[simp]
theorem Transcendental.equivPolynomialAdjoin_coe_eq (x : A) (hx : Transcendental R x) (p : R[X]) :
    equivPolynomialAdjoin x hx p = aeval (R := R) x p := rfl

@[simp]
theorem Transcendental.equivPolynomialAdjoin_apply_X (x : A) (hx : Transcendental R x) :
    equivPolynomialAdjoin x hx X = x := by simp

-- Bivariate

abbrev Bivariate.equivAdjoinOfTranscendental (x : A) (hx : Transcendental R x) :
    R[X][Y] ≃ₐ[R] (Algebra.adjoin R {x})[X] :=
  mapAlgEquiv (Transcendental.equivPolynomialAdjoin x hx)

theorem Bivariate.equivAdjoinOfTranscendental_apply (x : A) (hx : Transcendental R x)
    (p : R[X][Y]) :
  equivAdjoinOfTranscendental x hx p = mapAlgHom
    ((Algebra.equivRangeAevalAdjoinSingleton x).toAlgHom.comp (aeval x).rangeRestrict) p := rfl

theorem Bivariate.equivAdjoinOfTranscendental_apply' (x : A) (hx : Transcendental R x)
    (p : R[X][Y]) :
  equivAdjoinOfTranscendental x hx p = mapAlgHom
    ((Algebra.equivRangeAevalAdjoinSingleton x).toAlgHom.comp (aeval x).rangeRestrict) p := rfl

attribute [local instance] algebra in
theorem Bivariate.equivAdjoinOfTranscendental_swap_eq_aeval (x : A) (p : R[X][Y])
    (hx : Transcendental R x) :
    equivAdjoinOfTranscendental x hx (swap p) =
      aeval (C ⟨x, Algebra.self_mem_adjoin_singleton R x⟩) p := by
  induction p using Polynomial.induction_on' with
  | add => simp_all only [map_add]
  | monomial n a =>
    induction a using Polynomial.induction_on' with
    | add p q => simp_all only [map_add]
    | monomial => simp_all [C_mul_X_pow_eq_monomial]

end Ring

section CommRing

variable [CommRing A] [Algebra R A]

variable {B : Type*} [CommRing B] [Algebra A B] [Algebra R B] [IsScalarTower R A B]

attribute [local instance] Polynomial.algebra in
theorem Bivariate.aeval_aeval_eq_aeval_equivAdjoinOfTranscendental (x : A) (y : B)
    (hx : Transcendental R x) (p : R[X][Y]) :
    aeval (algebraMap A B x) (aeval (C (⟨y, Algebra.self_mem_adjoin_singleton R y⟩ :
      Algebra.adjoin R {y})) p) = aeval y (equivAdjoinOfTranscendental x hx p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp_all [map_add]
  | monomial n a => simp_all [aeval_algebraMap_apply]

theorem _root_.IsAlgebraic.adjoin_singleton_swap {x : A} {y : B} (hx : Transcendental R x)
    (hy : Transcendental R y) (h : IsAlgebraic (Algebra.adjoin R {x}) y) :
    IsAlgebraic (Algebra.adjoin R {y}) (algebraMap A B x) := by
  obtain ⟨f, hnezero, halg⟩ := h
  refine ⟨(equivAdjoinOfTranscendental y hy) (swap ((equivAdjoinOfTranscendental x hx).symm f)),
    by simpa only [map_ne_zero_iff _ (AlgEquiv.injective _)], ?_⟩
  rw [equivAdjoinOfTranscendental_swap_eq_aeval y _ hy]
  simpa [aeval_aeval_eq_aeval_equivAdjoinOfTranscendental x y hx]

end CommRing

end Polynomial

open IntermediateField RatFunc

variable {Fq K : Type*} [Field Fq] [Field K] [Algebra (RatFunc Fq) K] [FunctionField Fq K]

theorem myAdjoin_X : K⟮(X : RatFunc K)⟯ = ⊤ :=
  eq_top_iff.mpr fun g _ ↦ (mem_adjoin_simple_iff _ _).mpr ⟨g.num, g.denom, by simp⟩

-- instance : FiniteDimensional Fq⟮(X : RatFunc Fq)⟯ K := by
--   suffices FiniteDimensional Fq⟮(X : RatFunc Fq)⟯ (RatFunc Fq) by
--     apply FiniteDimensional.trans _ (RatFunc Fq)
--   rw [myAdjoin_X (K := Fq)]
--   apply Module.Finite.of_equiv_equiv (A₁ := RatFunc Fq) (equivRatFuncAdjoinX (Fq := Fq))
--     (RingEquiv.refl (RatFunc Fq))


open algebraAdjoinAdjoin Polynomial in
def equivRatFuncAdjoinX : (RatFunc Fq) ≃ₐ[Fq] Fq⟮(X : RatFunc Fq)⟯ :=
  letI := instIsFractionRingSubtypeMemSubalgebraAdjoinAdjoin Fq {(X : RatFunc Fq)}
  IsFractionRing.algEquivOfAlgEquiv
    (Transcendental.equivPolynomialAdjoin (X : RatFunc Fq) (RatFunc.transcendental_X))

-- TODO: rename Transcendental to IsTranscendental.
-- TODO: rename the following lemmas.
/- Xavier: Should this be proved with `functionField_iff` by proving that
  `Fq⟮X⟯ ≃ (RatFunc Fq)` and that we get the necessary instances
  (`Algebra Fq[X] Fq⟮X⟯` and `IsFractionRing Fq[X] Fq⟮X⟯`) from the morphism.-/
-- Xavier: Is this ok as an instance? I think so.
instance FiniteDimensional.adjoin_X : FiniteDimensional Fq⟮(X : RatFunc Fq)⟯ K := by
  apply Module.Finite.of_equiv_equiv (A₁ := RatFunc Fq) (equivRatFuncAdjoinX (Fq := Fq))
    (RingEquiv.refl K)
  ext f
  induction f using RatFunc.induction_on with
      | f a b hb =>
  simp [equivRatFuncAdjoinX]
  rfl

  -- have : FiniteDimensional Fq⟮(X : RatFunc Fq)⟯ (RatFunc Fq) := by
  --   let : Module Fq⟮X⟯ Fq⟮(X : RatFunc Fq)⟯ := Semiring.toModule -- speed
  --   let : Module.Finite Fq⟮(X : RatFunc Fq)⟯ Fq⟮(X : RatFunc Fq)⟯ := Module.Finite.self _
  --   apply FiniteDimensional.of_surjective
  --     (Algebra.ofId Fq⟮(X : RatFunc Fq)⟯ (RatFunc Fq)).toLinearMap
  --   intro b
  --   use ⟨b, by
  --     rw [mem_adjoin_simple_iff Fq b]
  --     induction b using RatFunc.induction_on with
  --     | f a b hb => use a, b; simp_all [aeval_X_left_eq_algebraMap]⟩
  --   simp
  -- exact Module.Finite.trans (RatFunc Fq) K

lemma Algebra.IsAlgebraic.adjoin_X : Algebra.IsAlgebraic (↥Fq⟮(X : RatFunc Fq)⟯) K :=
  Algebra.IsAlgebraic.of_finite _ _

variable [Algebra Fq K] [IsScalarTower Fq (RatFunc Fq) K]

theorem FiniteDimensional.adjoin_algebraMap_X :
    FiniteDimensional (Fq⟮(algebraMap _ K (X : RatFunc Fq))⟯) K :=
  Module.Finite.of_restrictScalars_finite Fq⟮(X : RatFunc Fq)⟯ _ _

theorem Algebra.IsAlgebraic.adjoin_algebraMap_X :
    Algebra.IsAlgebraic (Fq⟮(algebraMap _ K (X : RatFunc Fq))⟯) K :=
  tower_top (K := Fq⟮(X : RatFunc Fq)⟯) _

variable {y : K}

theorem FunctionField.IsAlgebraic_X_over_adjoin_Transcendental (hy : Transcendental Fq y) :
    IsAlgebraic Fq⟮y⟯ (algebraMap _ K (X : RatFunc Fq)) :=
  IntermediateField.isAlgebraic_adjoin_iff.mpr (.adjoin_singleton_swap transcendental_X hy
    (IntermediateField.isAlgebraic_adjoin_iff.mp (Algebra.IsAlgebraic.isAlgebraic y)))

lemma FunctionField.finiteDimensional_of_transcendental (hy : Transcendental Fq y) :
    FiniteDimensional Fq⟮y⟯ K :=
  -- Local Definitions for convenience
  let x := (algebraMap _ K (X : RatFunc Fq))
  let Fqyx := restrictScalars Fq Fq⟮y⟯⟮x⟯
  let Fqxy := restrictScalars Fq Fq⟮x⟯⟮y⟯
  -- Recalling instance to speed up search
  let : Algebra Fq⟮y⟯ Fqyx := instAlgebraSubtypeMem_1 Fq⟮y⟯⟮x⟯
  -- let : Module Fq⟮y⟯ Fqyx := Algebra.toModule
  -- let : SMul Fq⟮y⟯ Fqyx := Algebra.toSMul
  let : Algebra Fq⟮x⟯ Fqxy := instAlgebraSubtypeMem_1 Fq⟮x⟯⟮y⟯
  -- let : Module Fq⟮x⟯ Fqxy := Algebra.toModule
  -- let : SMul Fq⟮x⟯ Fqxy := Algebra.toSMul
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
