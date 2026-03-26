import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.NumberTheory.FunctionField
import Mathlib.RingTheory.Adjoin.Polynomial.Bivariate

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


open IntermediateField RatFunc

variable {Fq K : Type*} [Field Fq] [Field K] [Algebra (RatFunc Fq) K] [FunctionField Fq K]

-- from #34215
theorem myAdjoin_X : K⟮(X : RatFunc K)⟯ = ⊤ :=
  eq_top_iff.mpr fun g _ ↦ (mem_adjoin_simple_iff _ _).mpr ⟨g.num, g.denom, by simp⟩

variable (R M N) in
variable [CommSemiring R] [CommSemiring M] [Algebra R M] in
instance Module.Finite.top_left [Module.Finite R M] : Module.Finite (⊤ : Subsemiring R) M :=
  Module.Finite.of_equiv_equiv (A₁ := R) (Subsemiring.topEquiv.symm)
    (RingEquiv.refl M) rfl

instance FiniteDimensional.adjoin_X : FiniteDimensional Fq⟮(X : RatFunc Fq)⟯ K := by
  rw [myAdjoin_X]
  have : Module.Finite (⊤ : IntermediateField Fq (RatFunc Fq)) (RatFunc Fq) :=
    Module.Finite.top_left (RatFunc Fq) (RatFunc Fq)
  exact Module.Finite.trans (RatFunc Fq) _

-- open algebraAdjoinAdjoin Polynomial in
-- def equivRatFuncAdjoinX : (RatFunc Fq) ≃ₐ[Fq] Fq⟮(X : RatFunc Fq)⟯ :=
--   letI := instIsFractionRingSubtypeMemSubalgebraAdjoinAdjoin Fq {(X : RatFunc Fq)}
--   IsFractionRing.algEquivOfAlgEquiv
--     (Transcendental.equivPolynomialAdjoin (X : RatFunc Fq) (RatFunc.transcendental_X))

-- -- TODO: rename Transcendental to IsTranscendental.
-- -- TODO: rename the following lemmas.
-- instance FiniteDimensional.adjoin_X : FiniteDimensional Fq⟮(X : RatFunc Fq)⟯ K := by
--   apply Module.Finite.of_equiv_equiv (A₁ := RatFunc Fq) (equivRatFuncAdjoinX (Fq := Fq))
--     (RingEquiv.refl K)
--   ext f
--   induction f using RatFunc.induction_on with
--       | f a b hb =>
--   simp [equivRatFuncAdjoinX]
--   rfl

set_option backward.isDefEq.respectTransparency false in
lemma Algebra.IsAlgebraic.adjoin_X : Algebra.IsAlgebraic (↥Fq⟮(X : RatFunc Fq)⟯) K :=
  Algebra.IsAlgebraic.of_finite _ _

variable [Algebra Fq K] [IsScalarTower Fq (RatFunc Fq) K]

theorem FiniteDimensional.adjoin_algebraMap_X :
    FiniteDimensional (Fq⟮(algebraMap _ K (X : RatFunc Fq))⟯) K :=
  Module.Finite.of_restrictScalars_finite Fq⟮(X : RatFunc Fq)⟯ _ _

set_option backward.isDefEq.respectTransparency false in
theorem Algebra.IsAlgebraic.adjoin_algebraMap_X :
    Algebra.IsAlgebraic (Fq⟮(algebraMap _ K (X : RatFunc Fq))⟯) K :=
  tower_top (K := Fq⟮(X : RatFunc Fq)⟯) _

variable {y : K}

set_option backward.isDefEq.respectTransparency false in
theorem FunctionField.IsAlgebraic_X_over_adjoin_Transcendental (hy : Transcendental Fq y) :
    IsAlgebraic Fq⟮y⟯ (algebraMap _ K (X : RatFunc Fq)) :=
  IntermediateField.isAlgebraic_adjoin_iff.mpr (.adjoin_singleton transcendental_X hy
    (IntermediateField.isAlgebraic_adjoin_iff.mp (Algebra.IsAlgebraic.isAlgebraic y)))

set_option backward.isDefEq.respectTransparency false in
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
  let : FiniteDimensional Fq⟮y⟯ Fqyx :=
    adjoin.finiteDimensional
      (isAlgebraic_iff_isIntegral.mp (IsAlgebraic_X_over_adjoin_Transcendental hy))
  let : FiniteDimensional Fqyx K := by
    let := FiniteDimensional.adjoin_algebraMap_X (Fq := Fq) (K := K)
    unfold Fqyx
    rw [adjoin_simple_comm]
    let : IsScalarTower Fq⟮x⟯ Fqxy K := isScalarTower_mid' Fq⟮x⟯⟮y⟯
    exact .right Fq⟮x⟯ Fqxy K
  let : IsScalarTower Fq⟮y⟯ Fqyx K := isScalarTower_mid' Fq⟮y⟯⟮x⟯
  .trans Fq⟮y⟯ Fqyx K

set_option backward.isDefEq.respectTransparency false in
lemma Algebra.IsAlgebraic_of_transcendental {y : K} (hy : Transcendental Fq y) :
    Algebra.IsAlgebraic Fq⟮y⟯ K := by
  have := FunctionField.finiteDimensional_of_transcendental hy
  apply Algebra.IsAlgebraic.of_finite

section reducehyp

variable {Fq K : Type*} [Field Fq] [Field K] [Algebra Fq K] [Algebra (RatFunc Fq) K]
  [IsScalarTower Fq (RatFunc Fq) K] [FunctionField Fq K]

open IntermediateField

lemma finiteDimensional_of_transcendental' {y : K} (hy : Transcendental Fq y) :
    FiniteDimensional Fq⟮y⟯ K :=
  FunctionField.finiteDimensional_of_transcendental hy

end reducehyp
