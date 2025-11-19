-- X : Is this still needed?
-- import Mathlib

-- noncomputable section

-- variable (Fq : Type*) [Field Fq] [Fintype Fq] (F : Type*) [Field F]
--   [Algebra (RatFunc Fq) F] [FunctionField Fq F]

-- instance : Algebra Fq F := ((algebraMap (RatFunc Fq) F).comp (algebraMap Fq (RatFunc Fq))).toAlgebra

-- variable (E : IntermediateField Fq F) [Field E] [Algebra Fq E] [Algebra.IsAlgebraic Fq E]

-- instance foo : Algebra (↥E) F := IntermediateField.toAlgebra _


-- /- open RatFunc
-- #check (algebraMap (RatFunc Fq) F) X
-- #check @Transcendental E F _ _ (foo Fq F E) --E _  _ ((algebraMap (RatFunc Fq) F) RatFunc.X)

-- --example : Transcendental E (algebraMap (RatFunc Fq) F x) := sorry

-- #check Transcendental.extendScalars
-- #check transcendental_iff_injective -/


-- lemma mem_image_aux' {K : Type*} [CommRing K] {R : Subring K} {y : R}
--     {I : Ideal R} (hy : ↑y ∈ Ideal.map (algebraMap R K) I) : y ∈ I := by
--   simp? [Ideal.map] at hy
--   sorry
