import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.RingTheory.Algebraic.Integral

/-
We formalise here the first step of the set up in
Rosen's Number Theory in Function Field. (p.46)

That is, we show that, when `E` is algebraic over `F` then
`[E : F] = [E(x) : F(x)] ≤ [K : F(x)]`.

## Implementation note
At first I tried to define multiple `Algebra` instances to denote the inclusions I thought
I would need to use. However, since matching instances need to be defEq and `Algebra` contains
data this seemed to cause all sort of issue.

In the end, the easiest way to go seemed to define only what is needed and deduce everything from
there.

Question: Is there a bettwe way to do this? In some sense, the proofs given here where
we rewrite specific `IsScalarTower` identities seem very weird to me.
-/

noncomputable section

set_option autoImplicit false -- DO NOT DELETE BEFORE PRing

open Polynomial TensorProduct nonZeroDivisors

-- section Zulip

-- section CommRing

-- variable (k K : Type*) [CommRing k] [IsDomain k] [CommRing K] [IsDomain K] [Algebra k K]
--   [FaithfulSMul k K]

-- attribute [local instance] Polynomial.algebra

-- variable [Algebra.IsAlgebraic k K]

-- variable (l L : Type*) [CommRing l] [CommRing L] [Algebra k l] [Algebra k[X] l]
--   [IsScalarTower k k[X] l] [IsFractionRing k[X] l] [Algebra k[X] L] [Algebra K[X] L]
--   [IsScalarTower k[X] K[X] L] [IsFractionRing K[X] L]

-- instance : IsLocalization (Algebra.algebraMapSubmonoid K[X] k[X]⁰) L :=
--   (IsLocalization.iff_of_le_of_exists_dvd _ K[X]⁰
--     (map_le_nonZeroDivisors_of_injective _
--       (map_injective _ <| FaithfulSMul.algebraMap_injective ..) le_rfl) fun _p hp ↦
--         have ⟨q, ne, eq⟩ := exists_dvd_map_of_isAlgebraic (ne_zero hp)
--         ⟨_, ⟨q, mem_nonZeroDivisors_of_ne_zero ne, rfl⟩, eq⟩).mpr
--     inferInstance

-- def tensorPolynomialEquiv : l ⊗[k[X]] K[X] ≃ₗ[k[X]] L :=
--   IsLocalizedModule.linearEquiv k[X]⁰ (TensorProduct.mk _ _ _ 1)
--     (IsScalarTower.toAlgHom k[X] K[X] <| L).toLinearMap

-- def baseChangeEquiv : l ⊗[k] K ≃ₗ[k[X]] L :=
--   AlgebraTensorModule.congr (TensorProduct.rid k[X] <| l).symm (.refl k K) ≪≫ₗ
--     AlgebraTensorModule.assoc .. ≪≫ₗ congr (.refl ..)
--     (Algebra.IsPushout.equiv k k[X] K K[X]) ≪≫ₗ tensorPolynomialEquiv k K l L

-- end CommRing

-- end Zulip


-- See #27640
-- namespace Polynomial.Algebra

-- variable (R L : Type*) [CommRing R] [Field L] [IsDomain R] [Algebra R[X] L] [FaithfulSMul R[X] L]

-- scoped instance (priority := low) liftAlgebra : Algebra (RatFunc R) L :=
--   RingHom.toAlgebra (IsFractionRing.lift (FaithfulSMul.algebraMap_injective R[X] _))

-- scoped instance isScalarTower_liftAlgebra :
--     IsScalarTower R[X] (RatFunc R) L :=
--   IsScalarTower.of_algebraMap_eq fun x =>
--     (IsFractionRing.lift_algebraMap (FaithfulSMul.algebraMap_injective R[X] L) x).symm

-- attribute [local instance] Polynomial.algebra

-- scoped instance faithfulSMul' (K E : Type*) [Field K] [Field E] [Algebra K E]
--     [FaithfulSMul K E] : FaithfulSMul K[X] (RatFunc E) :=
--   (faithfulSMul_iff_algebraMap_injective ..).mpr <|
--     (IsFractionRing.injective E[X] _).comp
--       (Polynomial.map_injective _ <| FaithfulSMul.algebraMap_injective K E)

-- end Polynomial.Algebra

-- section Zulip

-- section Field

-- open Polynomial.Algebra

-- attribute [local instance] Polynomial.algebra

-- variable (k K : Type*) [Field k] [Field K] [Algebra k K] [Algebra.IsAlgebraic k K]

-- -- theorem ratFunc_rank_eq : Module.rank (RatFunc k) (RatFunc K) = Module.rank k K := by
-- --   have := IsLocalization.linearMap_compatibleSMul k[X]⁰ (RatFunc k)
-- --   simpa [Module.rank_baseChange] using (baseChangeEquiv k K (RatFunc k)
-- --     (RatFunc K)).restrictScalars (RatFunc k)|>.symm.lift_rank_eq

-- -- theorem ratFunc_finrank_eq : Module.finrank (RatFunc k) (RatFunc K) = Module.finrank k K := by
-- --   by_cases hf : Module.Finite (RatFunc k) (RatFunc K)
-- --   · have hrank := ratFunc_rank_eq k K
-- --     rw [← Module.finrank_eq_rank] at hrank
-- --     exact (Module.finrank_eq_of_rank_eq hrank.symm).symm
-- --   · have hf' : ¬ Module.Finite k K := by
-- --       rwa [← Module.rank_lt_aleph0_iff, ← ratFunc_rank_eq, Module.rank_lt_aleph0_iff]
-- --     rw [Module.finrank_of_not_finite hf, Module.finrank_of_not_finite hf']

-- end Field

-- end Zulip

-- section new

-- open RatFunc

-- open Algebra.IsAlgebraic

-- attribute [local instance] Polynomial.algebra

-- variable (k K : Type*) [Field k] [Field K] [Algebra k K] [Algebra.IsAlgebraic k K]

-- -- See #27640
-- theorem ratFunc_rank_eq : Module.rank (RatFunc k) (RatFunc K) = Module.rank k K := by
--   rw [Algebra.IsAlgebraic.rank_of_isFractionRing k[X] (RatFunc k) K[X] (RatFunc K),
--     rank_polynomial_polynomial]

-- -- See #27640
-- theorem ratFunc_finrank_eq : Module.finrank (RatFunc k) (RatFunc K) = Module.finrank k K := by
--   by_cases hf : Module.Finite (RatFunc k) (RatFunc K)
--   · have hrank := ratFunc_rank_eq k K
--     rw [← Module.finrank_eq_rank] at hrank
--     exact (Module.finrank_eq_of_rank_eq hrank.symm).symm
--   · have hf' : ¬ Module.Finite k K := by
--       rwa [← Module.rank_lt_aleph0_iff, ← ratFunc_rank_eq, Module.rank_lt_aleph0_iff]
--     rw [Module.finrank_of_not_finite hf, Module.finrank_of_not_finite hf']

-- end new

section Finite

open Polynomial RatFunc

variable (Fq F : Type*) [Field Fq] [Field F] [Algebra Fq F] (E : IntermediateField Fq F)

attribute [local instance] Polynomial.algebra

theorem Polynomial.algebraMap_ratFunc_comp_eq (a : Fq[X]) :
    algebraMap (RatFunc Fq) (RatFunc E) (algebraMap Fq[X] (RatFunc Fq) a) =
      algebraMap E[X] (RatFunc E) (algebraMap Fq[X] E[X] a) := by
  simp_rw [← IsScalarTower.algebraMap_apply]
  --; rfl -- It would be nice if we can remove this new `rfl`.
  --This is caused by `algebraMap_def` being in the simp set. Maybe we should remove it?

variable [Algebra (RatFunc Fq) F]

local instance : Algebra E[X] F :=
  RingHom.toAlgebra (aeval (R := E) (algebraMap (RatFunc Fq) F X))

theorem IntermediateField.polynomial_algebraMap :
  algebraMap E[X] F = aeval (R := E) (algebraMap (RatFunc Fq) F X) := rfl

-- Unused
-- local instance : FaithfulSMul Fq[X] (RatFunc Fq) :=
--   (faithfulSMul_iff_algebraMap_injective ..).mpr
--     ((IsFractionRing.injective Fq[X] _).comp Function.injective_id)

lemma isScalarTower_polynomial_polynomial_intermediateField
    [Algebra Fq[X] F] [IsScalarTower Fq[X] (RatFunc Fq) F]
    [IsScalarTower Fq (RatFunc Fq) F] : IsScalarTower Fq[X] E[X] F := by
  apply IsScalarTower.of_algebraMap_eq (fun r ↦ ?_)
  induction r using Polynomial.induction_on' with
  | add p q hp hq => simp_all
  | monomial n a =>
    rw [algebraMap_def, E.polynomial_algebraMap, ← C_mul_X_pow_eq_monomial]
    simp only [map_mul, map_pow, coe_mapRingHom, map_C,
      map_X, RingHom.coe_coe, aeval_C, IntermediateField.algebraMap_apply,
      SubalgebraClass.coe_algebraMap, aeval_X]
    rw [← algebraMap_eq, ← algebraMap_X]
    rw [IsScalarTower.algebraMap_apply _ (RatFunc Fq) _]
    rw [IsScalarTower.algebraMap_apply Fq (RatFunc Fq) F]
    rw [IsScalarTower.algebraMap_apply Fq Fq[X] (RatFunc Fq)]
    rw [IsScalarTower.algebraMap_apply Fq[X] (RatFunc Fq) F]

variable [Algebra.IsAlgebraic Fq E] [IsScalarTower Fq (RatFunc Fq) F]

theorem IntermediateField.polynomial_algebraMap_injective :
    Function.Injective (algebraMap E[X] F) := by
  rw [E.polynomial_algebraMap, RingHom.coe_coe, ← transcendental_iff_injective]
  apply Transcendental.extendScalars (R := Fq)
  rw [transcendental_iff]
  intro p hp
  rw [← algebraMap_X, aeval_algebraMap_eq_zero_iff,
    aeval_algebraMap_eq_zero_iff] at hp
  simp_all

local instance : FaithfulSMul E[X] F := (faithfulSMul_iff_algebraMap_injective E[X] F).mpr
    (E.polynomial_algebraMap_injective Fq F)

-- Needed to speed up compilation of the next two lemma statements.
local instance : SMul (RatFunc Fq) (RatFunc E) := Algebra.toSMul

/-
I don't know if this is the way to do it but it goes from 2.7 to 1.2 seconds. -/
lemma isScalarTower_ratFunc_intermediateField : IsScalarTower Fq (RatFunc E) F := by
  letI : Algebra E E[X] := algebraOfAlgebra -- speed
  letI : SMul E E[X] := Algebra.toSMul -- speed
  letI : DistribMulAction E E := Semiring.toModule.toDistribMulAction -- speed
  letI : DistribMulAction E E[X] := distribMulAction -- speed
  letI : Algebra E (RatFunc E) := instAlgebraOfPolynomial E E -- speed
  letI : SMul E (RatFunc E) := Algebra.toSMul -- needed
  letI : Algebra Fq (RatFunc E) := instAlgebraOfPolynomial E Fq -- speed
  letI : SMul Fq (RatFunc E) := Algebra.toSMul -- speed
  letI : IsScalarTower Fq E (RatFunc E) := IsScalarTower.of_algebraMap_eq (congrFun rfl) -- needed
  letI : IsScalarTower E (RatFunc E) F := by
    apply IsScalarTower.of_algebraMap_eq (fun x ↦ ?_)
    rw [IsScalarTower.algebraMap_apply E E[X] (RatFunc E),
      ← IsScalarTower.algebraMap_apply E[X] (RatFunc E) F,
      ← IsScalarTower.algebraMap_apply E E[X] F]
  apply IsScalarTower.of_algebraMap_eq (fun x ↦ ?_)
  rw [IsScalarTower.algebraMap_apply Fq E F,
    IsScalarTower.algebraMap_apply Fq E (RatFunc E),
    IsScalarTower.algebraMap_apply E (RatFunc E) F]

variable [Algebra Fq[X] F] [IsScalarTower Fq[X] (RatFunc Fq) F]

-- TODO PR RatFunc.induction_on as default induction lemma.
lemma isScalarTower_ratFunc_ratFunc_intermediateField :
    IsScalarTower (RatFunc Fq) (RatFunc E) F := by
  letI := isScalarTower_ratFunc_intermediateField Fq F E
  letI := isScalarTower_polynomial_polynomial_intermediateField
  apply IsScalarTower.of_algebraMap_eq (R := RatFunc Fq) (S := RatFunc E) (A := F) (fun a ↦ ?_)
  induction a using RatFunc.induction_on with | f p q hq =>
  suffices ∀ r, (algebraMap (RatFunc Fq) F) ((algebraMap Fq[X] (RatFunc Fq)) r) =
  (algebraMap (RatFunc E) F) ((algebraMap E[X] (RatFunc E)) ((algebraMap Fq[X] E[X]) r)) by
    aesop (add norm algebraMap_ratFunc_comp_eq)
  intro r
  rw [← IsScalarTower.algebraMap_apply]
  rw [← IsScalarTower.algebraMap_apply]
  rw [← IsScalarTower.algebraMap_apply]

variable [FiniteDimensional (RatFunc Fq) F]

-- This became slower after updating Mathlib :(
local instance : Module.Finite (RatFunc Fq) (RatFunc E) :=
  letI : IsScalarTower (RatFunc Fq) (RatFunc E) F :=
    isScalarTower_ratFunc_ratFunc_intermediateField Fq F E
  Module.Finite.equiv (AlgEquiv.ofInjectiveField
    (IsScalarTower.toAlgHom (RatFunc Fq) (RatFunc E) F)).toLinearEquiv.symm

local instance FunctionField.finite_intermediateField_of_isAlgebraic : Module.Finite Fq E :=
  letI : NoZeroSMulDivisors (RatFunc Fq) (RatFunc E) :=
    GroupWithZero.toNoZeroSMulDivisors
  Module.finite_of_finrank_pos (finrank_ratFunc_ratFunc Fq E ▸ Module.finrank_pos)

end Finite
