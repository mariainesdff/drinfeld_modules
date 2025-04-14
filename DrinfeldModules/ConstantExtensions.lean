import Mathlib.NumberTheory.FunctionField
import Mathlib.RingTheory.Localization.BaseChange

noncomputable section

set_option autoImplicit false -- DO NOT DELETE BEFORE PRing

namespace Polynomial

variable (R L : Type*) [CommRing R] [Field L] [IsDomain R] [Algebra R[X] L] [FaithfulSMul R[X] L]

scoped instance (priority := high) liftAlgebra : Algebra (RatFunc R) L :=
  RingHom.toAlgebra (IsFractionRing.lift (FaithfulSMul.algebraMap_injective R[X] _))

scoped instance isScalarTower_liftAlgebra :
    IsScalarTower R[X] (RatFunc R) L :=
  IsScalarTower.of_algebraMap_eq fun x =>
    (IsFractionRing.lift_algebraMap (FaithfulSMul.algebraMap_injective R[X] L) x).symm

attribute [local instance] Polynomial.algebra

scoped instance faithfulSMul' (K E : Type*) [Field K] [Field E] [Algebra K E]
    [FaithfulSMul K E] : FaithfulSMul K[X] (RatFunc E) :=
  (faithfulSMul_iff_algebraMap_injective ..).mpr <|
    (IsFractionRing.injective E[X] _).comp
      (Polynomial.map_injective _ <| FaithfulSMul.algebraMap_injective K E)

end Polynomial

open Polynomial

section injection

variable (Fq F : Type*) [Field Fq] [Field F] [Algebra Fq F]

variable (E : IntermediateField Fq F)

attribute [local instance] Polynomial.algebra

instance : Algebra (RatFunc Fq) (RatFunc ↥E) := liftAlgebra Fq (RatFunc ↥E)

-- To speed up the next instance
instance : SMul (RatFunc Fq) (RatFunc ↥E) := Algebra.toSMul

instance : IsScalarTower Fq[X] (RatFunc Fq) (RatFunc ↥E) :=
  isScalarTower_liftAlgebra Fq (RatFunc ↥E)

theorem square_apply (a : Fq[X]) :
    (algebraMap (RatFunc Fq) (RatFunc E)) ((algebraMap Fq[X] (RatFunc Fq)) a) =
    (algebraMap E[X] (RatFunc E)) ((algebraMap Fq[X] E[X]) a) := by
  simp only [← IsScalarTower.algebraMap_apply]

theorem square_apply' (p : Fq[X]) (n : Nat) :
  (algebraMap Fq[X] (↥E)[X]) (C (p.coeff n)) =
    C ( (algebraMap Fq (↥E)) (p.coeff n)) := by
  simp only [C_eq_algebraMap]
  rw [← IsScalarTower.algebraMap_apply Fq _ E[X]]
  rw [← IsScalarTower.algebraMap_apply Fq _ E[X]]


-- TODO: remove after updating mathlib
@[simp]
theorem Polynomial.algebraMap_def  (R A : Type*) [CommSemiring R] [Semiring A] [Algebra R A] :
  algebraMap R[X] A[X] = mapRingHom (algebraMap R A) := rfl

-- Now this should not be needed
/- theorem lift_X : algebraMap Fq[X] E[X] X = X := by
  simp -/

variable [Algebra (RatFunc Fq) F]-- [IsScalarTower Fq (RatFunc Fq) F]

instance : Algebra E[X] F :=
  RingHom.toAlgebra (Polynomial.aeval (R := E) (algebraMap (RatFunc Fq) F RatFunc.X))

theorem inj_def :
    algebraMap E[X] F = Polynomial.aeval (R := E) (algebraMap (RatFunc Fq) F RatFunc.X) := rfl

instance : FaithfulSMul Fq[X] (RatFunc Fq) :=
  (faithfulSMul_iff_algebraMap_injective ..).mpr
    ((IsFractionRing.injective Fq[X] _).comp Function.injective_id)

variable [Algebra.IsAlgebraic Fq E] [IsScalarTower Fq (RatFunc Fq) F]

theorem injective_extend_aeval_to_ratfunc_x :
    Function.Injective (algebraMap E[X] F) := by
  rw [inj_def, RingHom.coe_coe, ← transcendental_iff_injective]
  apply Transcendental.extendScalars (R := Fq)
  rw [transcendental_iff]
  intro p hp
  rw [← RatFunc.algebraMap_X, Polynomial.aeval_algebraMap_eq_zero_iff,
    Polynomial.aeval_algebraMap_eq_zero_iff] at hp
  aesop

instance : FaithfulSMul E[X] F := (faithfulSMul_iff_algebraMap_injective E[X] F).2
    (injective_extend_aeval_to_ratfunc_x Fq F E)

instance : SMul (RatFunc Fq) (RatFunc E) := Algebra.toSMul

instance IsScalarTower.liftRatFunc  :
    IsScalarTower (RatFunc Fq) (RatFunc E) F := by
  apply IsScalarTower.of_algebraMap_eq (R := RatFunc Fq) (S := RatFunc ↥E) (A := F)
  intro a
  induction' a using RatFunc.induction_on with p q hq
  simp only [ne_eq, map_div₀, square_apply]
  suffices ∀ r, (algebraMap (RatFunc Fq) F) ((algebraMap Fq[X] (RatFunc Fq)) r) =
     (algebraMap (RatFunc E) F) ((algebraMap E[X] (RatFunc E)) ((algebraMap Fq[X] E[X]) r)) by aesop
  intro p
  rw [← sum_monomial_eq p]; simp only [← smul_X_eq_monomial, Sum, sum]
  simp
  congr
  ext n
  rw [Algebra.smul_def]
  simp [← IsScalarTower.algebraMap_apply E[X] (RatFunc E) F]
  congr
  · rw [inj_def Fq F E]
    simp only [← RatFunc.algebraMap_eq_C, square_apply', RingHom.coe_coe, aeval_C,
      IntermediateField.algebraMap_apply, IntermediateField.coe_algebraMap_apply,
      ← IsScalarTower.algebraMap_apply]
    sorry
/-   · rw [inj_def Fq F E]
    --simp [lift_X]
    sorry -/

end injection

section Zulip
variable (k K : Type*)

open Polynomial TensorProduct nonZeroDivisors

noncomputable section

variable [CommRing k] [IsDomain k] [CommRing K] [IsDomain K] [Algebra k K] [FaithfulSMul k K]

attribute [local instance] Polynomial.algebra

instance : Algebra.IsPushout k k[X] K K[X] := .symm inferInstance

variable [Algebra.IsAlgebraic k K]

variable (l L : Type*) [CommRing l] [Algebra k[X] l] [IsFractionRing k[X] l]
  [CommRing L] [Algebra K[X] L] [IsFractionRing K[X] L]

instance : IsLocalization
    (Algebra.algebraMapSubmonoid K[X] k[X]⁰) L :=
  (IsLocalization.iff_of_le_of_exists_dvd _ K[X]⁰
    (map_le_nonZeroDivisors_of_injective _
      (map_injective _ <| FaithfulSMul.algebraMap_injective ..) le_rfl) fun _p hp ↦
        have ⟨q, ne, eq⟩ := exists_dvd_map_of_isAlgebraic k _ (ne_zero hp)
        ⟨_, ⟨q, mem_nonZeroDivisors_of_ne_zero ne, rfl⟩, eq⟩).mpr
    inferInstance

instance : IsLocalization
    (Algebra.algebraMapSubmonoid K[X] k[X]⁰) L :=
  (IsLocalization.iff_of_le_of_exists_dvd _ K[X]⁰
    (map_le_nonZeroDivisors_of_injective _
      (map_injective _ <| FaithfulSMul.algebraMap_injective ..) le_rfl) fun _p hp ↦
        have ⟨q, ne, eq⟩ := exists_dvd_map_of_isAlgebraic k _ (ne_zero hp)
        ⟨_, ⟨q, mem_nonZeroDivisors_of_ne_zero ne, rfl⟩, eq⟩).mpr
    inferInstance

def ratFuncLinearEquiv [Algebra k[X] L] [IsScalarTower k[X] K[X] L] :
    l ⊗[k[X]] K[X] ≃ₗ[k[X]] L :=
  IsLocalizedModule.linearEquiv k[X]⁰ (TensorProduct.mk _ _ _ 1)
    (IsScalarTower.toAlgHom k[X] K[X] <| L).toLinearMap

instance : Algebra k[X] (FractionRing k[X] ⊗[k] K) := Algebra.TensorProduct.leftAlgebra
instance [Algebra k l] [SMulCommClass k k[X] l] : Algebra k[X] (l ⊗[k] K) :=
  Algebra.TensorProduct.leftAlgebra

set_option profiler true in
instance IsFractionRing.scalarTower:
by letI := RingHom.toAlgebra ((algebraMap k[X] l).comp (algebraMap k k[X]));
    exact IsScalarTower k k[X] l :=
    letI := RingHom.toAlgebra ((algebraMap k[X] l).comp (algebraMap k k[X]));
    IsScalarTower.of_algebraMap_eq (congrFun rfl)

def ratFuncLinearEquiv' [Algebra k[X] L] [IsScalarTower k[X] K[X] L] :
  letI := RingHom.toAlgebra ((algebraMap k[X] l).comp (algebraMap k k[X]));
  l ⊗[k] K ≃ₗ[k[X]] L :=
  letI := RingHom.toAlgebra ((algebraMap k[X] l).comp (algebraMap k k[X]));
  AlgebraTensorModule.congr (TensorProduct.rid k[X] <| l).symm (.refl k K) ≪≫ₗ
    AlgebraTensorModule.assoc .. ≪≫ₗ congr (.refl ..)
    (Algebra.IsPushout.equiv k k[X] K K[X]) ≪≫ₗ ratFuncLinearEquiv k K l L

end

open scoped RatFunc

attribute [local instance] Polynomial.algebra

variable [Field k] [Field K] [IsDomain K] [Algebra k K] [Algebra.IsAlgebraic k K]

instance : Algebra (RatFunc k) (RatFunc K) := liftAlgebra k (RatFunc K)

theorem ratFunc_rank_eq : Module.rank (RatFunc k) (RatFunc K) = Module.rank k K := by
  have := IsLocalization.linearMap_compatibleSMul k[X]⁰ (RatFunc k)
  letI := RingHom.toAlgebra ((algebraMap k[X] (RatFunc k)).comp (algebraMap k k[X]));
  have eq := (ratFuncLinearEquiv' k K (RatFunc k) (RatFunc K)).restrictScalars
    (RatFunc k)|>.symm.lift_rank_eq
  simpa [Module.rank_baseChange] using eq

-- TODO: golf
theorem ratFunc_finrank_eq : Module.finrank (RatFunc k) (RatFunc K) = Module.finrank k K := by
  by_cases hf : Module.Finite (RatFunc k) (RatFunc K)
  · have hrank := ratFunc_rank_eq k K
    rw [← Module.finrank_eq_rank] at hrank
    exact (Module.finrank_eq_of_rank_eq hrank.symm).symm
  · have hf' : ¬ Module.Finite k K := by
      rwa [← Module.rank_lt_aleph0_iff, ← ratFunc_rank_eq, Module.rank_lt_aleph0_iff]
    rw [Module.finrank_of_not_finite hf, Module.finrank_of_not_finite hf']

end Zulip

section Finite



variable {Fq F : Type*} [Field Fq] [Field F] [Algebra Fq F] [Algebra Fq[X] F]
  [Algebra (RatFunc Fq) F] [FunctionField Fq F]
variable (E : IntermediateField Fq F) [Algebra.IsAlgebraic Fq E]

attribute [local instance] Polynomial.algebra Polynomial.liftAlgebra

/-scoped instance (priority := high) liftAlgebra : Algebra (RatFunc R) L :=
  RingHom.toAlgebra (IsFractionRing.lift (FaithfulSMul.algebraMap_injective R[X] _))

scoped instance isScalarTower_liftAlgebra :
    IsScalarTower R[X] (RatFunc R) L :=
  IsScalarTower.of_algebraMap_eq fun x =>
    (IsFractionRing.lift_algebraMap (FaithfulSMul.algebraMap_injective R[X] L) x).symm-/

instance : Algebra (RatFunc ↥E) F := by
  --apply RingHom.toAlgebra (IsFractionRing.lift (A := E[X]) (FunctionField.algebraMap_injective _ _))
  --apply Polynomial.liftAlgebra
  sorry
instance : IsScalarTower (RatFunc Fq) (RatFunc ↥E) F := sorry --by apply?

instance : Module.Finite (RatFunc Fq) (RatFunc ↥E) :=
  Module.Finite.equiv (AlgEquiv.ofInjectiveField
    (IsScalarTower.toAlgHom (RatFunc Fq) (RatFunc E) F)).toLinearEquiv.symm

theorem FunctionField.finite_intermediateField_of_isAlgebraic' : Module.Finite Fq E := by
  apply Module.finite_of_finrank_pos
  rw [← ratFunc_finrank_eq Fq E]
  exact Module.finrank_pos

end Finite

section algebraic

variable (Fq F : Type*) [Field Fq] [Field F] [Algebra Fq F] [Algebra (RatFunc Fq) F]
variable [FunctionField Fq F] (y : F)

open Polynomial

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
