import Mathlib

noncomputable section
section instances

open Polynomial
variable (K : Type*)
variable (R : Type*) [CommRing R]
variable (L : Type*) [Field L] [Algebra R L] [IsFractionRing R L]

noncomputable abbrev IsFractionRing.liftAlgebra
    [IsDomain R] [Field K] [Algebra R K]
    [FaithfulSMul R K] : Algebra L K :=
  RingHom.toAlgebra (IsFractionRing.lift (FaithfulSMul.algebraMap_injective R _))

noncomputable abbrev RatFunc.liftAlgebra
    [IsDomain R] [Field K] [Algebra R[X] K]
    [FaithfulSMul R[X] K] : Algebra (RatFunc R) K :=
      IsFractionRing.liftAlgebra K R[X] (RatFunc R)

instance RatFunc.isScalarTower_liftAlgebra [IsDomain R] [Field K] [Algebra R[X] K]
    [FaithfulSMul R[X] K] :
    by letI := IsFractionRing.liftAlgebra (K := K) R[X] (RatFunc R);
        exact IsScalarTower R[X] (RatFunc R) K := by
  letI := IsFractionRing.liftAlgebra (K := K) R[X] (RatFunc R)
  exact IsScalarTower.of_algebraMap_eq fun x =>
    (IsFractionRing.lift_algebraMap (FaithfulSMul.algebraMap_injective R[X] K) x).symm

variable (k : Type*) [Field k] [Field K] [Algebra k K] [FaithfulSMul k K]
attribute [local instance] Polynomial.algebra
instance FaithfulSMul_specRatFunc : FaithfulSMul k[X] (RatFunc K) :=
  (faithfulSMul_iff_algebraMap_injective ..).mpr <|
    (IsFractionRing.injective K[X] _).comp (map_injective _ <| FaithfulSMul.algebraMap_injective ..)

end instances

section injection
open Polynomial
open scoped algebraMap

variable (Fq F : Type*) [Field Fq] [Field F] [Algebra (RatFunc Fq) F]

instance : Algebra Fq F := ((algebraMap (RatFunc Fq) F).comp (algebraMap Fq (RatFunc Fq))).toAlgebra

instance : IsScalarTower Fq (RatFunc Fq) F := by exact IsScalarTower.of_algebraMap_eq (congrFun rfl)

variable (E : IntermediateField Fq F)
attribute [local instance] Polynomial.algebra RatFunc.liftAlgebra

theorem square_apply (a : Fq[X]) :
    (algebraMap (RatFunc Fq) (RatFunc E)) ((algebraMap Fq[X] (RatFunc Fq)) a) =
    (algebraMap E[X] (RatFunc E)) ((algebraMap Fq[X] E[X]) a) := by
  simp only [← IsScalarTower.algebraMap_apply]

instance : Algebra E E[X] := Polynomial.algebraOfAlgebra
instance : SMul E E[X] := Algebra.toSMul
instance : IsScalarTower Fq E E[X] := by exact IsScalarTower.of_algebraMap_eq (congrFun rfl)

theorem square_apply' (p : Fq[X]) (n : Nat) :
  (algebraMap Fq[X] (↥E)[X]) (C (p.coeff n)) =
    C ( (algebraMap Fq (↥E)) (p.coeff n)) := by
  simp only [C_eq_algebraMap]
  rw [← IsScalarTower.algebraMap_apply Fq _ E[X]]
  rw [← IsScalarTower.algebraMap_apply Fq _ E[X]]

theorem lift_X : ((algebraMap Fq[X] (↥E)[X]) X) = X := by
  rw [show algebraMap Fq[X] E[X] = mapRingHom _ by rfl]
  simp

instance : Algebra E[X] F :=
  RingHom.toAlgebra (Polynomial.aeval (R := E) (algebraMap (RatFunc Fq) F RatFunc.X))

theorem inj_def :
    algebraMap E[X] F = Polynomial.aeval (R := E) (algebraMap (RatFunc Fq) F RatFunc.X) := rfl

set_option synthInstance.maxHeartbeats 100000 in
instance : FaithfulSMul Fq[X] (RatFunc Fq) := inferInstance

variable [Algebra.IsAlgebraic Fq E]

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

instance IsScalarTower.liftRatFunc :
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
  · rw [inj_def Fq F E]
    simp [lift_X]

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
instance [Algebra k l] [SMulCommClass k k[X] l] : Algebra k[X] (l ⊗[k] K) := Algebra.TensorProduct.leftAlgebra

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

attribute [local instance] Polynomial.algebra RatFunc.liftAlgebra

variable [Field k] [Field K] [IsDomain K] [Algebra k K] [Algebra.IsAlgebraic k K]

theorem ratFunc_rank_eq  : Module.rank (RatFunc k) (RatFunc K) = Module.rank k K := by
  have := IsLocalization.linearMap_compatibleSMul k[X]⁰ (RatFunc k)
  letI := RingHom.toAlgebra ((algebraMap k[X] (RatFunc k)).comp (algebraMap k k[X]));
  letI : IsScalarTower k[X] K[X] (RatFunc K) := IsScalarTower.of_algebraMap_eq (congrFun rfl)
  have eq := (ratFuncLinearEquiv' k K (RatFunc k) (RatFunc K)).restrictScalars (RatFunc k)|>.symm.lift_rank_eq
  simpa [Module.rank_baseChange] using eq

end Zulip

section Finite

variable (Fq F : Type*) [Field Fq] [Field F] [Algebra (RatFunc Fq) F] [FunctionField Fq F]
variable (E : IntermediateField Fq F) [Algebra.IsAlgebraic Fq E]

attribute [local instance] Polynomial.algebra RatFunc.liftAlgebra



theorem FunctionField.Finite_of_isAlgebraic_over_constants : Module.Finite Fq E := by
  obtain this2 := Module.Finite.equiv (AlgEquiv.ofInjectiveField
    (IsScalarTower.toAlgHom (RatFunc Fq) (RatFunc E) F)).toLinearEquiv.symm
  letI : Module Fq E := Algebra.toModule
  rwa [← Module.rank_lt_aleph0_iff, ← ratFunc_rank_eq Fq E, Module.rank_lt_aleph0_iff]


theorem FunctionField.Finite_of_algebraicClosure :
    Module.Finite Fq (algebraicClosure Fq F) :=
  FunctionField.Finite_of_isAlgebraic_over_constants _ _ _

end Finite

section algebraic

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

#synth IsFractionRing Fq[X] (RatFunc Fq)


#synth Algebra Fq[X] (RatFunc Fq)

#check RatFunc.instIsFractionRingPolynomial Fq

instance : Algebra Fq[X] F :=
  ((algebraMap (RatFunc Fq) F).comp (algebraMap Fq[X] (RatFunc Fq))).toAlgebra

#check Polynomial.aeval

open Algebra

#check (adjoin Fq {y})[X]
#check (adjoin Fq[X] {y})


/-
Maybe there is something to be done with coeff inj.
-/
-- def PartialEval' (i : Fin 2) (b : F) (p : MvPolynomial (Fin 2) Fq) :
--     (adjoin Fq {b})[X] := by



def PartialEval (i : Fin 2) (b : F) (p : MvPolynomial (Fin 2) Fq) :
    (adjoin Fq {b})[X] :=
  MvPolynomial.eval₂ (algebraMap Fq (adjoin Fq {b})[X]) (fun (j : Fin 2) ↦
    if j = i then
      letI : Algebra (adjoin Fq {b}) (adjoin Fq {b})[X] := by exact algebraOfAlgebra
      algebraMap (adjoin Fq {b}) (adjoin Fq {b})[X]
        (⟨b, self_mem_adjoin_singleton _ _⟩ : (adjoin Fq {b})) else X) p

theorem PartialEval_def (i : Fin 2) (b : F) :
  (PartialEval Fq F i b) = MvPolynomial.eval₂ (algebraMap Fq (adjoin Fq {b})[X]) (fun (j : Fin 2) ↦
    if j = i then
      letI : Algebra (adjoin Fq {b}) (adjoin Fq {b})[X] := by exact algebraOfAlgebra
      algebraMap (adjoin Fq {b}) (adjoin Fq {b})[X]
        (⟨b, self_mem_adjoin_singleton _ _⟩ : (adjoin Fq {b})) else X) := rfl

theorem PartialEval_injective (i : Fin 2) (b : F) : Function.Injective (PartialEval Fq F i b) := by
  rw [Function.Injective, PartialEval_def]
  aesop
  match i with
  | 0 =>
    simp [MvPolynomial.eval₂_eq'] at a
    ext inj
    sorry

  | 1 => simp [MvPolynomial.eval₂_eq'] at a
         sorry

/-
In this example, we try to pass through Fq(x,y). However this does not work because the maps
are not injective.

f ∈ Fq(x)[Y] want to see it as Fq(x)[Y] → Fq[X][Y] → Fq[Y][X] → Fq(y)[X]
-/
example (h : IsAlgebraic (Algebra.adjoin Fq {(algebraMap Fq[X] F) X}) y):
  IsAlgebraic (Algebra.adjoin Fq {y}) ((algebraMap Fq[X] F) X) := by
  obtain ⟨f,hnezero,halg⟩ := h
  unfold IsAlgebraic
  let g := aeval_Algebra _ y f
  let g' : Subalgebra.restrictScalars Fq (Algebra.adjoin ↥(Algebra.adjoin Fq {(algebraMap Fq[X] F) X}) {y}) :=
    ⟨g, by simp only [SetLike.coe_mem]⟩
  rw [← Algebra.adjoin_union_eq_adjoin_adjoin, Set.union_comm,
    Algebra.adjoin_union_eq_adjoin_adjoin] at g'
  let g'' : (Algebra.adjoin ↥(Algebra.adjoin Fq {y}) {(algebraMap Fq[X] F) X}) :=
    ⟨g', by simp only [SetLike.coe_mem]⟩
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

#check (MvPolynomial.aeval (R := Fq) (fun _ : Fin 1 ↦ y)).range


example (h : IsAlgebraic (Polynomial.aeval (R := Fq) ((algebraMap Fq[X] F) X)).range y):
  IsAlgebraic ((Polynomial.aeval (R := Fq) y).range)
    ((algebraMap Fq[X] F) X) := by
  obtain ⟨f,hnezero,halg⟩ := h
  sorry --use f


example (h : IsAlgebraic (MvPolynomial.aeval (R := Fq) (fun _ : Fin 1 ↦ ((algebraMap Fq[X] F) X))).range y):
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
