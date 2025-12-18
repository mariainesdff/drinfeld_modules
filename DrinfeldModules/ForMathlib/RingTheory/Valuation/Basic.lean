import DrinfeldModules.ForMathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Algebra.IsSimpleRing
import Mathlib.RingTheory.Valuation.Discrete.Basic
import Mathlib.FieldTheory.Finite.Basic

-- TODO : PR to `Mathlib.RingTheory.Valuation.Basic`

set_option autoImplicit false -- DO NOT DELETE BEFORE PRing

variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]

class IsTrivialOnConstants {B : Type*} (A : Type*) [CommSemiring A] [Ring B] [Algebra A B]
  (v : Valuation B Γ) where trivial : ∀ a : A, a ≠ 0 → v (algebraMap A B a) = 1

attribute [grind =>] IsTrivialOnConstants.trivial

section IsTrivialOnConstants

variable {B : Type*} (A : Type*) [CommSemiring A] [Ring B] [Algebra A B] (v : Valuation B Γ)
  [IsTrivialOnConstants A v]

@[simp]
theorem IsTrivialOnConstants.integer  : ∀ a : A, v (algebraMap A B a) ≤ 1 := by
  intro a
  by_cases a = 0 <;> grind [= map_zero, zero_le']

@[simp]
theorem IsTrivialOnConstants.le_integer : Set.range (algebraMap A B) ≤ (v.integer : Set B) := by
  intro a
  rcases em (a = 0) with rfl | h
  · simp
  · rintro ⟨a, rfl⟩
    simp [Valuation.integer]

@[simp]
theorem IsTrivialOnConstants.le_valuationSubring {B : Type*} [Field B] [Algebra A B]
    (v : Valuation B Γ) [IsTrivialOnConstants A v] :
    Set.range (algebraMap A B) ≤ (v.valuationSubring : Set B) :=
  IsTrivialOnConstants.le_integer ..

end IsTrivialOnConstants

section Finite

variable {Fq A : Type*} [Field Fq] [Fintype Fq] [Ring A] [Algebra Fq A] (v : Valuation A Γ)

@[grind =>]
lemma FiniteField.valuation_algebraMap_eq_one (a : Fq) (ha : a ≠ 0) : v (algebraMap Fq A a) = 1 := by
  have hpow : (v (algebraMap Fq A a)) ^ (Fintype.card Fq - 1) = 1 := by
    simp [← map_pow, FiniteField.pow_card_sub_one_eq_one a ha]
  grind [pow_eq_one_iff, → IsPrimePow.two_le, FiniteField.isPrimePow_card]

lemma FiniteField.valuation_algebraMap_le_one (v : Valuation A Γ) (a : Fq) :
    v (algebraMap Fq A a) ≤ 1 := by by_cases a = 0 <;> grind [= map_zero, zero_le']

instance : IsTrivialOnConstants Fq v where
  trivial a ha := FiniteField.valuation_algebraMap_eq_one v a ha

end Finite
