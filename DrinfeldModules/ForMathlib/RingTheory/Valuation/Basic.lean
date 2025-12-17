import DrinfeldModules.ForMathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Algebra.IsSimpleRing
import Mathlib.RingTheory.Valuation.Discrete.Basic
import Mathlib.FieldTheory.Finite.Basic

-- TODO : PR to `Mathlib.RingTheory.Valuation.Basic`

set_option autoImplicit false -- DO NOT DELETE BEFORE PRing

universe u v

variable {Γ : Type*} (Fq : Type u) {F : Type v} [Field F] [LinearOrderedCommGroupWithZero Γ]
  [Field Fq]

class IsTrivialOnConstants [Algebra Fq F] (v : Valuation F Γ) where
  trivial : ∀ a : Fq, a ≠ 0 → v (algebraMap Fq F a) = 1

attribute [grind =] IsTrivialOnConstants.trivial

section IsTrivialOnConstants

variable [Algebra Fq F] (v : Valuation F Γ) [IsTrivialOnConstants Fq v]

@[simp]
theorem IsTrivialOnConstants.integer  : ∀ a : Fq, v (algebraMap Fq F a) ≤ 1 := by
  intro a
  rcases em (a = 0) with rfl | h
  · simp
  · simp [IsTrivialOnConstants.trivial (Fq := Fq) (v := v) a h]

end IsTrivialOnConstants

section Finite

lemma FiniteField.valuation_algebraMap_eq_one {Fq A Γ₀ : Type*} [Field Fq] [Fintype Fq]
    [Ring A] [Algebra Fq A] [LinearOrderedCommMonoidWithZero Γ₀] (v : Valuation A Γ₀) (a : Fq)
    (ha : a ≠ 0) : v (algebraMap Fq A a) = 1 := by
  have hpow : (v (algebraMap Fq A a)) ^ (Fintype.card Fq - 1) = 1 := by
    simp [← map_pow, FiniteField.pow_card_sub_one_eq_one a ha]
  grind [pow_eq_one_iff, → IsPrimePow.two_le, FiniteField.isPrimePow_card]

lemma FiniteField.valuation_algebraMap_le_one {Fq A Γ₀ : Type*} [Field Fq] [Fintype Fq]
    [Ring A] [Algebra Fq A] [LinearOrderedCommMonoidWithZero Γ₀] (v : Valuation A Γ₀) (a : Fq) :
    v (algebraMap Fq A a) ≤ 1 := by
  by_cases h0 : a = 0
  · simp [h0]
  · exact le_of_eq (FiniteField.valuation_algebraMap_eq_one v a h0)

instance [Algebra Fq F] (v : Valuation F Γ) [Fintype Fq] :
    IsTrivialOnConstants Fq v where
  trivial a ha := FiniteField.valuation_algebraMap_eq_one v a ha

end Finite
