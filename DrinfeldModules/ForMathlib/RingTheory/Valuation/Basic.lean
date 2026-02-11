import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.Algebra.GroupWithZero.Range

-- TODO : PR to `Mathlib.RingTheory.Valuation.Basic` (See #33049)

set_option autoImplicit false -- DO NOT DELETE BEFORE PRing

variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
namespace Valuation
section IsTrivialOn

variable {B : Type*} (A : Type*) [CommSemiring A] [Ring B] [Algebra A B] (v : Valuation B Γ)
  [IsTrivialOn A v]

@[simp]
theorem IsTrivialOn.integer : ∀ a : A, v (algebraMap A B a) ≤ 1 := by
  intro a
  by_cases a = 0 <;> grind [zero_le']

-- I did not PR these two because it was hard to find a section for them.
@[simp]
theorem IsTrivialOn.le_integer : Set.range (algebraMap A B) ≤ (v.integer : Set B) := by
  intro a
  rcases em (a = 0) with rfl | h
  · simp
  · rintro ⟨a, rfl⟩
    simp [Valuation.integer]

@[simp]
theorem IsTrivialOn.le_valuationSubring {B : Type*} [Field B] [Algebra A B]
    (v : Valuation B Γ) [IsTrivialOn A v] :
    Set.range (algebraMap A B) ≤ (v.valuationSubring : Set B) :=
  IsTrivialOn.le_integer ..

end IsTrivialOn

section Integers

variable {O R : Type*} [CommRing R] [Field O] [Algebra O R] (v : Valuation R Γ)

theorem IsTrivialOn.of_le_one (hle : ∀ (x : O), v ((algebraMap O R) x) ≤ 1) :
    IsTrivialOn O v where
  eq_one a ha := Valuation.Integers.one_of_isUnit' (IsUnit.mk0 a ha) hle

end Integers

end Valuation

section

namespace FiniteField

open Valuation

variable {Fq A : Type*} [Field Fq] [Fintype Fq] [Ring A] [Algebra Fq A] (v : Valuation A Γ)

@[grind =>]
lemma valuation_algebraMap_eq_one (a : Fq) (ha : a ≠ 0) : v (algebraMap Fq A a) = 1 := by
  have hpow : (v (algebraMap Fq A a)) ^ (Fintype.card Fq - 1) = 1 := by
    simp [← map_pow, FiniteField.pow_card_sub_one_eq_one a ha]
  grind [pow_eq_one_iff, → IsPrimePow.two_le, FiniteField.isPrimePow_card]

lemma valuation_algebraMap_le_one (v : Valuation A Γ) (a : Fq) :
    v (algebraMap Fq A a) ≤ 1 := by by_cases a = 0 <;> grind [zero_le']

instance : IsTrivialOn Fq v where
  eq_one a ha := FiniteField.valuation_algebraMap_eq_one v a ha

end FiniteField


section IsEquiv

open WithZero

variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]

variable (A : Type*) [CommSemiring A] {F : Type*} [Ring F]

instance Valuation.setoidIsEquiv : Setoid (Valuation F Γ) where
  r := IsEquiv
  iseqv := ⟨fun _ ↦ IsEquiv.refl, (IsEquiv.symm ·), (IsEquiv.trans · ·)⟩

theorem Valuation.IsEquiv.isTrivialOn [Algebra A F] {v₁ v₂ : Valuation F Γ} (h : v₁.IsEquiv v₂)
    (h₁ : IsTrivialOn A v₁) : IsTrivialOn A v₂ where
  eq_one _ ha := h.eq_one_iff_eq_one.mp (IsTrivialOn.eq_one _ ha)

theorem Valuation.IsEquiv.isTrivialOn_iff [Algebra A F] {v₁ v₂ : Valuation F Γ} (h : v₁.IsEquiv v₂) :
    IsTrivialOn A v₁ ↔ IsTrivialOn A v₂ :=
  ⟨fun h₁ ↦ h.isTrivialOn A h₁, fun h₂ ↦ h.symm.isTrivialOn A h₂⟩

end IsEquiv
