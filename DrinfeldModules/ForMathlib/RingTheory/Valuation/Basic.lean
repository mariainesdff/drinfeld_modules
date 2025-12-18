import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.Algebra.GroupWithZero.Range

-- TODO : PR to `Mathlib.RingTheory.Valuation.Basic` (See #33049)

set_option autoImplicit false -- DO NOT DELETE BEFORE PRing

variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]

/-- A valuation on an `A`-algebra `B` is trivial on constants if the nonzero elements of the
  base ring `A` are mapped to `1`.

  This is true, for example, when `A` is a finite field.
  See `FiniteField.instIsTrivialOnConstants`. -/
class IsTrivialOnConstants {B : Type*} (A : Type*) [CommSemiring A] [Ring B] [Algebra A B]
  (v : Valuation B Γ) where trivial : ∀ a : A, a ≠ 0 → v (algebraMap A B a) = 1

attribute [grind =>] IsTrivialOnConstants.trivial

section IsTrivialOnConstants

variable {B : Type*} (A : Type*) [CommSemiring A] [Ring B] [Algebra A B] (v : Valuation B Γ)
  [IsTrivialOnConstants A v]

@[simp]
theorem IsTrivialOnConstants.integer : ∀ a : A, v (algebraMap A B a) ≤ 1 := by
  intro a
  by_cases a = 0 <;> grind [= map_zero, zero_le']

-- I did not PR these two because it was hard to find a section for them.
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

namespace FiniteField

variable {Fq A : Type*} [Field Fq] [Fintype Fq] [Ring A] [Algebra Fq A] (v : Valuation A Γ)

@[grind =>]
lemma valuation_algebraMap_eq_one (a : Fq) (ha : a ≠ 0) : v (algebraMap Fq A a) = 1 := by
  have hpow : (v (algebraMap Fq A a)) ^ (Fintype.card Fq - 1) = 1 := by
    simp [← map_pow, FiniteField.pow_card_sub_one_eq_one a ha]
  grind [pow_eq_one_iff, → IsPrimePow.two_le, FiniteField.isPrimePow_card]

lemma valuation_algebraMap_le_one (v : Valuation A Γ) (a : Fq) :
    v (algebraMap Fq A a) ≤ 1 := by by_cases a = 0 <;> grind [= map_zero, zero_le']

instance : IsTrivialOnConstants Fq v where
  trivial a ha := FiniteField.valuation_algebraMap_eq_one v a ha

end FiniteField

section IsNontrivial

open Valuation

variable {R : Type*} [Ring R] (v : Valuation R Γ) [hv : v.IsNontrivial]

-- #33060
instance : Nontrivial (MonoidWithZeroHom.valueGroup v) := by
  obtain ⟨x, h0, h1⟩ := hv.exists_val_nontrivial
  refine (Subgroup.nontrivial_iff_exists_ne_one (MonoidWithZeroHom.valueGroup v)).mpr ?_
  use (Units.mk0 (v x) h0), MonoidWithZeroHom.mem_valueGroup v (Set.mem_range_self x)
  simpa [Units.ext_iff] using h1

end IsNontrivial
