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

section Integers

variable {O R : Type*} [CommRing R] [Field O] [Algebra O R] (v : Valuation R Γ)

theorem IsTrivialOnConstants.of_le_one (hle : ∀ (x : O), v ((algebraMap O R) x) ≤ 1) :
    IsTrivialOnConstants O v where
  trivial a ha := Valuation.Integers.one_of_isUnit' (IsUnit.mk0 a ha) hle

end Integers

section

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

section IsEquiv

open WithZero

variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]

variable (A : Type*) [CommSemiring A] {F : Type*} [Field F]

instance Valuation.setoidIsEquiv : Setoid (Valuation F Γ) where
  r := IsEquiv
  iseqv := ⟨fun _ ↦ IsEquiv.refl, (IsEquiv.symm ·), (IsEquiv.trans · ·)⟩

-- see #33604
theorem Valuation.isNontrivial_ofIsEquiv {v₁ v₂ : Valuation F Γ} (h : v₁.IsEquiv v₂)
    [h₁ : IsNontrivial v₁] : IsNontrivial v₂ where
  exists_val_nontrivial := by
    obtain ⟨x, h0, h1⟩ := h₁
    use x
    simp only [ne_eq, map_eq_zero] at h0
    simp [← h.eq_one_iff_eq_one, h1, h0]

-- TODO : Generalize `[Field F]`.
theorem Valuation.isTrivialOn_ofIsEquiv [Algebra A F]
    {v₁ v₂ : Valuation F Γ} (h : v₁.IsEquiv v₂)
    [h₁ : IsTrivialOnConstants A v₁] : IsTrivialOnConstants A v₂ where
  trivial := by
    intro a h0
    rw [← h.eq_one_iff_eq_one]
    apply IsTrivialOnConstants.trivial _ h0

end IsEquiv
