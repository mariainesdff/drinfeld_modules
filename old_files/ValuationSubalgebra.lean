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

-- instance : Algebra Fq v.valuationSubring :=
--   RingHom.toAlgebra <| (algebraMap Fq F).codRestrict v.valuationSubring (by simp)

-- instance : IsScalarTower Fq v.valuationSubring F :=
--   IsScalarTower.of_algebraMap_eq (congrFun rfl)

-- def Valuation.valuationSubalgebra : Subalgebra Fq F where
--   __ := v.valuationSubring
--   algebraMap_mem' r := by simp

variable (F) in
structure ValuationSubalgebra : Type v extends ValuationSubring F, Subalgebra Fq F

instance : SetLike (ValuationSubalgebra Fq F) F where
  coe A := A.toValuationSubring
  coe_injective' := by
    intro ⟨_, _⟩ ⟨_, _⟩ h
    replace h := SetLike.coe_injective' h
    congr

variable {Fq}
variable (A : ValuationSubalgebra Fq F)

theorem mem_carrier (x : F) : x ∈ A.carrier ↔ x ∈ A := Iff.refl _

@[simp]
theorem mem_toSubring (x : F) : x ∈ A.toSubring ↔ x ∈ A := Iff.refl _

@[ext]
theorem ext (A B : ValuationSubalgebra Fq F) (h : ∀ x, x ∈ A ↔ x ∈ B) : A = B := SetLike.ext h

theorem zero_mem : (0 : F) ∈ A := A.toSubring.zero_mem

theorem one_mem : (1 : F) ∈ A := A.toSubring.one_mem

theorem add_mem (x y : F) : x ∈ A → y ∈ A → x + y ∈ A := A.toSubring.add_mem

theorem mul_mem (x y : F) : x ∈ A → y ∈ A → x * y ∈ A := A.toSubring.mul_mem

theorem neg_mem (x : F) : x ∈ A → -x ∈ A := A.toSubring.neg_mem

theorem mem_or_inv_mem (x : F) : x ∈ A ∨ x⁻¹ ∈ A := A.mem_or_inv_mem' _

instance : SubringClass (ValuationSubalgebra Fq F) F where
  zero_mem := zero_mem
  add_mem {_} a b := add_mem _ a b
  one_mem := one_mem
  mul_mem {_} a b := mul_mem _ a b
  neg_mem {_} x := neg_mem _ x

variable (Fq)

def Valuation.valuationSubalgebra : ValuationSubalgebra Fq F :=
  {v.valuationSubring with algebraMap_mem' := by simp}

#check (v.valuationSubalgebra Fq)
#check v.valuationSubring

#check IsLocalRing v.valuationSubring
#check IsLocalRing (v.valuationSubalgebra Fq).toValuationSubring
instance : IsLocalRing (v.valuationSubalgebra Fq) :=
  ValuationSubring.isLocalRing _

end IsTrivialOnConstants

section Finite

lemma FiniteField.valuation_algebraMap_eq_one {Fq A Γ₀ : Type*} [Field Fq] [Fintype Fq]
    [Ring A] [Algebra Fq A] [LinearOrderedCommMonoidWithZero Γ₀] (v : Valuation A Γ₀) (a : Fq)
    (ha : a ≠ 0) : v (algebraMap Fq A a) = 1 := by
  have hpow : (v (algebraMap Fq A a)) ^ (Fintype.card Fq - 1) = 1 := by
    simp [← map_pow, FiniteField.pow_card_sub_one_eq_one a ha]
  grind [pow_eq_one_iff, → IsPrimePow.two_le, FiniteField.isPrimePow_card]

instance [Algebra Fq F] (v : Valuation F Γ) [Fintype Fq] :
    IsTrivialOnConstants Fq v where
  trivial a ha := FiniteField.valuation_algebraMap_eq_one v a ha

end Finite
