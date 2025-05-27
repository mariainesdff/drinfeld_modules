import Mathlib.LinearAlgebra.Dimension.Basic
import Mathlib.NumberTheory.FunctionField
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.LinearAlgebra.TensorProduct.Submodule


noncomputable section

section LinearIndependent

variable {A B : Type*} [Field A] [Field B] [Algebra A B]
variable {F G : Type*} [Field F] [Field G] [Algebra F G]

theorem lift_LinearIndependent_family {ι : Type*} (b : ι → B) (h : LinearIndependent A b) :
    ∃ b' : ι → G, LinearIndependent F b' :=
  sorry

open Basis

theorem t1 [FiniteDimensional F G] (h : ∀ {ι : Type*} (b : ι → B) (hA : LinearIndependent A b),
    ∃ b' : ι → G, LinearIndependent F b') : FiniteDimensional A B := by
  obtain ⟨j, ⟨b'⟩⟩  := Basis.exists_basis A B
  have : Finite (↑j) := by
    obtain ⟨b₀, hb⟩ :=
      lift_LinearIndependent_family (F := F) (G := G) ⇑b' (Basis.linearIndependent b')
    apply LinearIndependent.finite hb
  apply FiniteDimensional.of_fintype_basis b'

end LinearIndependent

namespace PseudoDivisor

open Function Multiplicative Set Valuation Algebra IsLocalRing


/-
## Notation
In what follows, `F` is a function field over `Fq`, a finite field.

-/

open RatFunc

variable {Fq F : Type*} [Field Fq] [Fintype Fq] [Field F]

variable [Algebra (RatFunc Fq) F] [FunctionField Fq F] (v : Valuation F ℤₘ₀)

/-- The Algebra given by the composition of `RatFunc.C` and the inclusion `ι` given by
the `FunctionField` instance.
Question : Is this ok to have as an instance? Does it create diamonds? -/
instance : Algebra Fq F := ((algebraMap (RatFunc Fq) F).comp (algebraMap Fq (RatFunc Fq))).toAlgebra

abbrev test := (Set.range (algebraMap (RatFunc Fq) F))

theorem FunctionField.baseField_mem_IntermediateField :
    ∀ r, (algebraMap Fq F) r ∈ (Set.range (algebraMap (RatFunc Fq) F)) :=
  fun r ↦ ⟨C r, rfl⟩

#check IntermediateField

def FunctionField.IntermediateField_RatFunc : IntermediateField Fq F where
    carrier := (Set.range (algebraMap (RatFunc Fq) F))
    mul_mem' ha hb := by
      simp_all
      obtain ⟨x, hx⟩ := ha
      obtain ⟨y, hy⟩ := hb
      use (x * y)
      simp_all
    add_mem' ha hb := by
      simp_all
      obtain ⟨x, hx⟩ := ha
      obtain ⟨y, hy⟩ := hb
      use (x + y)
      simp_all
    algebraMap_mem' := FunctionField.baseField_mem_IntermediateField
    inv_mem' := by
      simp_all
      intro w
      use (w⁻¹)
      simp_all

/-
TODO :
- [F : Fq(x)] is finite given by functionField_iff.
- The valuation ring is constant across the equivalence class of a valuation.
- So R would simply be v.
-/

variable [Algebra Fq F] [IsScalarTower Fq (RatFunc Fq) F]

instance dvr_of_nonTrivial [IsNontrivial v] :
    IsDiscreteValuationRing (v.valuationSubring) := sorry

#check v.valuationSubring

/-
X: I am doing this type of map often! Is it a good idea?
Should I generalize this? Given ringhom + proof that ring home lands in the carrier...
-/
def RingHom.constants_valuationSubring : Fq →+* v.valuationSubring where
  toFun a := ⟨algebraMap Fq F a, by simp; sorry /-v ((algebraMap Fq F) a) ≤ 1-/⟩
  map_one' := by ext; simp
  map_mul' := by simp
  map_zero' := by ext; simp
  map_add' := by simp

instance : Algebra Fq v.valuationSubring :=
  (RingHom.constants_valuationSubring v).toAlgebra

def _root_.Valuation.degree : ℕ := Module.finrank Fq (ResidueField v.valuationSubring)

local notation "R" => (ResidueField v.valuationSubring)

open IntermediateField
#synth Membership F (Ideal F)
#synth SetLike (Ideal F) F
#synth Membership F (ValuationSubring F)
#synth SetLike (ValuationSubring F) F
#synth SetLike (Ideal ↥(v.valuationSubring)) ↥(v.valuationSubring)
#check SetLike (Ideal ↥(v.valuationSubring)) ↥(v.valuationSubring)

instance : SetLike (Ideal ↥v.valuationSubring) F where
  coe s := by
    obtain l := s.carrier
    simp at l
    exact fun a ↦ dite (v a ≤ 1) (fun h ↦ l ⟨a, h⟩) (fun h ↦ False)
  coe_injective' := sorry


open Ideal in
theorem Prime.IsTranscendental_exists : ∃ y : F,
    y ∈ IsLocalRing.maximalIdeal (v.valuationSubring) ∧ Transcendental Fq y := sorry

theorem lift_LinearIndependent_family {ι : Type*} (y : F) (b : ι → R) (h : LinearIndependent Fq b) :
    ∃ b' : ι → F, LinearIndependent Fq⟮y⟯ b' :=
  sorry

open Basis

theorem t1 (y : F) [FiniteDimensional Fq⟮y⟯ F] (h : ∀ {ι : Type*} (b : ι → R) (hA : LinearIndependent Fq b),
    ∃ b' : ι → F, LinearIndependent Fq⟮y⟯ b') : FiniteDimensional Fq R := by
  obtain ⟨j, ⟨b'⟩⟩ := Basis.exists_basis Fq R
  have : Finite (↑j) := by
    obtain ⟨b₀, hb⟩ :=
      lift_LinearIndependent_family v y (ι := ↑j) ⇑b' (Basis.linearIndependent b')
    apply LinearIndependent.finite hb
  apply FiniteDimensional.of_fintype_basis b'
/-
TODO:
We have shown that [K : F(y)] is finite. We can use this to show the following:
-/
instance : FiniteDimensional Fq (ResidueField v.valuationSubring) := by
  sorry

theorem Valuation.degree_pos : (v).degree (Fq := Fq) > 0 := by
  apply Module.finrank_pos


open Valuation
-- TODO : think about name
/- We could also encode general divisors with a function `P/∼ → ℕ` that represent
the coefficients of the divisors. -/
/- I think we can assume that it is discrete and prove and the case
* v (π) from it. -/
/-- This a characterization `L(nP)` in terms of valuations-/
def LSpace (n : ℤ) : Submodule Fq F where
  carrier := {x : F | (∀ (w : Valuation F ℤₘ₀) (_ : ¬ w.IsEquiv v), w x ≤ 1) ∧
    v x ≤ ofAdd n}
  add_mem' := by
    intro a b ha hb
    constructor
    simp_all
    · intro w hw
      apply le_trans (Valuation.map_add w _ _) (max_le (ha.1 w hw) (hb.1 w hw))
    · apply le_trans (Valuation.map_add v _ _) (max_le (ha.2) (hb.2))
  zero_mem' := by simp
  smul_mem' := by
    simp_all
    intro c x hx hv
    constructor
    · intro w hw
      rw [Algebra.smul_def, Valuation.map_mul]
      apply mul_le_one₀ _ (by simp) (by simp_all only [not_false_eq_true])
      sorry -- (w ((algebraMap Fq F) c) ≤ 1) Proved in Ostrowski
    · rw [Algebra.smul_def, Valuation.map_mul]
      apply le_trans _ hv
      suffices (v ((algebraMap Fq F) c) ≤ 1) by
        simpa using mul_le_mul this (le_refl _) (by simp) (by simp)
      sorry -- Proved in Ostrowski

def dim (n : ℤ) := Module.rank Fq (LSpace (Fq := Fq) v n)
