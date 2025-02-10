import Mathlib.LinearAlgebra.Dimension.Basic
import Mathlib.NumberTheory.FunctionField
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.LinearAlgebra.TensorProduct.Submodule


noncomputable section

namespace PseudoDivisor

open Function Multiplicative Set Valuation Algebra IsLocalRing


/-
## Notation
In what follows, `F` is a function field over `Fq`, a finite field.

-/

open RatFunc

variable {Fq : Type*} [Field Fq] [Fintype Fq] (F : Type*) [Field F]
  [Algebra (RatFunc Fq) F] [FunctionField Fq F] (v : Valuation F ℤₘ₀)

/-- The Algebra given by the composition of `RatFunc.C` and the inclusion `ι` given by
the `FunctionField` instance.
Question : Is this ok to have as an instance? Does it create diamonds? -/
instance : Algebra Fq F := ((algebraMap (RatFunc Fq) F).comp (algebraMap Fq (RatFunc Fq))).toAlgebra

abbrev test := (Set.range (algebraMap (RatFunc Fq) F))

theorem FunctionField.baseField_mem_IntermediateField :
    ∀ r, (algebraMap Fq F) r ∈ (Set.range (algebraMap (RatFunc Fq) F)) :=
  fun r ↦ ⟨C r, rfl⟩

def FunctionField.IntermediateField.RatFunc : IntermediateField Fq F where
    carrier := test F
    mul_mem' ha hb := by aesop; use (w * w_1); aesop
    add_mem' ha hb := by aesop; use (w + w_1); aesop
    algebraMap_mem' := FunctionField.baseField_mem_IntermediateField Fq F
    inv_mem' := by aesop; use (w⁻¹); aesop

def FunctionField.IntermediateField.RatFunc_over_closure : IntermediateField Fq F where
    carrier := (Set.range Submodule.mulMap (algebraicClosure Fq F).toSubmodule
    ((FunctionField.IntermediateField.RatFunc Fq F).toSubmodule))
    mul_mem' ha hb := by aesop; use (w * w_1); aesop
    add_mem' ha hb := by aesop; use (w + w_1); aesop
    algebraMap_mem' := FunctionField.baseField_mem_IntermediateField Fq F
    inv_mem' := by aesop; use (w⁻¹); aesop

/-
TODO :
- [F : Fq] is finite given by functionField_iff.
- The valuation ring is constant across the equivalence class of a valuation.
- So R would simply be v.
-/

class Nontrivial : Prop where
  exists_val_ne_one : ∃ x : Fˣ, v x ≠ 1
/-
MI will add this.
-/
instance dvr_of_nonTrivial [Nontrivial F v] :
    DiscreteValuationRing (v.valuationSubring) := sorry

#check (RatFunc (algebraicClosure Fq F))

lemma l1 : Module.Finite (RatFunc Fq) (RatFunc (algebraicClosure Fq F)) ↔
    Module.Finite Fq (algebraicClosure Fq F) := by
  have : Module.finrank (RatFunc Fq) (RatFunc (algebraicClosure Fq F))
      = Module.finrank Fq (algebraicClosure Fq F) := sorry


def inj : (RatFunc (algebraicClosure Fq F)) → F := sorry

#check (RatFunc (algebraicClosure Fq F))

example : (⊥ : Subalgebra Fq F) = Set.range (algebraMap Fq F) := rfl

#check Submodule.mulMap (algebraicClosure Fq F).toSubmodule
    ((FunctionField.IntermediateField.RatFunc Fq F).toSubmodule)

theorem FunctionField.finite_algebraicClosure : Module.Finite Fq (algebraicClosure Fq F) := by
  rw [← l1]
  have : (RatFunc ↥(algebraicClosure Fq F)) = Ex Fq F := sorry
  apply IntermediateField.finiteDimensional_left (Ex Fq F)
/-
(hnt : y ∉ range (algebraMap Fq F))
-/
theorem FunctionField.base_adjoin_transcendental_finiteDimensional (y : F) :
    Module.Finite (Algebra.adjoin Fq {y}) F := by
  by_cases h : (y ∈ range (algebraMap Fq F))
  ·
  sorry

def _root_.Valuation.degree : ℕ := Module.finrank Fq (ResidueField v.valuationSubring)

instance : FiniteDimensional Fq (ResidueField v.valuationSubring) := by
  sorry

theorem Valuation.degree_pos : v.degree > 0 := by
  apply Module.finrank_pos




-- TODO : think about name
/- We could also encode generak divisors with a function `P/∼ → ℕ` that represent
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
      apply le_trans (map_add w _ _) (max_le (ha.1 w hw) (hb.1 w hw))
    · apply le_trans (map_add v _ _) (max_le (ha.2) (hb.2))
  zero_mem' := by simp
  smul_mem' := by
    simp_all
    intro c x hx hv
    constructor
    · intro w hw
      rw [smul_def, Valuation.map_mul]
      apply mul_le_one₀ _ (by simp) (by simp_all only [not_false_eq_true])
      sorry -- (w ((algebraMap Fq F) c) ≤ 1) Proved in Ostrowski
    · rw [smul_def, Valuation.map_mul]
      apply le_trans _ hv
      suffices (v ((algebraMap Fq F) c) ≤ 1) by
        simpa using mul_le_mul this (le_refl _) (by simp) (by simp)
      sorry -- Proved in Ostrowski

def dim (n : ℤ) := Module.rank Fq (LSpace Fq F v n)


/-
We need the degree
-/
