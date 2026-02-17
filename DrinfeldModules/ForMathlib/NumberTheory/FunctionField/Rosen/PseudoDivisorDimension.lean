import DrinfeldModules.ForMathlib.NumberTheory.FunctionField.Ostrowski
import DrinfeldModules.ForMathlib.NumberTheory.FunctionField.Rosen.FiniteOverAdjoinTranscendental
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.RingTheory.DiscreteValuationRing.Basic

noncomputable section

universe u

open Multiplicative

variable {Fq F : Type*} [Field Fq] [Field F]
variable [Algebra (RatFunc Fq) F]
instance : Algebra Fq F := ((algebraMap (RatFunc Fq) F).comp (algebraMap Fq (RatFunc Fq))).toAlgebra


-- theorem Valuation.degree_pos : (v).degree (Fq := Fq) > 0 := by
--   apply Module.finrank_pos

open Valuation WithZero

variable (v : Valuation F ℤᵐ⁰)

-- TODO : think about name
/- We could also encode general divisors with a function `P/∼ → ℕ` that represent
the coefficients of the divisors. -/
/- I think we can assume that it is discrete and prove and the case
* v (π) from it. -/
/-- This a characterization `L(nP)` in terms of valuations-/
def LSpace (n : ℤ) : Submodule Fq F where
  carrier := {x : F | (∀ (w : Valuation F ℤᵐ⁰) (_ : ¬ w.IsEquiv v), w x ≤ 1) ∧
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
    sorry -- TODO: timeout
    /- simp_all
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
      sorry -- Proved in Ostrowski -/

/-
What are the lemmas we want on LSpace n?

Basic lemmas:
  - l(0) = 1
  - l((n+1)P) - l(nP) ≤ deg P
-/

/-
I am looking at the proof and if seems like we need the notion of a principal divisor.
Either with get rid of divisors in general - but we would need to think hard to get something equiv.
or we figure out the definition.
-/

section DiscreteValuationSubring

-- This is probably not ok, but why not?
structure DiscreteValuationSubring (F : Type u) [Field F] extends ValuationSubring F where
  isDiscrete : IsDiscreteValuationRing (toValuationSubring)

instance : SetLike (DiscreteValuationSubring F) F where
  coe A := A.toValuationSubring
  coe_injective' := by
    intro ⟨_, _⟩ ⟨_, _⟩ h
    replace h := SetLike.coe_injective' h
    congr

variable (D : DiscreteValuationSubring F)

theorem zero_mem : (0 : F) ∈ D := D.toSubring.zero_mem

theorem one_mem : (1 : F) ∈ D := D.toSubring.one_mem

theorem add_mem (x y : F) : x ∈ D → y ∈ D → x + y ∈ D := D.toSubring.add_mem

theorem mul_mem (x y : F) : x ∈ D → y ∈ D → x * y ∈ D := D.toSubring.mul_mem

theorem neg_mem (x : F) : x ∈ D → -x ∈ D := D.toSubring.neg_mem

theorem mem_or_inv_mem (x : F) : x ∈ D ∨ x⁻¹ ∈ D := D.mem_or_inv_mem' _

instance : SubringClass (DiscreteValuationSubring F) F where
  zero_mem := zero_mem
  add_mem {_} a b := add_mem _ a b
  one_mem := one_mem
  mul_mem {_} a b := mul_mem _ a b
  neg_mem {_} x := neg_mem _ x

variable (D : DiscreteValuationSubring F)

#check D.isDiscrete

instance : IsDiscreteValuationRing D := DiscreteValuationSubring.isDiscrete _

#check IsDiscreteValuationRing

def DiscreteValuationSubring.valuation (p : DiscreteValuationSubring F) : Valuation F ℤᵐ⁰ := sorry

#check D.valuation
#check D.toValuationSubring.valuation

open Finsupp
#check DiscreteValuationSubring F →₀ ℤ
#check Additive ℤᵐ⁰

def Divisor := DiscreteValuationSubring F →₀ WithTop ℤ

theorem discreteValuation_eq_zero_ae (a : F) : (fun (p : DiscreteValuationSubring F)
    ↦ (Valuation.toAddValuation p.valuation) a).support.Finite := sorry

/-
Do I need `Valuation.toAddValuation`?
-/
def PrincipalDivisor (a : F) : Divisor (F := F) :=
  Finsupp.ofSupportFinite (fun p ↦ (Valuation.toAddValuation p.valuation) a)
  (discreteValuation_eq_zero_ae a)



end DiscreteValuationSubring

section IsDiscreteValuationRing

structure Divisor' (F : Type u) [Field F] where
  toFun : ValuationSubring F →₀ WithTop ℤ
  isDiscrete (R : ValuationSubring F) (hR : ¬ IsDiscreteValuationRing R) :
    toFun R = 0

end IsDiscreteValuationRing

--def dim (n : ℤ) := Module.rank Fq (LSpace (Fq := Fq) v n)
