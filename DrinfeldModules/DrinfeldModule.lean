import Mathlib.Algebra.CharP.ExpChar
import Mathlib.NumberTheory.FunctionField
import DrinfeldModules.ForMathlib.Algebra.SkewPolynomial.Basic
import DrinfeldModules.FromMathlib.DiscreteValuation

set_option autoImplicit false -- DO NOT DELETE BEFORE PRing

noncomputable section

section MulSemiringAction

open Multiplicative

-- TODO: PR to Mathlib
def RingHom.toMulSemiringAction {R : Type*} [Semiring R] (φ : R →+* R) :
    MulSemiringAction (Multiplicative ℕ) R where
  smul      := fun n r ↦ φ^[toAdd n] r
  one_smul  := fun r ↦ rfl
  mul_smul  := fun n m r ↦ by
    simp only [HSMul.hSMul, toAdd_mul, Function.iterate_add, Function.comp_apply]
  smul_zero := iterate_map_zero _
  smul_add  := iterate_map_add _
  smul_one  := iterate_map_one _
  smul_mul  := iterate_map_mul _

--#find_home! RingHom.toMulSemiringAction

end MulSemiringAction

open Multiplicative Valuation

section CoeffRing

variable (Fq : Type) [Field Fq] [Fintype Fq] (F : Type) [Field F] [Algebra (RatFunc Fq) F]
  [FunctionField Fq F] (v : Valuation F ℤₘ₀) [IsDiscrete v] /- (hv : ∃ r : F, v r ≠ 0 ∧ v r ≠ 1) -/

def coeffRing : Subring F where
  carrier := {x : F | ∀ (w : Valuation F ℤₘ₀) (hw : w.IsDiscrete) (hwv : w ≠ v), w x ≤ 1}
  mul_mem' := fun hx hy ↦ by
    simp only [ne_eq, Set.mem_setOf_eq, _root_.map_mul] at hx hy ⊢
    exact fun w hwdis hwv ↦  mul_le_one (hx w hwdis hwv) (WithZero.zero_le _) (hy w hwdis hwv)
  one_mem'  := by simp only [ne_eq, Set.mem_setOf_eq, _root_.map_one, le_refl, implies_true]
  add_mem'  := sorry
  zero_mem' := by simp only [ne_eq, Set.mem_setOf_eq, _root_.map_zero, zero_le', implies_true]
  neg_mem'  := by simp only [ne_eq, Set.mem_setOf_eq, Valuation.map_neg, imp_self, implies_true]

end CoeffRing

section SkewPolynomial

open Multiplicative Valuation

class RingFrobData (R : Type*) (p k : outParam ℕ) where

-- The fact that `Fq` and `F` live in `Type` is forced by Mathlib
variable (R : Type*) (p k : ℕ) [CommRing R] [RingFrobData R p k] [CharP R p] [Fact (Nat.Prime p)]
  (Fq : Type) [Field Fq] [Fintype Fq] (h_card : Fintype.card Fq = p^k)
  (F : Type) [Field F] [Algebra (RatFunc Fq) F] [FunctionField Fq F]
  (v : Valuation F ℤₘ₀) [IsDiscrete v] /- (hv : ∃ r : F, v r ≠ 0 ∧ v r ≠ 1) -/
  [Algebra (coeffRing F v) R]

-- Q: it might be worth it to define a qth power Frobenius. TODO: discuss with authors.

instance iterateFrobenius.MulSemiringAction [RingFrobData R p k] :
    MulSemiringAction (Multiplicative ℕ) R :=
  RingHom.toMulSemiringAction (iterateFrobenius R p k)

lemma iterateFrobenius_smul_def (m : Multiplicative ℕ) (b : R) :
    m • b = (iterateFrobenius R p k)^[toAdd m] b := rfl

instance : SMulCommClass (Multiplicative ℕ) (coeffRing F v) R where
  smul_comm n x r := by sorry

instance : Semiring (SkewPolynomial R) := SkewPolynomial.semiring

instance : Ring (SkewPolynomial R) := SkewPolynomial.ring

instance : Algebra (coeffRing F v) (SkewPolynomial R) := SkewPolynomial.algebra

end SkewPolynomial

section DrinfeldModule

variable (R : Type*) (p k : ℕ) [CommRing R] [RingFrobData R p k] [CharP R p] [Fact (Nat.Prime p)]
  (Fq : Type) [Field Fq] [Fintype Fq] (h_card : Fintype.card Fq = p^k)
  (F : Type) [Field F] [Algebra (RatFunc Fq) F] [FunctionField Fq F]
  (v : Valuation F ℤₘ₀) [IsDiscrete v] /- (hv : ∃ r : F, v r ≠ 0 ∧ v r ≠ 1) -/
  [Algebra (coeffRing F v) R]

#check SkewPolynomial.C

structure DrinfeldModule extends Algebra (coeffRing F v) (SkewPolynomial R) where
  derivative := (fun a : coeffRing F v ↦ SkewPolynomial.coeff (algebraMap (coeffRing F v)
    (SkewPolynomial R) a) 0) = (algebraMap (coeffRing F v) R) --TODO: rw in terms of SP.C
  nontrivial := (algebraMap (coeffRing F v) (SkewPolynomial R)) ≠
    (algebraMap R (SkewPolynomial R)).comp (algebraMap (coeffRing F v) R)

end DrinfeldModule
