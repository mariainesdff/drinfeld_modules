import Mathlib.FieldTheory.Finite.Basic
import DrinfeldModules.ForMathlib.Algebra.Group.Submonoid.Basic
import DrinfeldModules.ForMathlib.Algebra.SkewPolynomial.Degree.Units
import DrinfeldModules.ForMathlib.Algebra.SkewPolynomial.Degree.Support
import DrinfeldModules.ForMathlib.Algebra.SkewPolynomial.Eval.Defs
import DrinfeldModules.ForMathlib.RingTheory.Valuation.Discrete.Equiv
import Mathlib.RingTheory.Valuation.Extension

universe u

noncomputable section

open Function Multiplicative Set Valuation WithZero

/-- An auxiliary class packing together a type `R` and two natural numbers `p` and `k`, which
allows a ring `R` to be endowed with a `MulSemiringAction` instance induced by the `k`th iterated
Frobenius map (see `RingFrobData.mulSemiringAction`). -/
class RingFrobData (R : Type*) (p k : outParam ℕ) where

namespace RingFrobData

variable (R : Type*) (p k : ℕ) [CommRing R] [RingFrobData R p k] [CharP R p] [Fact (Nat.Prime p)]
  (Fq : Type*) [Field Fq] [Fintype Fq] [h_card : Fact (Fintype.card Fq = p ^ k)] [Algebra Fq R]

/-- The `MulSemiringAction` of `Multiplicative ℕ` on `R` induced by the `k`th iterated
  Frobenius map. -/
@[nolint unusedArguments]
instance mulSemiringAction [RingFrobData R p k] :
    MulSemiringAction (Multiplicative ℕ) R :=
  MulSemiringAction.compHom _ (powersHom _ (iterateFrobenius R p k))

lemma smul_def {c : Multiplicative ℕ} {x : R} :
    c • x = (iterateFrobenius R p k)^[toAdd c] x := rfl

lemma smul_apply {c : Multiplicative ℕ} {x : R} :
    c • x = x ^ (p ^ k) ^ (toAdd c) := by
  rw [smul_def R p k, show ⇑(iterateFrobenius R p k) = fun x => x ^ p ^ k from rfl, pow_iterate]

instance [RingFrobData R p k] [IsReduced R] : InjectiveSMul (Multiplicative ℕ) R where
  eq_zero_of_smul_eq_zero {c} {x} h := by
    rwa [smul_def, ← iterate_map_zero (iterateFrobenius R p k) (toAdd c),
      (Function.Injective.iterate (iterateFrobenius_inj R p k) (toAdd c) ).eq_iff] at h

instance : SMulCommClass (Multiplicative ℕ) Fq R where
  smul_comm m a r := by
    simp_all only [Algebra.smul_def, smul_mul', smul_def]
    congr
    rw [← iterateFrobenius_mul_apply, iterateFrobenius_def, ← RingHom.map_pow]
    congr
    rw [pow_mul]
    convert FiniteField.pow_card_pow (Multiplicative.toAdd m) a
    simp [h_card.out]

end RingFrobData

section SkewPolynomial

-- TODO : move
@[simp]
theorem two_le_base {p k : ℕ} [Fact (Nat.Prime p)] [NeZero k] : 2 ≤ p ^ k := by
  refine (Nat.clog_le_iff_le_pow ?_).mp ?_
  · aesop (add unsafe [Nat.Prime.one_lt, Fact.elim])
  · rw [Nat.clog_eq_one (by rfl) (by aesop (add unsafe [Nat.Prime.two_le, Fact.elim]))]
    exact NeZero.one_le

-- TODO : move
theorem SkewPolynomial.induction {M : Type*} [Semiring M]
  {p : SkewPolynomial M → Prop} (f : SkewPolynomial M) (h0 : p 0)
  (ha : ∀ (n : ℕ) (b : M) (f : SkewPolynomial M), n ∉ f.support → b ≠ 0 → p f →
    p (SkewPolynomial.monomial n b + f)) : p f := by
  apply SkewMonoidAlgebra.induction <;> aesop

end SkewPolynomial
