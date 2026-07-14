/-
Copyright (c) 2026 María Inés de Frutos-Fernández, Xavier Généreux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: María Inés de Frutos-Fernández, Xavier Généreux
-/
import DrinfeldModules.ForMathlib.Data.InjectiveSMul
import Mathlib.FieldTheory.Finite.Basic

/-!
# RingFrobData

The auxiliary class `RingFrobData` packs together a type `R` and two natural numbers `p` and `k`,
to allow a commutative semiring `R` to be endowed with the `MulSemiringAction` instance induced by
the `p^k-th` Frobenius map.

## Main definitions

* `RingFrobData R p k` packs together a type `R` and two natural numbers `p` and `k`.
* `RingFrobData.mulSemiringAction`: the `MulSemiringAction` of `Multiplicative ℕ` on `R` induced by
  the by the `p^k-th` Frobenius map.
-/

universe u

noncomputable section

open Function Multiplicative Set WithZero

/-- An auxiliary class packing together a type `R` and two natural numbers `p` and `k`, which
allows a ring `R` to be endowed with the `MulSemiringAction` instance induced by the `p^k-th`
Frobenius map (see `RingFrobData.mulSemiringAction`). -/
class RingFrobData (R : Type*) (p k : outParam ℕ) where

namespace RingFrobData

variable (R : Type*) (p k : ℕ)

section CommSemiring

variable [CommSemiring R] [CharP R p] [Fact (Nat.Prime p)]
  (Fq : Type*) [Field Fq] [Finite Fq] [h_card : Fact (Nat.card Fq = p ^ k)] [Algebra Fq R]

/-- The `MulSemiringAction` of `Multiplicative ℕ` on `R` induced by the by the `p^k-th`
Frobenius map. -/
@[nolint unusedArguments]
instance mulSemiringAction [RingFrobData R p k] :
    MulSemiringAction (Multiplicative ℕ) R :=
  MulSemiringAction.compHom _ (powersHom _ (iterateFrobenius R p k))

variable [RingFrobData R p k]

lemma smul_def {c : Multiplicative ℕ} {x : R} :
    c • x = (iterateFrobenius R p k)^[toAdd c] x := rfl

lemma smul_apply {c : Multiplicative ℕ} {x : R} :
    c • x = x ^ (p ^ k) ^ (toAdd c) := by
  rw [smul_def R p k, show ⇑(iterateFrobenius R p k) = fun x => x ^ p ^ k from rfl, pow_iterate]

instance : SMulCommClass (Multiplicative ℕ) Fq R where
  smul_comm m a r := by
    simp only [Algebra.smul_def, smul_mul', smul_def, ← iterateFrobenius_mul_apply,
      iterateFrobenius_def, ← RingHom.map_pow, pow_mul]
    have : Fintype Fq := .ofFinite Fq
    conv_rhs => rw [← FiniteField.pow_card_pow (Multiplicative.toAdd m) a]
    rw [Fintype.card_eq_nat_card]
    simp [-Nat.card_eq_fintype_card, h_card.out]

end CommSemiring

section Ring

variable [CommRing R] [RingFrobData R p k] [CharP R p] [Fact (Nat.Prime p)]
  (Fq : Type*) [Field Fq] [Finite Fq] [h_card : Fact (Nat.card Fq = p ^ k)] [Algebra Fq R]

instance [IsReduced R] : InjectiveSMul (Multiplicative ℕ) R where
  eq_zero_of_smul_eq_zero {c} {x} h := by
    rwa [smul_def, ← iterate_map_zero (iterateFrobenius R p k) (toAdd c),
      (Function.Injective.iterate (iterateFrobenius_inj R p k) (toAdd c) ).eq_iff] at h

end Ring

end RingFrobData
