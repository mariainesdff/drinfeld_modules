/-
Copyright (c) 2026 Xavier Généreux, María Inés de Frutos-Fernández. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xavier Généreux, María Inés de Frutos-Fernández
-/
import DrinfeldModules.ForMathlib.Algebra.SkewPolynomial.Degree.Operations

/-! # Theory of degrees of skew polynomials -/

noncomputable section

open Finsupp Finset

open SkewPolynomial

namespace SkewPolynomial

universe u v

variable {R : Type u} {S : Type v} {a b c d : R} {n m : ℕ}

section Semiring

variable [Semiring R] {p q : SkewPolynomial R}

lemma natDegree_mul [NoZeroDivisors R] [MulSemiringAction (Multiplicative ℕ) R]
  {p q : SkewPolynomial R} (hp : p ≠ 0) (hq' : φ^[natDegree p] (leadingCoeff q) ≠ 0) :
    natDegree (p * q) = natDegree p + natDegree q := by
  have hq : q ≠ 0 := fun h0 ↦ by simp [h0] at hq'
  have hpq : p * q ≠ 0 := by
    refine leadingCoeff_ne_zero.mp
      (leadingCoeff_mul_of_ne hq' ▸ mul_ne_zero (leadingCoeff_ne_zero.mpr hp) hq')
  rw [← Nat.cast_inj (R := WithBot ℕ),  ← degree_eq_natDegree hpq,
    Nat.cast_add, ← degree_eq_natDegree hp, ← degree_eq_natDegree hq, NoZeroDivisors.degree_mul hq']

@[simp]
lemma natDegree_mul_of_injectiveSMul [NoZeroDivisors R] [MulSemiringAction (Multiplicative ℕ) R]
    [InjectiveSMul (Multiplicative ℕ) R]
    {p q : SkewPolynomial R} (hp : p ≠ 0) (hq : q ≠ 0) :
    natDegree (p * q) = natDegree p + natDegree q := by
  have hpq : p * q ≠ 0 := by
    rw [← leadingCoeff_ne_zero, @leadingCoeff_mul R _ _ _ _ p q]
    exact mul_ne_zero (leadingCoeff_ne_zero.mpr hp)
      fun h ↦ hq (leadingCoeff_eq_zero.mp (φ_iterate_eq_zero_iff.mp h))
  rw [← Nat.cast_inj (R := WithBot ℕ),  ← degree_eq_natDegree hpq,
    Nat.cast_add, ← degree_eq_natDegree hp, ← degree_eq_natDegree hq, degree_mul]

variable (p) in
lemma natDegree_smul {S : Type*} [Semiring S] [Module S R] [Module.IsTorsionFree S R]
    [IsCancelMulZero S] {a : S} (ha : a ≠ 0) :
    (a • p).natDegree = p.natDegree := by
  by_cases hp : p = 0
  · simp only [hp, smul_zero]
  · apply natDegree_eq_of_le_of_coeff_ne_zero
    · exact (natDegree_smul_le _ _).trans (le_refl _)
    · simp only [coeff_smul]
      simp_all only [← ne_eq, coeff_natDegree]
      apply smul_ne_zero ha
      simp [hp]

@[simp]
lemma natDegree_pow {R : Type*} [Ring R] [NoZeroDivisors R]
    [MulSemiringAction (Multiplicative ℕ) R] [InjectiveSMul (Multiplicative ℕ) R]
    (p : SkewPolynomial R) (n : ℕ) : natDegree (p ^ n) = n * natDegree p := by
  obtain rfl | hp := eq_or_ne p 0
  · obtain rfl | hn := eq_or_ne n 0 <;> simp [*]
  · have : Nontrivial R := ⟨⟨p.leadingCoeff, 0, leadingCoeff_ne_zero.mpr hp⟩⟩
    exact natDegree_pow' (pow_ne_zero n hp)
      fun h ↦ hp (leadingCoeff_eq_zero.mp (φ_iterate_eq_zero_iff.mp h))

end Semiring

end SkewPolynomial
