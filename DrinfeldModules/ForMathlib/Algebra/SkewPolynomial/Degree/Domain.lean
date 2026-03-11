/-
Copyright (c) 2018 Chris Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors:
-/
import DrinfeldModules.ForMathlib.Algebra.SkewPolynomial.Degree.Operations

/-!
# Univariate polynomials form a domain

## Main results

* `Polynomial.instNoZeroDivisors`: `SkewPolynomial R` has no zero divisors if `R` does not
* `Polynomial.instDomain`: `SkewPolynomial R` is a domain if `R` is
-/

noncomputable section

open Finsupp Finset

open SkewPolynomial

namespace SkewPolynomial

universe u v

variable {R : Type u} {S : Type v} {a b c d : R} {n m : ℕ}

section Semiring

variable [Semiring R] [NoZeroDivisors R] {p q : SkewPolynomial R}
variable [MulSemiringAction (Multiplicative ℕ) R]

@[simp]
lemma NoZeroDivisors.natDegree_mul {R : Type*} [Ring R] [NoZeroDivisors R]
  [MulSemiringAction (Multiplicative ℕ) R]
  {p q : SkewPolynomial R} (hp : p ≠ 0) (hq' : φ^[natDegree p] (leadingCoeff q) ≠ 0) :
    natDegree (p * q) = natDegree p + natDegree q := by
  have hq : q ≠ 0 := fun h0 ↦ by simp [h0] at hq'
  have hpq : p * q ≠ 0 := by
    refine leadingCoeff_ne_zero.mp
      (leadingCoeff_mul_of_ne hq' ▸ mul_ne_zero (leadingCoeff_ne_zero.mpr hp) hq')
  rw [← Nat.cast_inj (R := WithBot ℕ),  ← degree_eq_natDegree hpq,
    Nat.cast_add, ← degree_eq_natDegree hp, ← degree_eq_natDegree hq, NoZeroDivisors.degree_mul hq']

@[simp]
lemma natDegree_mul {R : Type*} [Ring R] [NoZeroDivisors R]
  [MulSemiringAction (Multiplicative ℕ) R] [InjectiveSMul (Multiplicative ℕ) R]
  {p q : SkewPolynomial R} (hp : p ≠ 0) (hq : q ≠ 0) :
    natDegree (p * q) = natDegree p + natDegree q := by
  have hq : q ≠ 0 := fun h0 ↦ by simp [h0] at hq
  have hpq : p * q ≠ 0 := by
    rw [← leadingCoeff_ne_zero, @leadingCoeff_mul R _ _ _ _ p q]
    apply mul_ne_zero (leadingCoeff_ne_zero.mpr hp)
    -- These two lines should be a thm.
    simp only [φ_iterate_apply, ne_eq]
    exact fun hq' ↦ mt leadingCoeff_eq_zero.1 hq (InjectiveSMul.eq_zero_of_smul_eq_zero hq')
  rw [← Nat.cast_inj (R := WithBot ℕ),  ← degree_eq_natDegree hpq,
    Nat.cast_add, ← degree_eq_natDegree hp, ← degree_eq_natDegree hq, degree_mul]

omit [NoZeroDivisors R] in
variable (p) in
lemma natDegree_smul {S : Type*} [Semiring S] [Module S R] [Module.IsTorsionFree S R]
    [IsCancelMulZero S] {a : S}
    (ha : a ≠ 0) : (a • p).natDegree = p.natDegree := by
  by_cases hp : p = 0
  · simp only [hp, smul_zero]
  · apply natDegree_eq_of_le_of_coeff_ne_zero
    · exact (natDegree_smul_le _ _).trans (le_refl _)
    · simp only [coeff_smul]
      simp_all only [← ne_eq, coeff_natDegree]
      apply smul_ne_zero ha
      simp [hp]

-- @[simp]
-- lemma natDegree_pow (p : SkewPolynomial R) (n : ℕ) : natDegree (p ^ n) = n * natDegree p := by
--   classical
--   obtain rfl | hp := eq_or_ne p 0
--   · obtain rfl | hn := eq_or_ne n 0 <;> simp [*]
--   exact natDegree_pow' <| by
--     rw [← leadingCoeff_pow, Ne, leadingCoeff_eq_zero]; exact pow_ne_zero _ hp

-- lemma natDegree_le_of_dvd (h1 : p ∣ q) (h2 : q ≠ 0) : p.natDegree ≤ q.natDegree := by
--   obtain ⟨q, rfl⟩ := h1
--   rw [mul_ne_zero_iff] at h2
--   rw [natDegree_mul h2.1 h2.2]; exact Nat.le_add_right _ _

-- lemma degree_le_of_dvd (h1 : p ∣ q) (h2 : q ≠ 0) : degree p ≤ degree q := by
--   rcases h1 with ⟨q, rfl⟩; rw [mul_ne_zero_iff] at h2
--   exact degree_le_mul_left p h2.2

-- lemma eq_zero_of_dvd_of_degree_lt (h₁ : p ∣ q) (h₂ : degree q < degree p) : q = 0 := by
--   by_contra hc
--   exact lt_iff_not_ge.mp h₂ (degree_le_of_dvd h₁ hc)

-- lemma eq_zero_of_dvd_of_natDegree_lt (h₁ : p ∣ q) (h₂ : natDegree q < natDegree p) :
--     q = 0 := by
--   by_contra hc
--   exact lt_iff_not_ge.mp h₂ (natDegree_le_of_dvd h₁ hc)

-- lemma not_dvd_of_degree_lt (h0 : q ≠ 0) (hl : q.degree < p.degree) : ¬p ∣ q := by
--   by_contra hcontra
--   exact h0 (eq_zero_of_dvd_of_degree_lt hcontra hl)

-- lemma not_dvd_of_natDegree_lt (h0 : q ≠ 0) (hl : q.natDegree < p.natDegree) :
--     ¬p ∣ q := by
--   by_contra hcontra
--   exact h0 (eq_zero_of_dvd_of_natDegree_lt hcontra hl)

-- /-- This lemma is useful for working with the `intDegree` of a rational function. -/
-- lemma natDegree_sub_eq_of_prod_eq {p₁ p₂ q₁ q₂ : SkewPolynomial R} (hp₁ : p₁ ≠ 0) (hq₁ : q₁ ≠ 0)
--     (hp₂ : p₂ ≠ 0) (hq₂ : q₂ ≠ 0) (h_eq : p₁ * q₂ = p₂ * q₁) :
--     (p₁.natDegree : ℤ) - q₁.natDegree = (p₂.natDegree : ℤ) - q₂.natDegree := by
--   rw [sub_eq_sub_iff_add_eq_add]
--   norm_cast
--   rw [← natDegree_mul hp₁ hq₂, ← natDegree_mul hp₂ hq₁, h_eq]

end Semiring

end SkewPolynomial
