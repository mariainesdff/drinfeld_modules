/-
Copyright (c) 2026 María Inés de Frutos-Fernández, Xavier Généreux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: María Inés de Frutos-Fernández, Xavier Généreux
-/
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.RingTheory.EuclideanDomain
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Polynomial.Content

-- TODO: delete?
/-! # TODO: seems unused (?)-/
section Polynomial

variable (R : Type*) [CommRing R]

variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]

variable (L : Type*) [Field L] [Algebra R L] {v : Valuation L Γ}

open Polynomial in
lemma valuation_aeval_monomial_le_valuation_pow
  (hv : ∀ a : R, a ≠ 0 → v (algebraMap R L a) ≤ 1) (w : L) (n : ℕ) {a : R} (ha : a ≠ 0) :
    v ((monomial n a).aeval w) ≤ (v w) ^ n := by
  simp only [← C_mul_X_pow_eq_monomial, map_mul, aeval_C, map_pow, aeval_X]
  refine mul_le_of_le_one_left' (hv a ha)

open Polynomial in
theorem valuation_aeval_le_valuation_X_pow_natDegree_of_one_lt_valuation_X (w : L)
    (hpos : 1 < v w) (hv : ∀ a : R, a ≠ 0 → v (algebraMap R L a) ≤ 1)
    {p : Polynomial R} : v (p.aeval w) ≤ v w ^ p.natDegree := by
  nth_rw 1 [as_sum_range p, map_sum]
  apply Valuation.map_sum_le _
  · intro i hi
    simp only [aeval_monomial, map_mul, map_pow]
    refine mul_le_of_le_one_of_le ?_ ?_
    · by_cases h : p.coeff i = 0
      · simp_all
      · apply hv _ h
    · refine pow_le_pow_right₀ ?_ ?_
      · exact hpos.le
      · exact Finset.mem_range_succ_iff.mp hi

end Polynomial
