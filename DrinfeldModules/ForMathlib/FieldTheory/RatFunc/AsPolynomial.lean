/-
Copyright (c) 2026 María Inés de Frutos-Fernández, Xavier Généreux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: María Inés de Frutos-Fernández, Xavier Généreux
-/
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.RingTheory.Valuation.Basic

/-! # Numerators and denominators of rational functions -/

namespace RatFunc

open Polynomial Valuation

variable {k : Type*} [Field k]

lemma num_mk {p q : k[X]} (hpq : IsCoprime p q) (hq : q.Monic) :
    num (.mk p q) = p := by
  classical
  rw [← gcd_isUnit_iff, Polynomial.isUnit_iff] at hpq
  obtain ⟨c, hc, hceq⟩ := hpq
  rw [mk_eq_div, num_div, ← hceq, div_C, div_C, mul_comm p, ← mul_assoc, ← map_mul]
  suffices h1 : (q * Polynomial.C c⁻¹).leadingCoeff⁻¹ * c⁻¹  = 1 by
    rw [h1, map_one, one_mul]
  simp [mul_comm, mul_inv_cancel₀ hc.ne_zero, hq]

lemma denom_mk {p q : k[X]} (hpq : IsCoprime p q) (hq : q.Monic) :
    denom (.mk p q) = q := by
  classical
  rw [← gcd_isUnit_iff, Polynomial.isUnit_iff] at hpq
  obtain ⟨c, hc, hceq⟩ := hpq
  rw [mk_eq_div, denom_div _ hq.ne_zero, ← hceq, div_C, mul_comm q, ← mul_assoc, ← map_mul]
  suffices hlc : (Polynomial.C c⁻¹ * q).leadingCoeff = c⁻¹ by
    simp [hlc, mul_inv_cancel₀ hc.ne_zero]
  simp [hq]

@[simp]
lemma denom_neg (x : k⟮X⟯) : (-x).denom = x.denom := by
  have heq : -x = .mk (-x.num) x.denom := by simp [neg_div]
  rw [heq, ← x.num_div_denom, ← mk_eq_div, denom_mk x.isCoprime_num_denom x.monic_denom,
    denom_mk (IsCoprime.neg_left (by simp [x.isCoprime_num_denom])) x.monic_denom]

@[simp]
lemma num_neg (x : k⟮X⟯) : (-x).num = -x.num := by
  have := num_denom_neg x
  simpa only [denom_neg, mul_eq_mul_right_iff, x.denom_ne_zero, or_false]

end RatFunc

section Polynomial

-- TODO: this section seems unused (?)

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
