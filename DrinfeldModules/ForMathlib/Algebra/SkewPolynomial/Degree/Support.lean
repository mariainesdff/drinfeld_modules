/-
Copyright (c) 2025 María Inés de Frutos-Fernández, Xavier Généreux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: María Inés de Frutos-Fernández, Xavier Généreux
-/
import Mathlib.Algebra.SkewMonoidAlgebra.Support
import DrinfeldModules.ForMathlib.Algebra.SkewPolynomial.Degree.Operations

/-!
# Degree and support of univariate polynomials

TODO: rewrite

## Main results
* `Polynomial.as_sum_support`: write `p : SkewPolynomial R` as a sum over its support
* `Polynomial.as_sum_range`: write `p : SkewPolynomial R` as a sum over `{0, ..., natDegree p}`
* `Polynomial.natDegree_mem_support_of_nonzero`: `natDegree p ∈ support p` if `p ≠ 0`
-/

noncomputable section

open Finsupp Finset

open SkewPolynomial

namespace SkewPolynomial

universe u v

variable {R : Type u} {S : Type v} {a b c d : R} {n m : ℕ}

section Semiring

variable [Semiring R] {p q r : SkewPolynomial R}

/- theorem supDegree_eq_natDegree (p : SkewPolynomial R) :
    p.toFinsupp.supDegree id = p.natDegree := by
  obtain rfl | h := eq_or_ne p 0
  · simp
  apply WithBot.coe_injective
  rw [← AddMonoidAlgebra.supDegree_withBot_some_comp, Function.comp_id, supDegree_eq_degree,
    degree_eq_natDegree h, Nat.cast_withBot]
  rwa [support_toFinsupp, nonempty_iff_ne_empty, Ne, support_eq_empty] -/

theorem le_natDegree_of_mem_supp (a : ℕ) : a ∈ p.support → a ≤ natDegree p :=
  le_natDegree_of_ne_zero ∘ mem_support_iff.mp

theorem supp_subset_range (h : natDegree p < m) : p.support ⊆ Finset.range m := fun _n hn =>
  mem_range.2 <| (le_natDegree_of_mem_supp _ hn).trans_lt h

theorem supp_subset_range_natDegree_succ : p.support ⊆ Finset.range (natDegree p + 1) :=
  supp_subset_range (Nat.lt_succ_self _)

theorem as_sum_support (p : SkewPolynomial R) : p = ∑ i ∈ p.support, monomial i (p.coeff i) := by
  nth_rw 1 [← sum_monomial_eq p, sum_def]

theorem as_sum_support_C_mul_X_pow [MulSemiringAction (Multiplicative ℕ) R] (p : SkewPolynomial R) :
    p = ∑ i ∈ p.support, C (p.coeff i) * X ^ i :=
  _root_.trans p.as_sum_support <| by simp only [C_mul_X_pow_eq_monomial]

/-- We can reexpress a sum over `p.support` as a sum over `range n`,
for any `n` satisfying `p.natDegree < n`.
-/
theorem sum_over_range' [AddCommMonoid S] (p : SkewPolynomial R) {f : ℕ → R → S}
    (h : ∀ n, f n 0 = 0) (n : ℕ) (hn : p.natDegree < n) :
    p.sum f = ∑ a ∈ range n, f a (coeff p a) := by
  rw [sum_def]
  exact Finset.sum_subset (supp_subset_range hn) (by aesop)

/-- We can reexpress a sum over `p.support` as a sum over `range (p.natDegree + 1)`.
-/
theorem sum_over_range [AddCommMonoid S] (p : SkewPolynomial R) {f : ℕ → R → S}
    (h : ∀ n, f n 0 = 0) : p.sum f = ∑ a ∈ range (p.natDegree + 1), f a (coeff p a) :=
  sum_over_range' p h (p.natDegree + 1) (lt_add_one _)

-- TODO this is essentially a duplicate of `sum_over_range`, and should be removed.
theorem sum_fin [AddCommMonoid S] (f : ℕ → R → S) (hf : ∀ i, f i 0 = 0) {n : ℕ}
    {p : SkewPolynomial R} (hn : p.degree < n) : (∑ i : Fin n, f i (p.coeff i)) = p.sum f := by
  by_cases hp : p = 0
  · rw [hp, sum_zero_index, Finset.sum_eq_zero]
    intro i _
    exact hf i
  rw [sum_over_range' _ hf n ((natDegree_lt_iff_degree_lt hp).mpr hn),
    Fin.sum_univ_eq_sum_range fun i => f i (p.coeff i)]

theorem as_sum_range' (p : SkewPolynomial R) (n : ℕ) (hn : p.natDegree < n) :
    p = ∑ i ∈ range n, monomial i (coeff p i) :=
  sorry
  -- p.sum_monomial_eq.symm.trans <| p.sum_over_range' monomial_zero_right _ hn

theorem as_sum_range (p : SkewPolynomial R) :
    p = ∑ i ∈ range (p.natDegree + 1), monomial i (coeff p i) :=
  p.as_sum_range' _ (lt_add_one _)

theorem as_sum_range_C_mul_X_pow' [MulSemiringAction (Multiplicative ℕ) R] (p : SkewPolynomial R)
    {n : ℕ} (hn : p.natDegree < n) : p = ∑ i ∈ range n, C (coeff p i) * X ^ i :=
  (p.as_sum_range' _ hn).trans <| by simp only [C_mul_X_pow_eq_monomial]

theorem as_sum_range_C_mul_X_pow [MulSemiringAction (Multiplicative ℕ) R] (p : SkewPolynomial R) :
    p = ∑ i ∈ range (p.natDegree + 1), C (coeff p i) * X ^ i :=
  p.as_sum_range_C_mul_X_pow' (lt_add_one _)

theorem mem_support_C_mul_X_pow [MulSemiringAction (Multiplicative ℕ) R] {n a : ℕ} {c : R}
    (h : a ∈ support (C c * X ^ n)) : a = n :=
  sorry
  -- mem_singleton.1 <| support_C_mul_X_pow' n c h

theorem card_support_C_mul_X_pow_le_one [MulSemiringAction (Multiplicative ℕ) R] {c : R} {n : ℕ} :
    #(support (C c * X ^ n)) ≤ 1 := by
  sorry
  -- rw [← card_singleton n]
  -- apply card_le_card (support_C_mul_X_pow' n c)

theorem card_supp_le_succ_natDegree (p : SkewPolynomial R) : #p.support ≤ p.natDegree + 1 := by
  rw [← Finset.card_range (p.natDegree + 1)]
  exact Finset.card_le_card supp_subset_range_natDegree_succ

theorem le_degree_of_mem_supp (a : ℕ) : a ∈ p.support → ↑a ≤ degree p :=
  le_degree_of_ne_zero ∘ mem_support_iff.mp

-- Note : There exists `Polynomial.nonempty_support_iff` and `Polynomial.support_nonempty`
-- (Duplicate thms)
theorem nonempty_support_iff : p.support.Nonempty ↔ p ≠ 0 := by
  rw [Ne, nonempty_iff_ne_empty, Ne, ← support_eq_empty]

end Semiring

section Semiring

variable [Semiring R] {p q : SkewPolynomial R} {ι : Type*}

theorem natDegree_mem_support_of_nonzero (H : p ≠ 0) : p.natDegree ∈ p.support := by
  rw [mem_support_iff]
  exact (not_congr leadingCoeff_eq_zero).mpr H

theorem natDegree_eq_support_max' (h : p ≠ 0) :
    p.natDegree = p.support.max' (nonempty_support_iff.mpr h) :=
  (le_max' _ _ <| natDegree_mem_support_of_nonzero h).antisymm <|
    max'_le _ _ _ le_natDegree_of_mem_supp

end Semiring

end SkewPolynomial
