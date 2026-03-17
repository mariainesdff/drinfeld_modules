import Mathlib.Algebra.SkewMonoidAlgebra.Basic
namespace SkewMonoidAlgebra

-- In #36737

variable {R M : Type*} [Semiring R]

-- This is coeff_single_apply
theorem coeff_apply {a a' : M} {b : R} [Decidable (a = a')] :
    (single a b).coeff a' = if a = a' then b else 0 :=
  Finsupp.single_apply

-- This is coeff_mul
lemma mul_apply [Mul M] [SMul M R] [DecidableEq M] (x y : SkewMonoidAlgebra R M) (m : M) :
    (x * y).coeff m =
      x.sum fun m₁ r₁ ↦ y.sum fun m₂ r₂ ↦ if m₁ * m₂ = m then r₁ * (m₁ • r₂) else 0 := by
  rw [mul_def, coeff, toFinsupp_apply, coeff_sum]; congr; ext
  simp only [coeff_sum]; congr; ext
  apply coeff_single_apply

-- This is coeff_mul_antidiagonal_of_finset, but the lemma needs to be generalized in Mathlib.
-- I opened #36737 to correct the generality
open Finset in
lemma mul_apply_antidiagonal [Mul M] [SMulZeroClass M R]
    (x y : SkewMonoidAlgebra R M) (m : M) (s : Finset (M × M))
    (hs : ∀ {p : M × M}, p ∈ s ↔ p.1 * p.2 = m) :
    (x * y).coeff m = ∑ p ∈ s, x.coeff p.1 * (p.1 • y.coeff p.2) := by
  classical
  let F (p : M × M) : R := if p.1 * p.2 = m then x.coeff p.1 * (p.1 • y.coeff p.2) else 0
  calc
    (x * y).coeff m = ∑ m₁ ∈ x.support, ∑ m₂ ∈ y.support, F (m₁, m₂) := mul_apply ..
    _ = ∑ p ∈ x.support ×ˢ y.support with p.1 * p.2 = m,
        x.coeff p.1 * (p.1 • y.coeff p.2) := by
      rw [Finset.sum_filter, Finset.sum_product]
    _ = ∑ p ∈ s with p.1 ∈ x.support ∧ p.2 ∈ y.support,
        x.coeff p.1 * (p.1 • y.coeff p.2) := by
      congr! 1; ext; simp only [mem_filter, mem_product, hs, and_comm]
    _ = ∑ p ∈ s, x.coeff p.1 * (p.1 • y.coeff p.2) :=
      sum_subset (filter_subset _ _) fun p hps hp => by
        simp only [mem_filter, mem_support_iff, not_and, Classical.not_not] at hp ⊢
        by_cases h1 : x.coeff p.1 = 0
        · rw [h1, zero_mul]
        · simp [hp hps h1]

end SkewMonoidAlgebra
