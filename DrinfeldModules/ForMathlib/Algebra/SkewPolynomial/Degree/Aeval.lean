/-
Copyright (c) 2026 María Inés de Frutos-Fernández, Xavier Généreux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: María Inés de Frutos-Fernández, Xavier Généreux
-/
import DrinfeldModules.ForMathlib.Algebra.SkewPolynomial.AlgebraMap
import DrinfeldModules.ForMathlib.Algebra.SkewPolynomial.Degree.Domain
import Mathlib.Algebra.Polynomial.AlgebraMap

/-!

# Evaluating polynomials with skew polynomials

This case is important for drinfeld modules with `A = k[T]`. Indeed, from [Papikian, Remark 3.2.4]
we find that, for `a : k[T]`, `ϕₐ = ∑ aᵢ(ϕ_T)ⁱ`.
This means that a drinfeld module over `k[T]` can be defined from
`ϕ_T = γ(T) + g₁τ + ... + gᵣτʳ : SkewPolynomial R` by `ϕₐ = aeval ϕ_T a`.

#References

* M. Papikian (2023), *Drinfeld Modules*.
-/

noncomputable section

namespace SkewPolynomial

section Semiring

variable {R A : Type*} [CommSemiring R] [Semiring A] [MulSemiringAction (Multiplicative ℕ) A]
  [Algebra R A] [SMulCommClass (Multiplicative ℕ) R A]

/-- The skew analogue of `Polynomial.natDegree_comp_le`. -/
theorem natDegree_aeval_le (T : SkewPolynomial A) (f : Polynomial R) :
    (Polynomial.aeval T f).natDegree ≤ f.natDegree * T.natDegree := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  refine natDegree_sum_le_of_forall_le _ _ fun e he ↦ ?_
  grw [natDegree_mul_le, natDegree_pow_le, Polynomial.le_natDegree_of_mem_supp e he]
  simp

end Semiring

section NoZeroDivisors

variable {R A : Type*} [CommSemiring R] [Ring A] [NoZeroDivisors A]
  [MulSemiringAction (Multiplicative ℕ) A] [InjectiveSMul (Multiplicative ℕ) A]
  [Algebra R A] [SMulCommClass (Multiplicative ℕ) R A]
  {T : SkewPolynomial A} {f : Polynomial R}

/-- The skew analogue of `Polynomial.coeff_comp_degree_mul_degree`. -/
theorem coeff_aeval_degree_mul_degree (hT : T.natDegree ≠ 0) :
    (Polynomial.aeval T f).coeff (f.natDegree * T.natDegree) =
      algebraMap R A f.leadingCoeff * (T ^ f.natDegree).leadingCoeff := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def, finset_sum_coeff]
  refine Eq.trans (Finset.sum_eq_single f.natDegree ?h₀ ?h₁) ?h₂
  case h₂ =>
    rw [algebraMap_apply, coeff_C_mul, ← natDegree_pow T f.natDegree, coeff_natDegree,
      Polynomial.coeff_natDegree]
  case h₀ =>
    intro e he hne
    refine coeff_eq_zero_of_natDegree_lt ?_
    grw [natDegree_mul_le]
    simp only [algebraMap_apply, natDegree_C, zero_add, natDegree_pow]
    gcongr
    grind [→ Polynomial.le_natDegree_of_mem_supp]
  case h₁ =>
    simp +contextual

variable (T f) in
/-- Substituting a skew polynomial `T` into a (commutative) polynomial `f` multiplies degrees:
the skew analogue of `Polynomial.natDegree_comp`. -/
@[simp]
theorem natDegree_aeval [FaithfulSMul R A] :
    (Polynomial.aeval T f).natDegree = f.natDegree * T.natDegree := by
  rcases eq_or_ne T.natDegree 0 with hT0 | hT0
  · rw [hT0, mul_zero]
    exact Nat.le_zero.mp (by simpa [hT0] using natDegree_aeval_le T f)
  · rcases eq_or_ne f 0 with rfl | hf
    · simp
    · have hT : T ≠ 0 := fun h ↦ hT0 (by simp [h])
      refine natDegree_eq_of_le_of_coeff_ne_zero (natDegree_aeval_le T f) ?_
      rw [coeff_aeval_degree_mul_degree hT0]
      exact mul_ne_zero ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective R A)).mpr
        (Polynomial.leadingCoeff_ne_zero.mpr hf))
        (leadingCoeff_ne_zero.mpr (pow_ne_zero _ hT))

end NoZeroDivisors

end SkewPolynomial
