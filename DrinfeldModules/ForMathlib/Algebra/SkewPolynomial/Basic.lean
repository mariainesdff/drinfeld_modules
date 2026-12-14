/-
Copyright (c) 2026 María Inés de Frutos-Fernández, Xavier Généreux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: María Inés de Frutos-Fernández, Xavier Généreux
-/
import Mathlib.Algebra.SkewPolynomial.Basic

/-! # Univariate skew polynomials -/

namespace SkewPolynomial

variable {R : Type*} [Semiring R] {a : R} [MulSemiringAction (Multiplicative ℕ) R]

lemma C_mul_X_pow (n : ℕ) : C (φ^[n] a) * X ^ n = X ^ n * (C a) := by
  simp [X_pow_eq_monomial, C_mul_monomial, monomial_mul_C]

lemma C_mul_X : C (φ a) * X = X * (C a) := by
  rw [← pow_one X, ← C_mul_X_pow, Function.iterate_one]

end SkewPolynomial
