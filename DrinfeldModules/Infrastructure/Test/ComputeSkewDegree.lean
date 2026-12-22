/-
Copyright (c) 2026 María Inés de Frutos-Fernández, Xavier Généreux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: María Inés de Frutos-Fernández, Xavier Généreux
-/
import DrinfeldModules.Infrastructure.ComputeSkewDegree

/-! # Tests for the `compute_skew_degree` tactic -/

open SkewPolynomial

variable (R : Type*) [CommSemiring R]

/- ## `natDegree` inequality -/

example [Nontrivial R] {r : R} : (C r).natDegree < 1 := by
  compute_skew_degree
  simp

example [Nontrivial R] {r : R} : (C r).natDegree < 1 := by
  compute_skew_degree!

example [Nontrivial R] : (X (R := R)).natDegree ≤ 1 := by
  compute_skew_degree

example [Nontrivial R] : (X (R := R)).natDegree = 1 := by compute_skew_degree!

example [MulSemiringAction (Multiplicative ℕ) R] [Nontrivial R] [CharZero R] :
    (3 * ((X (R := R)) ^ 2)).natDegree < 5 := by
  compute_skew_degree
  simp

example [MulSemiringAction (Multiplicative ℕ) R] [Nontrivial R] [CharZero R] :
    (3 * ((X (R := R)) ^ 2)).natDegree < 5 := by
  compute_skew_degree!

/- ## `natDegree` equality -/

example [Nontrivial R] {r : R} (hr : r ≠ 0) : (C r).natDegree = 0 := by
  compute_skew_degree
  exact hr

example [Nontrivial R] {r : R} (hr : r ≠ 0) : (C r).natDegree = 0 := by
  compute_skew_degree!

example [Nontrivial R] : (X (R := R)).natDegree = 1 := by
  compute_skew_degree
  exact one_ne_zero

example [Nontrivial R] : (X (R := R)).natDegree = 1 := by compute_skew_degree!

example [MulSemiringAction (Multiplicative ℕ) R] [Nontrivial R] [CharZero R] :
    (3 * ((X (R := R)) ^ 2)).natDegree = 2 := by
  compute_skew_degree
  simp

example [MulSemiringAction (Multiplicative ℕ) R] [Nontrivial R] [CharZero R] :
    (3 * ((X (R := R)) ^ 2)).natDegree = 2 := by
  compute_skew_degree!

example [MulSemiringAction (Multiplicative ℕ) R] [Nontrivial R] [CharZero R] :
    ((X (R := R)) ^ 2 * X^ 2).natDegree = 4 := by
  compute_skew_degree!
  all_goals
  · have : X (R := R) ^ 2 * X ^ 2 = X ^ 4 := by grind
    simp [this]

/- ## `degree` inequality -/

example [Nontrivial R] {r : R} : (C r).degree ≤ 2 := by
  compute_skew_degree
  simp

example [Nontrivial R] {r : R} : (C r).degree ≤ 2 := by
  compute_skew_degree!

example [Nontrivial R] : (X (R := R)).degree < 3 := by
  compute_skew_degree
  simp

example [Nontrivial R] : (X (R := R)).degree < 3 := by compute_skew_degree!

example [MulSemiringAction (Multiplicative ℕ) R] [Nontrivial R] [CharZero R] :
    (3 * ((X (R := R)) ^ 2)).degree ≤ 2 := by
  have : degree (3 : SkewPolynomial R) = 0 := by compute_skew_degree!
  compute_skew_degree!
  aesop

/- ## `degree` equality -/

example [Nontrivial R] {r : R} (hr : r ≠ 0) : (C r).degree = 0 := by
  compute_skew_degree
  exact hr

example [Nontrivial R] {r : R} (hr : r ≠ 0) : (C r).degree = 0 := by
  compute_skew_degree!

example [Nontrivial R] : (X (R := R)).degree = 1 := by
  compute_skew_degree
  exact one_ne_zero

example [Nontrivial R] : (X (R := R)).degree = 1 := by compute_skew_degree!

example [MulSemiringAction (Multiplicative ℕ) R] [Nontrivial R] [CharZero R] :
    (3 * ((X (R := R)) ^ 2)).degree = 2 := by
  have : degree (3 : SkewPolynomial R) = 0 := by compute_skew_degree!
  compute_skew_degree!
  aesop

/- ## `coeff` equality -/

example (r : R) : (C r).coeff 0 = r := by
  compute_skew_degree

example : (X (R := R)).coeff 1 = 1 := by
  compute_skew_degree

example [MulSemiringAction (Multiplicative ℕ) R] :
    (2 * (X (R := R)) ^ 4 + (C 2) * X).coeff 4 = 2 := by
  compute_skew_degree

-- Works less well when the coefficients are on the right.
example [MulSemiringAction (Multiplicative ℕ) R] :
    (2 * (X (R := R)) ^ 4 + X * (C 3)).coeff 4 = 2 := by
  compute_skew_degree
  aesop (add norm coeff_X_of_ne_one)

/-! # Tests for the `skew_monicity` tactic -/

example : Monic (1 : SkewPolynomial R) := by
  monicity

example : Monic (X (R := R)) := by
  monicity

example [MulSemiringAction (Multiplicative ℕ) R] : Monic (X (R := R) ^ 3) := by
  monicity

example [MulSemiringAction (Multiplicative ℕ) R] [CharZero R] :
    Monic (X (R := R) ^ 3 + C 5 * X) := by
  monicity

-- Works less well when the coefficients are on the right.
example [MulSemiringAction (Multiplicative ℕ) R] [CharZero R] :
    Monic (X (R := R) ^ 3 + 5 • X) := by
  monicity!
  aesop (add norm coeff_X_of_ne_one)
