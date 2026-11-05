/-
Copyright (c) 2026 María Inés de Frutos-Fernández, Xavier Généreux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: María Inés de Frutos-Fernández, Xavier Généreux
-/
import DrinfeldModules.Infrastructure.SkewPoly.SkewNF
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic

/-! # Tests for the skew polynomial tactics -/

open SkewPolynomial

instance : RingFrobData (ZMod 2) 2 1 := ⟨⟩
instance : RingFrobData (ZMod 3) 3 1 := ⟨⟩

-- For the `Algebra (ZMod 2) (SkewPolynomial (ZMod 2))` instance.
instance : Fact (Nat.card (ZMod 2) = 2 ^ 1) := ⟨by simp⟩

/-! ## Twist commutation -/

example (a : ZMod 2) : X * C a = C (a ^ 2) * X := by skew_poly

example (a : ZMod 2) (n : ℕ) : X ^ n * C a = C (a ^ 2 ^ n) * X ^ n := by skew_poly

example : Commute ((X : SkewPolynomial (ZMod 2)) ^ 2) X := by skew_poly

/-! ## Products, powers, scalars, `skew_coeffs` -/

example (a : ZMod 2) : (X + C a) ^ 2 = X ^ 2 + (a ^ 2 + a) • X + C (a ^ 2) := by
  skew_coeffs <;> ring

example (a : ZMod 2) : (X + C a) ^ 4 * (X + C a) ^ 4 = (X + C a) ^ 8 := by skew_poly

example (a : ZMod 2) (n : ℕ) : (monomial n) a = C a * X ^ n := by skew_poly

example (a : ZMod 2) : (a • (X : SkewPolynomial (ZMod 2))) * X = a • X ^ 2 := by skew_poly

example (a : ZMod 2) : X * monomial 2 a = C (a ^ 2) * X ^ 3 := by skew_poly

-- `algebraMap` is parsed to the constant `algebraMap (ZMod 2) (ZMod 2) a`, which `simp` collapses
example (a : ZMod 2) : X * algebraMap (ZMod 2) (SkewPolynomial (ZMod 2)) a = C (a ^ 2) * X := by
  skew_poly (disch := simp)

/-! ## Negation and subtraction in odd characteristic -/

example (a : ZMod 3) : (X - C a) * (X + C a) = X ^ 2 + C (a ^ 3 - a) * X - C (a ^ 2) := by
  skew_poly

example (a : ZMod 3) : -(X * C a) = C (-a ^ 3) * X := by skew_poly

/-! ## Degree-named coefficient goals

`skew_coeffs` tags each goal with the τ-degree whose coefficients it equates, so cases can
be selected by name — here in a deliberately permuted order. -/

example (a b c d : ZMod 2) :
    (C a * X + C b) * (C c * X + C d)
      = C (c ^ 2 * a) * X ^ 2 + C (b * c + d ^ 2 * a) * X + C (d * b) := by
  skew_coeffs
  case deg_1 => ring
  case deg_0 => ring
  case deg_2 => ring

-- symbolic degrees name their goal after the degree expression
example (a : ZMod 2) (n : ℕ) : C a * X ^ n - C a * X ^ n = 0 := by
  skew_coeffs
  case deg_n => ring

-- deferred `≠ 0` obligations are named after the denominator atom
/--
error: unsolved goals
case ne_zero_b
a b : ZMod 2
⊢ b ≠ 0
-/
#guard_msgs in
example (a b : ZMod 2) : X * C (a / b) = C (a ^ 2 / b ^ 2) * X := by skew_coeffs

/-! ## Symbolic degrees and zero-padding -/

example (a : ZMod 2) (n : ℕ) : C a * X ^ n = C a * X ^ n := by skew_poly

-- degrees are interned up to defeq, with `Nat.add_comm`-family bridging
example (a : ZMod 2) (n : ℕ) : C a * X ^ (n + 1 + 1) = C a * X ^ (n + 2) := by skew_poly

example (a : ZMod 2) (n : ℕ) : C a * X ^ n - C a * X ^ n = 0 := by skew_poly

/-! ## Fraction-field coefficients -/

example (a b : ZMod 2) (hb : b ≠ 0) : X * C (a / b) = C (a ^ 2 / b ^ 2) * X := by skew_poly

example (a b : ZMod 2) (hb : b ≠ 0) : C (a / b) * C (a / b) = C (a ^ 2 / b ^ 2) := by
  skew_poly

/-! ## Normal form: goal position and `at h` -/

example (a : ZMod 2) : (X + C a) * (X + C a) = (X + C a) ^ 2 := by skew_poly_nf

set_option linter.unusedVariables false in
example (a : ZMod 2) (h : (X + C a) ^ 2 = 0) : True := by
  skew_poly_nf at h
  guard_hyp h : C (a * a) + C (a + a ^ 2) * X + X ^ 2 = 0
  trivial

set_option linter.unusedVariables false in
example (a : ZMod 2) (h : (X + C a) * X = 0) (h' : X * (X + C a) = 0) : True := by
  skew_poly_nf at *
  guard_hyp h : C a * X + X ^ 2 = 0
  guard_hyp h' : C (a ^ 2) * X + X ^ 2 = 0
  trivial

/-! ## The `disch :=` slot and relation parameters -/

example (a : ZMod 2) : (X + C a) ^ 2 = X ^ 2 + (a ^ 2 + a) • X + C (a ^ 2) := by
  skew_poly (disch := ring)

example (a : ZMod 2) : X * C a = C a * X := by skew_poly [ZMod.pow_card]

example (a : ZMod 2) : (X + C a) ^ 4 * (X + C a) ^ 4 = (X + C a) ^ 8 := by
  skew_poly (ringSteps := 2000)

/-! ## Failure messages -/

/--
error: skew tactic: unsupported subterm
  p
-/
#guard_msgs in
example (p : SkewPolynomial (ZMod 2)) : p = p := by skew_poly

/--
error: skew tactic: symbolic exponents are only supported on `X`; in
  (X + C a) ^ n
-/
#guard_msgs in
example (a : ZMod 2) (n : ℕ) : (X + C a) ^ n = (X + C a) ^ n := by skew_poly

set_option linter.style.longLine false in
/--
error: skew_poly: `grind` could not discharge the `deg_1` coefficient identity — neither as written nor after unfolding []:
  a ^ 2 = a
Run `skew_coeffs` to inspect all coefficient goals, pass missing relations (`skew_poly [rel₁, …]`), raise the solver budget (`skew_poly (ringSteps := …)`), or plug in a custom discharger (`skew_poly (disch := tac)`).
An unprovable `c = 0` goal can also mean the degree structures of the two sides do not align (an unmatched `X ^ n` term).
-/
#guard_msgs in
example (a : ZMod 2) : X * C a = C a * X := by skew_poly
