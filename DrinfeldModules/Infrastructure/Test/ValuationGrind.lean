/-
Copyright (c) 2026 María Inés de Frutos-Fernández, Xavier Généreux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: María Inés de Frutos-Fernández, Xavier Généreux
-/
import DrinfeldModules.Infrastructure.ValuationGrind

/-! # Tests for the `grind` valuation rule set -/

open WithZero

example (a b : ℤ) : exp a * exp b = exp (a + b) := by grind
example (a b : ℤ) : exp a / exp b = exp (a - b) := by grind
example (a : ℤ) : (exp a)⁻¹ = exp (-a) := by grind
example (a : ℤ) (n : ℕ) : exp a ^ n = exp (n * a) := by grind
example (a : ℤ) : exp a * exp (-a) = 1 := by grind
example (a b c : ℤ) : exp a * exp b ≤ exp c ↔ a + b ≤ c := by grind
example (a b c : ℤ) : exp a * exp b / exp c = exp (a + b - c) := by grind
example (a : ℤ) (h : exp a ≤ 1) : a ≤ 0 := by grind
example (a b : ℤ) (h : exp (2 * a) = exp (2 * b + 1)) : False := by grind
example (n : ℕ) : exp (n : ℤ) * exp (-1 : ℤ) ^ n = 1 := by grind

variable {K : Type*} [Field K] {x y : K} (v : Valuation K ℤᵐ⁰)

example (n : ℕ) (h : v x = exp 1) : v (x ^ n) = exp (n : ℤ) := by grind
example (h : v x = exp 2) (h' : v y = exp (-3)) : v (x * y) = exp (-1) := by grind
example (h : v x = exp 2) : v x⁻¹ = exp (-2) := by grind
example (h : v x = exp 2) (h' : v y = exp (-3)) : v (x / y) = exp 5 := by grind
example (h : v x = 0) : x = 0 := by grind
example (h : v x ≤ exp 1) (h' : v y ≤ exp 1) : v (x + y) ≤ exp 1 := by grind
example (h : v x = exp 1) (h' : v y = exp 2) : v (x + y) = exp 2 := by grind
example (h : v x = exp 1) (h' : v y = exp 2) : v (x - y) = exp 2 := by grind
example (h : x + y = 0) : v x = v y := by have := v x; grind
