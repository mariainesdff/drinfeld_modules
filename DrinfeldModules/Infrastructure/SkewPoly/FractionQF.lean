/-
Copyright (c) 2026 María Inés de Frutos-Fernández, Xavier Généreux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: María Inés de Frutos-Fernández, Xavier Généreux
-/
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The fraction-clearing lemma kit for the skew polynomial tactics

Over a fraction-field coefficient ring, the coefficient identities emitted by `skew_poly`
involve divisions.  Rather than reasoning about `N / D` directly (junk values, conditional
lemmas), the tactic represents each coefficient expression `e` as a triple
`(N, D, pf : e * D = N)`. Rewrite conditionnal on nonzeroness only appears in `qf_div`, `qf_inv`,
as well as in `qf_cancel`.

The parser applying these lemmas lives in `DrinfeldModules.Infrastructure.SkewPoly.SkewNF`.
-/

namespace SkewNF

variable {K : Type*} [Field K] {e e₁ e₂ a b N N₁ N₂ D D₁ D₂ : K}

theorem qf_atom (e : K) : e * 1 = e := mul_one e

theorem qf_add (h₁ : e₁ * D₁ = N₁) (h₂ : e₂ * D₂ = N₂) :
    (e₁ + e₂) * (D₁ * D₂) = N₁ * D₂ + N₂ * D₁ := by
  linear_combination D₂ * h₁ + D₁ * h₂

theorem qf_sub (h₁ : e₁ * D₁ = N₁) (h₂ : e₂ * D₂ = N₂) :
    (e₁ - e₂) * (D₁ * D₂) = N₁ * D₂ - N₂ * D₁ := by
  linear_combination D₂ * h₁ - D₁ * h₂

theorem qf_neg (h : e * D = N) : (-e) * D = -N := by linear_combination -h

theorem qf_mul (h₁ : e₁ * D₁ = N₁) (h₂ : e₂ * D₂ = N₂) :
    (e₁ * e₂) * (D₁ * D₂) = N₁ * N₂ := by
  linear_combination e₂ * D₂ * h₁ + N₁ * h₂

theorem qf_pow (h : e * D = N) (n : ℕ) : e ^ n * D ^ n = N ^ n := by
  rw [← mul_pow, h]

theorem qf_div (h₁ : a * D₁ = N₁) (h₂ : b * D₂ = N₂) (hb : b ≠ 0) :
    (a / b) * (D₁ * N₂) = N₁ * D₂ := by
  rw [← h₁, ← h₂]
  field_simp

theorem qf_inv (h : b * D = N) (hb : b ≠ 0) : b⁻¹ * N = D := by
  rw [← h]
  exact inv_mul_cancel_left₀ hb D

theorem qf_cancel (h₁ : e₁ * D₁ = N₁) (h₂ : e₂ * D₂ = N₂)
    (hD₁ : D₁ ≠ 0) (hD₂ : D₂ ≠ 0) (key : N₁ * D₂ = N₂ * D₁) : e₁ = e₂ :=
  mul_right_cancel₀ (mul_ne_zero hD₁ hD₂)
    (by linear_combination D₂ * h₁ - D₁ * h₂ + key)

theorem qf_eq_zero (h : e * D = N) (hD : D ≠ 0) (key : N = 0) : e = 0 := by
  rcases mul_eq_zero.mp (key ▸ h) with h' | h'
  · exact h'
  · exact absurd h' hD

/-! ### Denominator-meet variants

Full cross-multiplication can inflate denominators (`D₁ * D₂` at every merge).
The following rewrite lemmas try keep the denominator small when possible. -/

/-- Bridge a bare denominator to power form, for the `d ^ a`-shaped lemmas below. -/
theorem qf_pow_one {d : K} (h : e * d = N) : e * d ^ 1 = N := by rwa [pow_one]

theorem qf_add_same (h₁ : e₁ * D = N₁) (h₂ : e₂ * D = N₂) :
    (e₁ + e₂) * D = N₁ + N₂ := by
  linear_combination h₁ + h₂

theorem qf_sub_same (h₁ : e₁ * D = N₁) (h₂ : e₂ * D = N₂) :
    (e₁ - e₂) * D = N₁ - N₂ := by
  linear_combination h₁ - h₂

theorem qf_add_pow_right {d : K} {a c : ℕ} (h₁ : e₁ * d ^ a = N₁)
    (h₂ : e₂ * d ^ (a + c) = N₂) :
    (e₁ + e₂) * d ^ (a + c) = N₁ * d ^ c + N₂ := by
  rw [pow_add] at h₂ ⊢
  linear_combination d ^ c * h₁ + h₂

theorem qf_add_pow_left {d : K} {a c : ℕ} (h₁ : e₁ * d ^ (a + c) = N₁)
    (h₂ : e₂ * d ^ a = N₂) :
    (e₁ + e₂) * d ^ (a + c) = N₁ + N₂ * d ^ c := by
  rw [pow_add] at h₁ ⊢
  linear_combination h₁ + d ^ c * h₂

theorem qf_sub_pow_right {d : K} {a c : ℕ} (h₁ : e₁ * d ^ a = N₁)
    (h₂ : e₂ * d ^ (a + c) = N₂) :
    (e₁ - e₂) * d ^ (a + c) = N₁ * d ^ c - N₂ := by
  rw [pow_add] at h₂ ⊢
  linear_combination d ^ c * h₁ - h₂

theorem qf_sub_pow_left {d : K} {a c : ℕ} (h₁ : e₁ * d ^ (a + c) = N₁)
    (h₂ : e₂ * d ^ a = N₂) :
    (e₁ - e₂) * d ^ (a + c) = N₁ - N₂ * d ^ c := by
  rw [pow_add] at h₁ ⊢
  linear_combination h₁ - d ^ c * h₂

theorem qf_add_free_left (e₁ : K) (h₂ : e₂ * D = N₂) :
    (e₁ + e₂) * D = e₁ * D + N₂ := by
  linear_combination h₂

theorem qf_add_free_right (h₁ : e₁ * D = N₁) (e₂ : K) :
    (e₁ + e₂) * D = N₁ + e₂ * D := by
  linear_combination h₁

theorem qf_sub_free_left (e₁ : K) (h₂ : e₂ * D = N₂) :
    (e₁ - e₂) * D = e₁ * D - N₂ := by
  linear_combination -h₂

theorem qf_sub_free_right (h₁ : e₁ * D = N₁) (e₂ : K) :
    (e₁ - e₂) * D = N₁ - e₂ * D := by
  linear_combination h₁

theorem qf_mul_free_left (e₁ : K) (h₂ : e₂ * D = N₂) :
    (e₁ * e₂) * D = e₁ * N₂ := by
  linear_combination e₁ * h₂

theorem qf_mul_free_right (h₁ : e₁ * D = N₁) (e₂ : K) :
    (e₁ * e₂) * D = N₁ * e₂ := by
  linear_combination e₂ * h₁

theorem qf_mul_pow {d : K} {a b : ℕ} (h₁ : e₁ * d ^ a = N₁) (h₂ : e₂ * d ^ b = N₂) :
    (e₁ * e₂) * d ^ (a + b) = N₁ * N₂ := by
  rw [pow_add]
  linear_combination e₂ * d ^ b * h₁ + N₁ * h₂

theorem qf_pow_pow {d : K} {a : ℕ} (h : e * d ^ a = N) (n : ℕ) :
    e ^ n * d ^ (a * n) = N ^ n := by
  rw [pow_mul, ← mul_pow, h]

theorem qf_div_atoms (a : K) {b : K} (hb : b ≠ 0) : (a / b) * b = a :=
  div_mul_cancel₀ a hb

theorem qf_div_free (h₁ : e₁ * D₁ = N₁) {b : K} (hb : b ≠ 0) :
    (e₁ / b) * (D₁ * b) = N₁ := by
  rw [← h₁]
  field_simp

theorem qf_div_pow {d : K} {a : ℕ} (h₁ : e₁ * d ^ a = N₁) (hd : d ≠ 0) :
    (e₁ / d) * d ^ (a + 1) = N₁ := by
  rw [← h₁, pow_succ]
  field_simp

theorem qf_cancel_same (h₁ : e₁ * D = N₁) (h₂ : e₂ * D = N₂) (hD : D ≠ 0)
    (key : N₁ = N₂) : e₁ = e₂ :=
  mul_right_cancel₀ hD (by rw [h₁, h₂, key])

theorem qf_cancel_pow_right {d : K} {a c : ℕ} (h₁ : e₁ * d ^ a = N₁)
    (h₂ : e₂ * d ^ (a + c) = N₂) (hd : d ≠ 0) (key : N₁ * d ^ c = N₂) : e₁ = e₂ :=
  qf_cancel h₁ h₂ (pow_ne_zero a hd) (pow_ne_zero (a + c) hd)
    (by rw [pow_add]; linear_combination d ^ a * key)

theorem qf_cancel_pow_left {d : K} {a c : ℕ} (h₁ : e₁ * d ^ (a + c) = N₁)
    (h₂ : e₂ * d ^ a = N₂) (hd : d ≠ 0) (key : N₁ = N₂ * d ^ c) : e₁ = e₂ :=
  qf_cancel h₁ h₂ (pow_ne_zero (a + c) hd) (pow_ne_zero a hd)
    (by rw [pow_add]; linear_combination d ^ a * key)

end SkewNF
