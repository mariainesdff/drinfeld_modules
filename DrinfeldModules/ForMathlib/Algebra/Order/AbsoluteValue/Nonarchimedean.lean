/-
Copyright (c) 2026 María Inés de Frutos-Fernández, Xavier Généreux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: María Inés de Frutos-Fernández, Xavier Généreux
-/
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # An absolute value bounded on `ℕ` is non-archimedean -/

noncomputable section

variable {F : Type*} [Field F]

open NNReal WithZero

open Filter in
lemma AbsoluteValue.map_add_le_max_of_bounded {f : AbsoluteValue F ℝ}
    (bdd : ∀ n : ℕ, f n ≤ 1) {x y : F} : f (x + y) ≤ max (f x) (f y) := by
  let h : ℕ → ℝ := fun n ↦ (n + 1) ^ (1/(n : ℝ)) * (max (f x) (f y))
  have hle' (n : ℕ) : f (x + y) ^ n ≤ (n + 1) * (max (f x) (f y)) ^ n := by
    rw [← map_pow, add_pow]
    apply le_trans (AbsoluteValue.sum_le f _ _)
    simp only [map_mul, AbsoluteValue.map_pow]
    calc _
      _ ≤ ∑ x_1 ∈ Finset.range (n + 1), f x ^ x_1 * f y ^ (n - x_1) * 1 := by
        gcongr 2
        simp [bdd]
      _ ≤ ∑ x_1 ∈ Finset.range (n + 1), max (f x) (f y) ^ n := by
        gcongr with i hi
        have hn : n = i + (n - i) := by grind
        simp only [mul_one]
        rw [← Real.rpow_natCast _ n, Real.rpow_max (f.nonneg x) (f.nonneg y) n.cast_nonneg]
        simp only [Real.rpow_natCast]
        nth_rw 3 2 [hn]
        simp only [pow_add]
        by_cases hle : f x ≤ f y
        · exact le_max_of_le_right (by gcongr)
        · simp only [not_le] at hle
          exact le_max_of_le_left (by gcongr)
      _ = ((n : ℝ≥0) + 1) * max (f x) (f y) ^ n := by simp
  have hle {n : ℕ} (hn : 0 < n) : f (x + y) ≤ h n := by
    simp only [one_div, h]
    rw [← Real.rpow_le_rpow_iff (z := n) (f.nonneg (x + y)) (by positivity) (by simp [hn])]
    · convert hle' n
      · simp
      · simp only [Real.rpow_natCast, mul_pow, mul_eq_mul_right_iff, pow_eq_zero_iff', ne_eq]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        simp [hn.ne']
  have haux : Tendsto (fun (x : ℝ) ↦ (x + 1) ^ (1 / x)) atTop (nhds 1) := by
    have h1 : Tendsto (fun (x : ℝ) ↦ (x + 1)) atTop atTop :=
      tendsto_atTop_add_const_right atTop 1 (fun _ a ↦ a)
    convert (tendsto_rpow_div_mul_add 1 1 (-1) (by simp)).comp h1
    simp
  have hlim : Tendsto h atTop (nhds (max (f x) (f y))) := by
    simp only [h]
    conv_rhs => rw [← one_mul (max (f x) (f y))]
    exact (haux.comp tendsto_natCast_atTop_atTop).mul tendsto_const_nhds
  exact ge_of_tendsto hlim (eventually_atTop.mpr ⟨1, fun _ hn ↦ hle hn⟩)

#min_imports
