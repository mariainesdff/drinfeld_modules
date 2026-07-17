/-
Copyright (c) 2026 María Inés de Frutos-Fernández, Xavier Généreux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: María Inés de Frutos-Fernández, Xavier Généreux
-/
import Mathlib.FieldTheory.RatFunc.Basic

/-! # Lemmas about numerators and denominators -/

namespace RatFunc

variable {K : Type*} [Field K] {x y : RatFunc K}

theorem mul_denom_eq_one (hx : x.denom = 1) (hy : y.denom = 1) :
    (x * y).denom = 1 := by
  apply Polynomial.Monic.eq_one_of_isUnit (monic_denom _) (isUnit_of_dvd_one _)
  convert denom_mul_dvd x y
  simp [hx, hy]

theorem mul_num_of_denom_eq_one (hx : x.denom = 1) (hy : y.denom = 1) :
    (x * y).num = x.num * y.num := by
  simpa [mul_one, hx, hy, mul_denom_eq_one hx hy] using num_denom_mul x y

theorem add_denom_eq_one (hx : x.denom = 1) (hy : y.denom = 1) :
    (x + y).denom = 1 := by
  apply Polynomial.Monic.eq_one_of_isUnit (monic_denom _) (isUnit_of_dvd_one _)
  convert denom_add_dvd x y
  simp [hx, hy]

theorem add_num_of_denom_eq_one (hx : x.denom = 1) (hy : y.denom = 1) :
    (x + y).num = x.num + y.num := by
  simpa [mul_one, hx, hy, add_denom_eq_one hx hy] using num_denom_add x y

end RatFunc
