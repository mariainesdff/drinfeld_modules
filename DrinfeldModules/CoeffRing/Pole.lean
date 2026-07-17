/-
Copyright (c) 2026 María Inés de Frutos-Fernández, Xavier Généreux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: María Inés de Frutos-Fernández, Xavier Généreux
-/
import DrinfeldModules.CoeffRing.Basic
import Mathlib.NumberTheory.FunctionField

/-! # Examples of poles -/

section Polynomial

variable {k Γ : Type*} [Field k] [DecidableEq (RatFunc k)]

open RatFunc Polynomial WithZero

noncomputable instance inftyValuation_pole : (inftyValuation k).ExistsPole k[X] where
  pole := X
  one_lt_valuation_pole := by
    simp only [algebraMap_X, inftyValuation.X]
    decide

noncomputable instance coeffRing_inftyValuation_existsPole :
    (inftyValuation k).ExistsPole (coeffRing k (inftyValuation k)) :=
  have := polynomial_isCoeffRing k
  IsCoeffRing.existsPole_coeffRing k (inftyValuation k) k[X]

end Polynomial


-- TODO: add other examples.
