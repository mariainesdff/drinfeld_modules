/-
Copyright (c) 2026 María Inés de Frutos-Fernández, Xavier Généreux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: María Inés de Frutos-Fernández, Xavier Généreux
-/
import DrinfeldModules.CoeffRing.Defs
import Mathlib.NumberTheory.FunctionField

section Polynomial

variable {k Γ : Type*} [Field k] [DecidableEq (RatFunc k)]

open RatFunc Polynomial WithZero

@[implicit_reducible]
noncomputable def inftyValuation_pole : Valuation.ExistsPole (inftyValuation k) k[X] where
  pole := X
  one_lt_valuation_pole := by
    simp only [← exp_zero, RatFunc.algebraMap_X, inftyValuation.X, exp_lt_exp, zero_lt_one]

end Polynomial


-- TODO: add other examples.
