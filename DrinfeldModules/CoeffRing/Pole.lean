import DrinfeldModules.CoeffRing.Defs
import Mathlib.NumberTheory.FunctionField

set_option autoImplicit false -- DO NOT DELETE BEFORE PRing

section Polynomial

variable {k Γ : Type*} [Field k] [DecidableEq (RatFunc k)]

open FunctionField Polynomial WithZero

noncomputable example : Valuation.ExistsPole (inftyValuation k) k[X] where
  pole := X
  one_lt_valuation_pole := by
    simp only [← exp_zero, RatFunc.algebraMap_X, inftyValuation.X, exp_lt_exp, zero_lt_one]

end Polynomial


-- TODO: add other examples.
