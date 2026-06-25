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

noncomputable example : (inftyValuation k).valuationSubring.ExistsPole k[X] where
  pole := X
  algebraMap_pole_notMem := by
    simp only [algebraMap_X, Valuation.mem_valuationSubring_iff, inftyValuation.X, not_le]
    decide

end Polynomial


-- TODO: add other examples.
