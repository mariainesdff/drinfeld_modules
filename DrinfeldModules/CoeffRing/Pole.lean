/-
Copyright (c) 2026 María Inés de Frutos-Fernández, Xavier Généreux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: María Inés de Frutos-Fernández, Xavier Généreux
-/
import DrinfeldModules.CoeffRing.Examples

/-! # Examples of poles -/

noncomputable section

open RatFunc Polynomial

section Polynomial

variable {k Γ : Type*} [Field k] [DecidableEq k⟮X⟯]

instance inftyValuation_pole : (inftyValuation k).ExistsPole k[X] where
  pole := X
  one_lt_valuation_pole := by
    simp only [algebraMap_X, inftyValuation.X]
    decide

instance coeffRing_inftyValuation_existsPole :
    (inftyValuation k).ExistsPole (coeffRing k (inftyValuation k)) :=
  have := polynomial_isCoeffRing k
  IsCoeffRing.existsPole_coeffRing k (inftyValuation k) k[X]

end Polynomial

section EllipticCurve

variable [DecidableEq k⟮X⟯]

instance v_pole : v.ExistsPole A where
  pole := x
  one_lt_valuation_pole := by
    convert one_lt_v_x'; simp [x'_eq_x]

instance coeffRing_v_existsPole :
    v.ExistsPole (coeffRing k v) :=
  have := polynomial_isCoeffRing k
  IsCoeffRing.existsPole_coeffRing k v A

end EllipticCurve
