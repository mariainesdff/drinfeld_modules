/-
Copyright (c) 2026 María Inés de Frutos-Fernández, Xavier Généreux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: María Inés de Frutos-Fernández, Xavier Généreux
-/
import DrinfeldModules.CoeffRing.Defs
import DrinfeldModules.ForMathlib.NumberTheory.FunctionField.ExistsPole

/-! # Existence of poles in coefficient rings -/

noncomputable section

open Algebra FunctionField Valuation

variable {Fq F : Type*} [Field Fq] [Field F] [Algebra Fq F]
  [Algebra (RatFunc Fq) F] [FunctionField Fq F] [IsScalarTower Fq (RatFunc Fq) F]
  [∀ x : F, Module.Finite Fq[x] (integralClosure Fq[x] F)]
  {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
  (v : Valuation F Γ) [v.IsRankOneDiscrete] [v.IsTrivialOn Fq]

/-- Every coefficient ring contains a pole (Rosen, Theorem 14.5). The priority is lowered so
that explicit poles, as in `Examples/Pole.lean`, take precedence. -/
instance (priority := 100) : v.Pole (coeffRing Fq v) :=
  have h := (Place.ofValuation Fq v).exists_pole.choose_spec
  { pole := ⟨_, fun Q hQ ↦ (Q.valuation_le_one_iff _).mp <|
      h.2 Q fun hQP ↦ hQ (hQP ▸ Place.isEquiv_valuation_ofValuation)⟩
    one_lt_valuation_pole := Place.isEquiv_valuation_ofValuation.one_lt_iff_one_lt.mp h.1 }
