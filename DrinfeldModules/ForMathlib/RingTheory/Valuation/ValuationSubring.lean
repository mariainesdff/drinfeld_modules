/-
Copyright (c) 2026 María Inés de Frutos-Fernández, Xavier Généreux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: María Inés de Frutos-Fernández, Xavier Généreux
-/
import Mathlib.RingTheory.Valuation.ValuationSubring

/-! # ValuationSubring.ofSubring_toSubring -/
section ValuationSubring

variable {K : Type*} [Field K] (R : Subring K)

-- TODO : PR
@[simp]
theorem ValuationSubring.ofSubring_toSubring (hR : ∀ x : K, x ∈ R ∨ x⁻¹ ∈ R) :
  (ValuationSubring.ofSubring R hR).toSubring = R := rfl

end ValuationSubring
