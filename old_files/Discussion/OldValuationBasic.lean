/-
Copyright (c) 2026 María Inés de Frutos-Fernández, Xavier Généreux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: María Inés de Frutos-Fernández, Xavier Généreux
-/
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Valuation.Integers

/-! # To be removed. -/

-- TODO: remove file once Valuation.setoidIsEquiv is unused.

section IsEquiv

-- Only used in the alternative coeff ring files.


open WithZero

variable {Γ Γ' : Type*} [LinearOrderedCommGroupWithZero Γ] [LinearOrderedCommGroupWithZero Γ']

variable (A : Type*) [CommSemiring A] {F : Type*} [Ring F]

instance Valuation.setoidIsEquiv : Setoid (Valuation F Γ) where
  r := IsEquiv
  iseqv := ⟨fun _ ↦ IsEquiv.refl, (IsEquiv.symm ·), (IsEquiv.trans · ·)⟩

/- -- In #35503
theorem Valuation.IsEquiv.isTrivialOn [Algebra A F] {v₁ : Valuation F Γ} {v₂ : Valuation F Γ'}
    (h : v₁.IsEquiv v₂) (h₁ : IsTrivialOn A v₁) : IsTrivialOn A v₂ where
  eq_one _ ha := h.eq_one_iff_eq_one.mp (IsTrivialOn.eq_one _ ha)

-- In #35503
theorem Valuation.IsEquiv.isTrivialOn_iff [Algebra A F] {v₁ : Valuation F Γ}
    {v₂ : Valuation F Γ'} (h : v₁.IsEquiv v₂) : IsTrivialOn A v₁ ↔ IsTrivialOn A v₂ :=
  ⟨fun h₁ ↦ h.isTrivialOn A h₁, fun h₂ ↦ h.symm.isTrivialOn A h₂⟩
 -/
end IsEquiv
