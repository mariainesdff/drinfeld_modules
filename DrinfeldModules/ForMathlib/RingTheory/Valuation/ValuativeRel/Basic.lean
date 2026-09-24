/-
Copyright (c) 2026 María Inés de Frutos-Fernández, Xavier Généreux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: María Inés de Frutos-Fernández, Xavier Généreux
-/
import Mathlib.RingTheory.Valuation.ValuativeRel.Basic

-- In #43683

/-! # Basic results about `ValuativeRel`s. -/

variable {R Γ Γ' : Type*} [CommRing R] [LinearOrderedCommGroupWithZero Γ]
  [LinearOrderedCommGroupWithZero Γ'] (v : Valuation R Γ) (w : Valuation R Γ')

open Valuation ValuativeRel

lemma ValuativeRel.isEquiv_ofValuation : w.IsEquiv (ofValuation w).valuation := by
  let := ofValuation w
  have : w.Compatible := Compatible.ofValuation w
  exact isEquiv w (ofValuation w).valuation
namespace Valuation

variable [ValuativeRel R]

theorem Compatible.ofIsEquiv (h : v.IsEquiv (valuation R)) :
    Compatible v :=
  ⟨fun x y ↦ by simp [← (h x y).symm, valuation]⟩

theorem compatible_iff_isEquiv :
    Compatible v ↔ v.IsEquiv (valuation R) :=
  ⟨fun _ _ _ ↦ by simp_rw [← Compatible.vle_iff_le], fun h ↦ Compatible.ofIsEquiv v h⟩

-- ValuativeRel.isEquiv in Mathlib
-- lemma isEquiv_of_compatible_of_compatible [hv : v.Compatible] [hw : w.Compatible] :
--     v.IsEquiv w :=
--   ValuativeRel.isEquiv v w

end Valuation
