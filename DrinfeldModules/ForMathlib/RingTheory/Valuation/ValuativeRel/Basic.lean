/-
Copyright (c) 2026 María Inés de Frutos-Fernández, Xavier Généreux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: María Inés de Frutos-Fernández, Xavier Généreux
-/
import Mathlib.RingTheory.Valuation.DiscreteValuativeRel

/-! # Discrete `ValuativeRel`s. -/

variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]

namespace Valuation

theorem Compatible.ofIsEquiv {S : Type*} [CommRing S] (v : Valuation S Γ)
    [ValuativeRel S] (h : v.IsEquiv (ValuativeRel.valuation S)) :
    Compatible v :=
  ⟨fun x y ↦ by simp [← (h x y).symm, ValuativeRel.valuation]⟩

theorem compatible_iff_isEquiv {S : Type*} [CommRing S] (v : Valuation S Γ) [ValuativeRel S] :
    Compatible v ↔ v.IsEquiv (ValuativeRel.valuation S) :=
  ⟨fun _ _ _ ↦ by simp_rw [← Compatible.vle_iff_le], fun h ↦ Compatible.ofIsEquiv v h⟩

end Valuation
