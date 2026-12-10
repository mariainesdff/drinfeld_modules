/-
Copyright (c) 2026 María Inés de Frutos-Fernández, Xavier Généreux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: María Inés de Frutos-Fernández, Xavier Généreux
-/
import Mathlib.RingTheory.Valuation.ValuationSubring

/-! # Criterion for `IsTrivialOn` valuation -/

lemma Valuation.isTrivialOn_iff_mem_valuationSubring {Γ₀ B : Type*}
    [LinearOrderedCommGroupWithZero Γ₀] (A : Type*) [Field A] [Field B] [Algebra A B]
    (v : Valuation B Γ₀) :
    IsTrivialOn A v ↔ ∀ a : A, algebraMap A B a ∈ v.valuationSubring :=
  ⟨fun h a ↦ by simp [← ValuationSubring.valuation_le_one_iff],
    fun h ↦ ⟨fun a ha ↦ le_antisymm (h a) (by simpa [ha, inv_le_one_iff₀] using h a⁻¹)⟩⟩
