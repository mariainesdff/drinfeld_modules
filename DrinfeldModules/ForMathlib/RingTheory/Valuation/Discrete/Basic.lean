import DrinfeldModules.ForMathlib.RingTheory.Valuation.Basic
import Mathlib.RingTheory.Valuation.Discrete.Basic



open WithZero

variable (Fq : Type*) [Field Fq] {F : Type*} [Field F] (v : Valuation F ℤᵐ⁰)

open Valuation

theorem Valuation.isRankOneDiscrete_ofIsEquiv {v₁ v₂ : Valuation F ℤᵐ⁰} (h : v₁.IsEquiv v₂)
    [h₁ : IsRankOneDiscrete v₁] : IsRankOneDiscrete v₂ :=
  have := isNontrivial_ofIsEquiv h
  inferInstance
