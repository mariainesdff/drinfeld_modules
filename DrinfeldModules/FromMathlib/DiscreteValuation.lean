/-
Copyright (c) 2024 María Inés de Frutos-Fernández, Filippo A. E. Nuccio. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: María Inés de Frutos-Fernández, Filippo A. E. Nuccio
-/
import Mathlib.Algebra.Group.Int.TypeTags
import Mathlib.Algebra.Order.Group.TypeTags
import Mathlib.RingTheory.Valuation.RankOne

/-!
# Discrete Valuations

## Main Definitions
* `IsDiscrete`: We define a valuation to be discrete if it is ℤₘ₀-valued and surjective.

-/
open Multiplicative Valuation WithZero

namespace Valuation

variable {A : Type*} [CommRing A]

/-- We insist that `v` takes values in ℤₘ₀ in order to define uniformizers as the elements in `K`
whose valuation is exactly `with_zero.multiplicative (- 1) : ℤₘ₀`-/
class IsDiscrete (v : Valuation A ℤᵐ⁰) : Prop where
  surj : Function.Surjective v

noncomputable instance rankOne {K : Type*} [Field K] (v : Valuation K ℤᵐ⁰) [v.IsDiscrete] :
  RankOne v := sorry -- Done in Local Fields project

-- From Local Fields project
theorem ofAdd_zpow (a b : ℤ) : ofAdd a ^ b = ofAdd b ^ a := by
  rw [← Int.ofAdd_mul, mul_comm, Int.ofAdd_mul]

end Valuation
