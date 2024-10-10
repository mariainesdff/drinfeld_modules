/-
Copyright (c) 2024 María Inés de Frutos-Fernández, Filippo A. E. Nuccio. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: María Inés de Frutos-Fernández, Filippo A. E. Nuccio
-/
import Mathlib.RingTheory.Valuation.Basic

/-!
# Discrete Valuations

## Main Definitions
* `IsDiscrete`: We define a valuation to be discrete if it is ℤₘ₀-valued and surjective.

-/
open Multiplicative

namespace Valuation

variable {A : Type*} [CommRing A]

/-- We insist that `v` takes values in ℤₘ₀ in order to define uniformizers as the elements in `K`
whose valuation is exactly `with_zero.multiplicative (- 1) : ℤₘ₀`-/
class IsDiscrete (v : Valuation A ℤₘ₀) : Prop where
  surj : Function.Surjective v

end Valuation
