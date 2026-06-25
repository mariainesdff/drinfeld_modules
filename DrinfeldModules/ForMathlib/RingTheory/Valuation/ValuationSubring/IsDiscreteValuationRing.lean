/-
Copyright (c) 2026 María Inés de Frutos-Fernández, Xavier Généreux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: María Inés de Frutos-Fernández, Xavier Généreux
-/
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.Valuation.Integers
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Valuation.Discrete.Basic
import DrinfeldModules.ForMathlib.RingTheory.Valuation.Discrete.Basic
import Mathlib.RingTheory.Valuation.Discrete.IsDiscreteValuationRing

namespace ValuationSubring

variable {F : Type*} [Field F] (A : ValuationSubring F)

section IsRankOneDiscrete

/-- The valuation of a DVR valuation subring is rank-one discrete. -/
instance valuation_isRankOneDiscrete [IsDiscreteValuationRing A] :
    A.valuation.IsRankOneDiscrete := by
  apply Valuation.isRankOneDiscrete_of_isEquiv (hv := IsDiscreteValuationRing.isRankOneDiscrete A F)
  -- This part needs to be PRed :
  -- ⊢ ((IsDiscreteValuationRing.maximalIdeal A).valuation F).IsEquiv A.valuation
  rw [Valuation.isEquiv_iff_valuationSubring ((IsDiscreteValuationRing.maximalIdeal A).valuation F)
      A.valuation]
  apply ValuationSubring.toSubring_injective
  ext
  simp [← IsDiscreteValuationRing.map_algebraMap_eq_valuationSubring]

end IsRankOneDiscrete

end ValuationSubring
