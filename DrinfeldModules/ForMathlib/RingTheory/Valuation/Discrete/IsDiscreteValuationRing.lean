/-
Copyright (c) 2026 María Inés de Frutos-Fernández, Xavier Généreux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: María Inés de Frutos-Fernández, Xavier Généreux
-/

import DrinfeldModules.ForMathlib.RingTheory.Valuation.Discrete.Basic
import Mathlib.RingTheory.Valuation.Discrete.IsDiscreteValuationRing

/-! # Discrete valuation rings. -/

variable {F : Type*} [Field F] (A : ValuationSubring F)

section IsRankOneDiscrete

-- Mathlib.RingTheory.Valuation.Discrete.IsDiscreteValuationRing
theorem maximalIdeal_valuation_isEquiv [IsDiscreteValuationRing A] :
    ((IsDiscreteValuationRing.maximalIdeal A).valuation F ).IsEquiv A.valuation := by
  rw [Valuation.isEquiv_iff_valuationSubring ((IsDiscreteValuationRing.maximalIdeal A).valuation F)
      A.valuation]
  apply ValuationSubring.toSubring_injective
  ext
  simp [← IsDiscreteValuationRing.map_algebraMap_eq_valuationSubring]

/-- The valuation of a DVR valuation subring is rank-one discrete. -/
instance ValuationSubring.valuation_isRankOneDiscrete [IsDiscreteValuationRing A] :
    A.valuation.IsRankOneDiscrete :=
  Valuation.isRankOneDiscrete_of_isEquiv
    (maximalIdeal_valuation_isEquiv A)  (IsDiscreteValuationRing.isRankOneDiscrete A F)

end IsRankOneDiscrete
