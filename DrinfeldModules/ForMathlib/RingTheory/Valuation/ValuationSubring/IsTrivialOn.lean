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

/-!
# The algebra structure of a valuation subring over a base field, via `IsTrivialOn`

We use `IsTrivialOn` as a primitive when we can because it is a Prop.

This means we infer `Algebra k A` and `IsScalarTower k A F` from `A.valuation.IsTrivialOn k`.
-/

namespace ValuationSubring

variable {F : Type*} [Field F] (A : ValuationSubring F)

section Algebra

variable {k : Type*} [Field k] [Algebra k F]

/-- If `A.valuation` is trivial on `k`, then the image of `k` lies in `A`, so `k` maps into `A`. -/
instance algebraOfIsTrivialOn [A.valuation.IsTrivialOn k] : Algebra k A :=
  ((algebraMap k F).codRestrict A fun a ↦
    (A.valuation_le_one_iff _).mp
      (Valuation.IsTrivialOn.valuation_algebraMap_le_one A.valuation a)).toAlgebra

instance isScalarTowerOfIsTrivialOn [A.valuation.IsTrivialOn k] : IsScalarTower k A F :=
  IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

end Algebra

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
