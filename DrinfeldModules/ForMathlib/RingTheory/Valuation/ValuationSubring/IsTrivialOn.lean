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

theorem algebraMap_mem_of_isTrivialOn [A.valuation.IsTrivialOn k] (a : k) :
    algebraMap k F a ∈ A :=
  (A.valuation_le_one_iff _).mp
    (Valuation.IsTrivialOn.valuation_algebraMap_le_one A.valuation a)

/-- If `A.valuation` is trivial on `k`, then the image of `k` lies in `A`, so `k` maps into `A`. -/
instance algebraOfIsTrivialOn [A.valuation.IsTrivialOn k] : Algebra k A :=
  ((algebraMap k F).codRestrict A (A.algebraMap_mem_of_isTrivialOn)).toAlgebra

instance isScalarTowerOfIsTrivialOn [A.valuation.IsTrivialOn k] : IsScalarTower k A F :=
  IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

end Algebra

end ValuationSubring

section Valuation

-- TODO : Check if needed.
/-- Triviality on `k` transfers from a valuation to the valuation of its valuation subring. -/
instance Valuation.isTrivialOn_valuationSubring_valuation {Γ₀ B : Type*}
    [LinearOrderedCommGroupWithZero Γ₀] (A : Type*) [CommSemiring A] [Field B] [Algebra A B]
    (v : Valuation B Γ₀) [IsTrivialOn A v] : IsTrivialOn A v.valuationSubring.valuation :=
  (Valuation.isEquiv_valuation_valuationSubring v).isTrivialOn inferInstance

end Valuation
