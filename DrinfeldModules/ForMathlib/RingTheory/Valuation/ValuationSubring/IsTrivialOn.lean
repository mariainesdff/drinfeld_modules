/-
Copyright (c) 2026 María Inés de Frutos-Fernández, Xavier Généreux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: María Inés de Frutos-Fernández, Xavier Généreux
-/
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.Valuation.Integers

namespace ValuationSubring

variable {k F : Type*} [Field k] [Field F] [Algebra k F] (A : ValuationSubring F)
  [Algebra k A] [IsScalarTower k A F]

instance valuation_isTrivialOn : A.valuation.IsTrivialOn k :=
  .of_le_one _ fun a ↦ (A.valuation_le_one_iff _).mpr <| by
    rw [IsScalarTower.algebraMap_apply k A F, ValuationSubring.algebraMap_apply]
    exact SetLike.coe_mem _

end ValuationSubring
