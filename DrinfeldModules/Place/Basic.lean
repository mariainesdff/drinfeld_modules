/-
Copyright (c) 2026 María Inés de Frutos-Fernández, Xavier Généreux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: María Inés de Frutos-Fernández, Xavier Généreux
-/
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Valuation.Discrete.Basic
import Mathlib.RingTheory.Valuation.ValuationSubring
import DrinfeldModules.ForMathlib.RingTheory.Valuation.ValuationSubring.IsTrivialOn

/-! # Places in function fields -/
/-
TODO:
- Discuss whether we want a `Place.valuation` def which is surj. on `ℤᵐ⁰`.

Design note:

1. rather than giving `Place` its own `SetLike` instance, we route through a
  `CoeOut` to `ValuationSubring` and project to `w.valuationSubring`. This keeps the
  `ValuationSubring`/`Subalgebra` API available via the structure's parents without
  re-exporting instances.

  I tried to give `Place` its own `SetLike` instance but it did not make life easier.
  I also think it's more intuitive to use `w.valuationSubring`.
2. When we don't need all the hypotheses of `Place` we use an unbundled
  `ValuationSubring` with the appropriate typeclass assumptions.
  See `PrimeDegreeFinite.lean` for example.

-/

variable (k : Type*) [Field k] {F : Type*} [Field F] [Algebra k F]

variable (F) in
/-- A place of a field `F` over a base field `k` is a discrete valuation subring which
  contains `k`. -/
@[ext] structure Place extends ValuationSubring F, Subalgebra k F where
  isDiscrete : IsDiscreteValuationRing toValuationSubring

namespace Place

open ValuationSubring

attribute [instance] Place.isDiscrete

instance : CoeOut (Place k F) (ValuationSubring F) where
  coe p := p.toValuationSubring

/-- Package a discrete valuation subring of `F` with valuation trivial on `k` into a `Place`. -/
@[reducible]
def ofValuationSubring (S : ValuationSubring F)
    [IsDiscreteValuationRing S] [S.valuation.IsTrivialOn k] : Place k F where
  toValuationSubring := S
  algebraMap_mem' a := (S.valuation_le_one_iff _).mp
    (Valuation.IsTrivialOn.valuation_algebraMap_le_one _ a)
  isDiscrete := inferInstance

lemma ofValuationSubring_valuationSubring (S : ValuationSubring F) [IsDiscreteValuationRing S]
    [S.valuation.IsTrivialOn k] : (ofValuationSubring k S).toValuationSubring = S := rfl

open WithZero in
/-- Package a rank-one discrete valuation `v` on `F`, trivial on `k`, into a `Place`. -/
@[reducible]
def ofValuation {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation F Γ₀)
    [v.IsRankOneDiscrete] [hv : v.IsTrivialOn k] : Place k F :=
  have : v.valuationSubring.valuation.IsTrivialOn k :=
    (Valuation.isEquiv_valuation_valuationSubring v).isTrivialOn hv
  ofValuationSubring k v.valuationSubring

section
variable {k} (w v : Place k F)

lemma mem_toSubalgebra_iff_mem_valuationSubring (x : F) :
    x ∈ w.toSubalgebra ↔ x ∈ w.toValuationSubring :=
  .rfl

lemma toValuationSubring_injective :
    Function.Injective (toValuationSubring : Place k F → ValuationSubring F) := by
  rintro ⟨w⟩ ⟨v⟩ h
  congr

@[simp]
lemma toValuationSubring_inj :
    v.toValuationSubring = w.toValuationSubring ↔ v = w :=
  toValuationSubring_injective.eq_iff

/-
Note:

A place contains `k` (the `Subalgebra` field `algebraMap_mem'`), so its valuation is trivial
on `k`.

This is the single primitive: `Algebra k w.toValuationSubring` and
`IsScalarTower k w.toValuationSubring F` are then provided generically by
`ValuationSubring.algebraOfIsTrivialOn` / `ValuationSubring.isScalarTowerOfIsTrivialOn`.


We could also get the `Algebra` and `IsScalarTower` instances directly from the `Subalgebra` part
but then we lose defeq in some applications. Note that we could still work in these cases
by closing the algebra equalities goal with `Algebra.ext`. -/
instance instIsTrivialOn : w.valuation.IsTrivialOn k :=
  .of_le_one _ fun a ↦ (w.valuation_le_one_iff _).mpr (w.algebraMap_mem' a)

end

section OfValuation

open WithZero

variable {k} {v : Valuation F ℤᵐ⁰} [v.IsRankOneDiscrete] [v.IsTrivialOn k]

-- TODO: Check if nec.
lemma eq_ofValuation_of_isEquiv {P : Place k F} (h : P.valuation.IsEquiv v) :
    P = ofValuation k v := by
  apply toValuationSubring_injective
  have h' : P.valuation.valuationSubring = v.valuationSubring :=
    (Valuation.isEquiv_iff_valuationSubring _ _).mp h
  simpa using h'

-- TODO: Check if nec.
@[simp]
lemma one_lt_valuation_ofValuation_iff (x : F) :
    1 < (ofValuation k v).valuation x ↔ 1 < v x :=
  (Valuation.isEquiv_valuation_valuationSubring v).one_lt_iff_one_lt.symm

end OfValuation

end Place
