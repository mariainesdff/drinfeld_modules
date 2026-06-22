/-
Copyright (c) 2026 María Inés de Frutos-Fernández, Xavier Généreux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: María Inés de Frutos-Fernández, Xavier Généreux
-/
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Valuation.ValuationSubring

/-
TODO / Questions:

- Do we want to have the `SetLike` API for `Place`?
  It is convenient since it saves us from projecting to either the `ValuationSubring`
  or the `Subalgebra`.

-/

variable (k : Type*) [Field k] {F : Type*} [Field F] [Algebra k F]


variable (F) in
/--
A place over a base field `k` is a discrete valuation subring which contains `k`.
-/
@[ext] structure Place extends ValuationSubring F, Subalgebra k F where
  isDiscrete : IsDiscreteValuationRing toValuationSubring

namespace Place

open ValuationSubring

attribute [instance] Place.isDiscrete

instance : SetLike (Place k F) F where
  coe w := w.toSubalgebra
  coe_injective' _ _ h := Place.ext h

instance : SubringClass (Place k F) F where
  mul_mem {w} := w.toSubalgebra.mul_mem
  one_mem w := w.toSubalgebra.one_mem
  add_mem {w} := w.toSubalgebra.add_mem
  zero_mem w := w.toSubalgebra.zero_mem
  neg_mem {w} := w.toSubalgebra.neg_mem

-- X: I think this is nicer but we could just use `w.toValuationSubring`.
variable {k} in
/-- The underlying valuation subring of a place. This is the preferred spelling: the
instances below are keyed on `↥w.valuationSubring`, matching the `ValuationSubring` API
(`Valuation.degree`, `comapMaximalIdeal`, ...) used downstream. -/
abbrev valuationSubring (w : Place k F) : ValuationSubring F := w.toValuationSubring

/-- Package a valuation subring with the structural conditions into a `Place`. -/
@[reducible]
def ofValuationSubring (S : ValuationSubring F)
    [IsDiscreteValuationRing S] [S.valuation.IsTrivialOn k] : Place k F where
  toValuationSubring := S
  algebraMap_mem' a := (S.valuation_le_one_iff _).mp
    (Valuation.IsTrivialOn.valuation_algebraMap_le_one _ a)
  isDiscrete := inferInstance

@[simp]
lemma ofValuationSubring_valuationSubring (S : ValuationSubring F) [IsDiscreteValuationRing S]
    [S.valuation.IsTrivialOn k] : (ofValuationSubring k S).valuationSubring = S := rfl

variable {k} (w v : Place k F)

-- TODO: Check if needed
@[simp]
lemma mem_toSubalgebra (x : F) : x ∈ w.toSubalgebra ↔ x ∈ w := .rfl

-- TODO: Check if needed
@[simp]
lemma mem_valuationSubring {x : F} : x ∈ w.valuationSubring ↔ x ∈ w := .rfl

lemma valuationSubring_injective :
    Function.Injective (valuationSubring : Place k F → ValuationSubring F) :=
  fun _ _ h ↦ SetLike.coe_injective (congrArg (SetLike.coe : ValuationSubring F → Set F) h)

@[simp]
lemma valuationSubring_inj :
    v.valuationSubring = w.valuationSubring ↔ v = w :=
  valuationSubring_injective.eq_iff

noncomputable abbrev valuation := w.valuationSubring.valuation

lemma algebraMap_mem (c : k) : algebraMap k F c ∈ w := w.algebraMap_mem' c

lemma valuation_le_one_iff (x : F) : w.valuation x ≤ 1 ↔ x ∈ w :=
  w.valuationSubring.valuation_le_one_iff x

lemma one_lt_valuation_iff (x : F) : 1 < w.valuation x ↔ x ∉ w := by
  rw [← not_le, w.valuation_le_one_iff]

instance : CoeOut (Place k F) (ValuationSubring F) where
  coe p := p.valuationSubring

instance : CoeOut (Place k F) (Subring F) where
  coe p := p.valuationSubring.toSubring

instance : Coe (Place k F) (Subalgebra k F) where
  coe p := p.toSubalgebra

instance : w.valuation.IsTrivialOn k :=
  .of_le_one _ fun a ↦ (w.valuation_le_one_iff _).mpr (w.algebraMap_mem a)

/- The `Subalgebra` instances are keyed on `w.toSubalgebra`, which is defeq to
`w.valuationSubring` but not syntactically equal, so we transport them. -/
instance : Algebra k w := w.toSubalgebra.algebra

instance : IsScalarTower k w F := inferInstanceAs (IsScalarTower k w.toSubalgebra F)

end Place
