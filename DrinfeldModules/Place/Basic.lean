/-
Copyright (c) 2026 María Inés de Frutos-Fernández, Xavier Généreux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: María Inés de Frutos-Fernández, Xavier Généreux
-/
import DrinfeldModules.ForMathlib.NumberTheory.FunctionField.PrimeDegreeFinite
import DrinfeldModules.ForMathlib.RingTheory.Valuation.Discrete.Basic
import Mathlib.RingTheory.Valuation.Discrete.IsDiscreteValuationRing
import Mathlib.RingTheory.Valuation.Discrete.RankOne
import Mathlib.Topology.Algebra.Valued.NormedValued

/-! # Places in function fields -/
/-

Design note:

1. rather than giving `Place` its own `SetLike` instance, we route through a
  `CoeOut` to `ValuationSubring` and project to `w.valuationSubring`. This keeps the
  `ValuationSubring`/`Subalgebra` API available via the structure's parents without
  re-exporting instances.

2. When we don't need all the hypotheses of `Place` we use an unbundled
  `ValuationSubring` with the appropriate typeclass assumptions.
  See `PrimeDegreeFinite.lean` for example.

## Declaration of AI use
In this file, Xavier Généreux used the following tool(s):
`Claude Opus 4.8 (agent)`, closely supervised: prototyped the definitions and structure, cleanups.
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

lemma mem_toSubalgebra_iff_mem_toValuationSubring (x : F) :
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

instance : w.valuation.IsTrivialOn (algebraicClosure k F) where
  eq_one a ha0 := (w.valuation.transcendental_of_ne_one k a (by simp [ha0])).mtr
    (Subalgebra.isAlgebraic_iff_isAlgebraic_val.mp (Algebra.IsAlgebraic.isAlgebraic a))

end

section OfValuation

open WithZero

variable {Γ k} [LinearOrderedCommGroupWithZero Γ] {v : Valuation F Γ} [v.IsRankOneDiscrete]
  [v.IsTrivialOn k]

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

section Degree

open FunctionField IsLocalRing

section Place

variable {k} (w : Place k F) [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F]
  [FunctionField k F]

lemma FunctionField.residueField_finite : FiniteDimensional k (ResidueField w) := by
  obtain ⟨y, hy, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (IsDiscreteValuationRing.not_a_field w)
  have hyt : Transcendental k (y : F) :=
    (transcendental_algebraMap_iff (A := F) Subtype.val_injective).mpr
      (.of_not_isUnit h0 ((IsLocalRing.mem_maximalIdeal y).mp hy))
  have := finiteDimensional_of_adjoin_transcendental (F := k) (K := F) (y := y) hyt
  exact FunctionField.residueField_finite_aux w.toValuationSubring y h0 hy

/-- The degree of a place `w` of `F` over the base field `k`: the `k`-dimension of its residue
field. (Finite when `F` is a function field over `k`, see `FunctionField.residueField_finite`.) -/
noncomputable def Place.degree : ℕ := Module.finrank k (ResidueField w)

lemma Place.degree_pos : 0 < w.degree :=
  have := FunctionField.residueField_finite w
  Module.finrank_pos

end Place

section Valuation

variable {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]

/-- The degree of a valuation `v` on `F` trivial on the base field `k`: the `k`-dimension of
the residue field of its valuation subring. -/
noncomputable def Valuation.degree (v : Valuation F Γ₀) [v.IsTrivialOn k] : ℕ :=
  Module.finrank k (ResidueField v.valuationSubring)

open WithZero in
lemma Place.degree_ofValuation (v : Valuation F Γ₀) [v.IsRankOneDiscrete] [v.IsTrivialOn k] :
    (ofValuation k v).degree = v.degree k := rfl

variable [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F] [FunctionField k F]

lemma Valuation.degree_pos (v : Valuation F Γ₀) [v.IsRankOneDiscrete] [v.IsTrivialOn k] :
    0 < v.degree k :=
  (Place.ofValuationSubring k v.valuationSubring).degree_pos

end Valuation

end Degree

section Norm

open NNReal Valuation

open Classical in
/-- Given a field `k`, we define `Field.card k` to be its size, if `k` is finite,
  or `6` otherwise. (Can we find a better name?) -/
noncomputable def Field.card : ℕ := if Finite k then Nat.card k else 6

variable {k} [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F] [FunctionField k F]
  (w : Place k F)

/-- The `absNorm` of a place `w : Place k F` is defined as `(Field.card k) ^ w.degree`. If `k`
  is finite, this agrees with the size of its residue field. -/
noncomputable def Place.absNorm : ℕ := (Field.card k) ^ w.degree

/-- The norm of a maximal ideal is `> 1` -/
lemma Place.one_lt_absNorm :  1 < w.absNorm :=
  Nat.one_lt_pow w.degree_pos.ne' (by aesop (add norm [w.absNorm, Field.card, Finite.one_lt_card]))

/-- The norm of a maximal ideal as an element of `ℝ≥0` is `> 1` -/
lemma Place.one_lt_absNorm_nnreal :
    1 < (w.absNorm : ℝ≥0) := mod_cast one_lt_absNorm w

variable (w : Place k F)

@[implicit_reducible]
noncomputable def Place.rankOne : RankOne w.valuation :=
  IsRankOneDiscrete.rankOne w.valuation (one_lt_absNorm_nnreal w)

noncomputable abbrev Place.norm : F → ℝ :=
  let := w.rankOne
  w.valuation.norm

end Norm
