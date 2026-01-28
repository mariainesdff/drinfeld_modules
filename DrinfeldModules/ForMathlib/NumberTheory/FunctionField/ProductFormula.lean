import Mathlib.Algebra.Order.Monoid.LocallyFiniteOrder
import Mathlib.Analysis.AbsoluteValue.Equivalence
import Mathlib.NumberTheory.FunctionField
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.Valuation.Discrete.Basic
import Mathlib.RingTheory.Valuation.ValuativeRel.Basic

/-!
# The Product Formula for function fields

In this file we prove the Product Formula for function fields: for any non-zero element `x` of a
function field `K`, we have `∏ |x|ᵥ=1` where the product runs over the equivalence classes of
discrete valuations on `K`.

The `|⬝|ᵥ` are normalized so that for a non-zero `x`, `|x|ᵥ` is equal to the norm of the
corresponding maximal ideal of the valuation subring of `v` raised to the power of the
`v`-adic valuation of `x`.

## Main Results

* `FunctionField.prod_abs_eq_one`: for any non-zero element `x` of a function field `K`, we have
  `∏ |x|ᵥ=1`, where the product runs over the equivalence classes of discrete valuations on `K`.

## Tags
function field, places, product formula
-/

set_option autoImplicit false -- DO NOT DELETE BEFORE PRing

noncomputable section

open MonoidWithZeroHom NNReal Valuation

section Preliminaries

namespace Valuation

variable {R Γ₀ : Type*} [Ring R] [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation R Γ₀)

-- NOTE: this needs to be fixed in Mathlib, see #26588 and #26872.
class RankOne (v : Valuation R Γ₀) extends Valuation.IsNontrivial v where
  /-- The inclusion morphism from `ValueGroup₀ v` to `ℝ≥0`. -/
  hom (v) : ValueGroup₀ v →*₀ ℝ≥0
  strictMono' : StrictMono hom

section norm

variable {L : Type*} [CommRing L] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation L Γ₀)

-- TODO: golf
def ValueGroup₀.mk' (x : Lˣ) : ValueGroup₀ v :=  WithZero.coe
    ⟨⟨v x, v x.inv, by rw [← map_mul]; simp, by rw [← map_mul]; simp⟩, by simp [mem_valueGroup]⟩

def ValueGroup₀.mk (x : L) [Decidable (IsUnit x)] : ValueGroup₀ v :=
  if hx : IsUnit x then ValueGroup₀.mk' v hx.unit else 0

def norm (hv : RankOne v) [∀ (x : L), Decidable (IsUnit x)] : L → ℝ :=
  fun x : L => hv.hom (ValueGroup₀.mk v x)

variable [∀ (x : L), Decidable (IsUnit x)]

lemma norm_def (hv : RankOne v) (x : L) : v.norm hv x = hv.hom (ValueGroup₀.mk v x) := rfl

end norm

example {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] [Nontrivial Γˣ] :
  Infinite Γˣ := NoMaxOrder.infinite

example {G : Type*} [CommGroup G] [Infinite G] [IsCyclic G] {H : Subgroup G} [Nontrivial H] :
  IsCyclic H := Subgroup.isCyclic H

variable {e : NNReal} (he : 1 < e)

open Function WithZero WithZeroMulInt

def foo {G : Type*} [CommGroup G] (g : G) :
    Multiplicative ℤ →* G :=
  zpowersHom G g

lemma surjective_foo (G : Type*) [CommGroup G] [LinearOrder G] [IsOrderedMonoid G] [Nontrivial G]
    {g : G} (hg : Subgroup.zpowers g = ⊤) : Surjective (foo g) := by
  intro h
  simp only [foo, zpowersHom_apply, Multiplicative.exists, toAdd_ofAdd]
  have hh : h ∈  Subgroup.zpowers g := by simp [hg]
  simp only [Subgroup.mem_zpowers_iff] at hh
  exact hh

lemma injective_foo (G : Type*) [CommGroup G] [LinearOrder G] [IsOrderedMonoid G] [Nontrivial G]
    {g : G} (hg1 : 1 < g) : Injective (foo g) := by
  intro x y hxy
  simp only [foo, zpowersHom_apply] at hxy
  refine Multiplicative.ext ?_
  rwa [zpow_right_inj hg1] at hxy

lemma bijective_foo (G : Type*) [CommGroup G] [LinearOrder G] [IsOrderedMonoid G] [Nontrivial G]
    {g : G} (hg : Subgroup.zpowers g = ⊤) (hg1 : 1 < g) :
    Bijective (foo g) := sorry

def fooInv (G : Type*) [CommGroup G] [LinearOrder G] [IsOrderedMonoid G] [Nontrivial G]
    {g : G} (hg : Subgroup.zpowers g = ⊤) (hg1 : 1 < g) :
    G →* Multiplicative ℤ := by

  sorry

/- def bar [IsCyclic Γ₀ˣ] [Infinite Γ₀ˣ] : Γ₀ →*₀ ℤᵐ⁰ := by
  sorry -/

-- TODO: generalize?

def bar [hv : v.IsRankOneDiscrete] : (ValueGroup₀ v) →*₀ ℤᵐ⁰ := by
  refine map' ?_
  set γ := hv.exists_generator_lt_one.choose
  set g : (valueGroup v) := by
    use γ; sorry with hg
  set u : (valueGroup v)ˣ := by
    use g; sorry; sorry; sorry with hu
  refine fooInv (G := valueGroup v) (g := u.inv) ?_ ?_
  · sorry
  · sorry

/- instance : LinearOrderedCommGroupWithZero (ValueGroup₀ v) where
  zero_le_one := by simp
  mul_le_mul_left := sorry -/

instance instCyclic [hv : IsRankOneDiscrete v] : IsCyclic (ValueGroup₀ v)ˣ := sorry

instance [hv : IsRankOneDiscrete v] : Nontrivial (valueGroup v) := sorry

lemma bar_strictMono {K : Type*} [Field K] (v : Valuation K Γ₀)
    [hv : IsRankOneDiscrete v] : StrictMono (bar v) := sorry

-- NOTE: This will generalize our current `IsRankOneDiscrete.rankOne` from the file
-- `ForMathlib.RingTheory.Valuation.Discrete.Equiv` (TODO: move to `Discrete.Basic`).
@[simps]
noncomputable def IsRankOneDiscrete.rankOne {K : Type*} [Field K] (v : Valuation K Γ₀)
    [hv : IsRankOneDiscrete v] : RankOne v where
  exists_val_nontrivial := by
    obtain ⟨x, hx⟩ := v.exists_isUniformizer_of_isCyclic_of_nontrivial
    exact ⟨x, hx.val_ne_zero, ne_of_lt hx.val_lt_one⟩
  hom := (toNNReal (ne_of_gt (lt_trans zero_lt_one he))).comp (bar v)
  strictMono' := by
    simp only [coe_comp]
    apply StrictMono.comp (f := (bar v))
    exact toNNReal_strictMono he
    exact bar_strictMono v

@[simps]
noncomputable def IsRankOneDiscrete.absoluteValue {K : Type*} [Field K]
    [∀ (x : K), Decidable (IsUnit x)] (v : Valuation K Γ₀) [hv : IsRankOneDiscrete v] :
    AbsoluteValue K ℝ :=
  letI hv' : v.RankOne := hv.rankOne he
  { toFun    := v.norm hv'
    map_mul' := by
      --simp [v.norm_def, bar]
      sorry
    nonneg'  := by sorry --simp [v.norm_def]
    eq_zero' := by sorry --simp [v.norm_def]
    add_le' x y := by
      sorry
      /- calc
        v.norm (x + y) ≤ max (v.norm x) (v.norm y) := by
          simp only [v.norm_def, rankOne_hom, le_sup_iff, NNReal.coe_le_coe,
            (toNNReal_strictMono he).le_iff_le]
          exact le_max_iff.mp (Valuation.map_add_le_max' v _ _)
        _ ≤ v.norm x + v.norm y :=
          max_le_add_of_nonneg (by simp [v.norm_def]) (by simp [v.norm_def]) -/ }

end Valuation

end Preliminaries

namespace FunctionField

variable {k F Γ₀ : Type*} [Field k] [Field F] [Algebra (RatFunc k) F] [FunctionField k F]
  [∀ (x : F), Decidable (IsUnit x)] [LinearOrderedCommGroupWithZero Γ₀]

variable (F) in
def Place := {vr : ValuativeRel F // IsRankOneDiscrete vr.valuation}

open Ideal

-- Missing. Generality?
instance  (v : Valuation F Γ₀) [IsRankOneDiscrete v] : Module.Free ℤ v.valuationSubring := sorry

/-- The norm of a maximal ideal is `> 1` -/
lemma one_lt_absNorm (v : Valuation F Γ₀) [IsRankOneDiscrete v] :
    1 < absNorm (IsLocalRing.maximalIdeal v.valuationSubring) := by
  sorry

/-- The norm of a maximal ideal as an element of `ℝ≥0` is `> 1` -/
lemma one_lt_absNorm_nnreal (v : Valuation F Γ₀) [hv : IsRankOneDiscrete v]  :
1 < (absNorm (IsLocalRing.maximalIdeal v.valuationSubring) : ℝ≥0) := mod_cast one_lt_absNorm v

-- Product formula

theorem prod_abs_eq_one {x : F} (hx : x ≠ 0) :
    (∏ᶠ w : Place F, w.1.valuation.norm
      (w.2.rankOne (one_lt_absNorm_nnreal w.1.valuation (hv := w.2))) x) = 1 := by
  sorry

end FunctionField
