import Mathlib.Algebra.Order.Monoid.LocallyFiniteOrder
import Mathlib.Analysis.AbsoluteValue.Equivalence
import Mathlib.NumberTheory.FunctionField
import Mathlib.NumberTheory.RamificationInertia.Basic
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.Valuation.Discrete.Basic
import Mathlib.RingTheory.Valuation.ValuativeRel.Basic
import Mathlib.Topology.Algebra.Valued.NormedValued
import DrinfeldModules.ForMathlib.NumberTheory.FunctionField.Rosen.PrimeDegreeFinite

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

noncomputable section

open MonoidWithZeroHom NNReal Valuation

section Preliminaries

namespace Valuation

variable {R Γ₀ : Type*} [Ring R] [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation R Γ₀)

-- NOTE: this needs to be fixed in Mathlib, see #26588 and #26872.
class RankOne' (v : Valuation R Γ₀) extends Valuation.IsNontrivial v where
  /-- The inclusion morphism from `ValueGroup₀ v` to `ℝ≥0`. -/
  hom (v) : ValueGroup₀ v →*₀ ℝ≥0
  strictMono' : StrictMono hom

section norm

variable {L : Type*} [CommRing L] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
  (v : Valuation L Γ₀)

-- TODO: golf
def ValueGroup₀.mk' (x : Lˣ) : ValueGroup₀ v :=  WithZero.coe
    ⟨⟨v x, v x.inv, by rw [← map_mul]; simp, by rw [← map_mul]; simp⟩, by simp [mem_valueGroup]⟩

def ValueGroup₀.mk (x : L) [Decidable (IsUnit x)] : ValueGroup₀ v :=
  if hx : IsUnit x then ValueGroup₀.mk' v hx.unit else 0

def norm (hv : RankOne' v) [∀ (x : L), Decidable (IsUnit x)] : L → ℝ :=
  fun x : L => hv.hom (ValueGroup₀.mk v x)

lemma norm_eq_one_iff (hv : RankOne' v) [∀ (x : L), Decidable (IsUnit x)] (x : L) :
  v.norm hv x = 1 ↔ v x = 1 := sorry

variable [∀ (x : L), Decidable (IsUnit x)]

lemma norm_def (hv : RankOne' v) (x : L) : v.norm hv x = hv.hom (ValueGroup₀.mk v x) := rfl

end norm

variable {e : NNReal} (he : 1 < e)

open Function WithZero WithZeroMulInt

-- TODO: move
def mulIntCyclicMulEquiv {G : Type*} [CommGroup G] [Infinite G] {g : G}
    (hg : Subgroup.zpowers g = ⊤) : Multiplicative ℤ ≃* G := by
  refine MulEquiv.ofBijective (zpowersHom G g) ?_
  refine ⟨?_, MonoidHom.range_eq_top.mp hg⟩
  apply (MonoidHom.ker_eq_bot_iff ((zpowersHom G) g)).mp
  simp only [zpowersHom_ker_eq, Subgroup.zpowers_eq_bot, ofAdd_eq_one, Int.natCast_eq_zero,
      orderOf_eq_zero_iff]
  rw [← infinite_zpowers, hg]
  exact Set.infinite_univ

lemma mulIntCyclicMulEquiv_strictMono {G : Type*} [CommGroup G] [LinearOrder G] [IsOrderedMonoid G]
    [Nontrivial G] {g : G} (hg : Subgroup.zpowers g = ⊤) (hg1 : 1 < g) :
    StrictMono (mulIntCyclicMulEquiv hg) := by
  intro x y hxy
  simp only [mulIntCyclicMulEquiv, MulEquiv.ofBijective_apply, zpowersHom_apply]
  exact zpow_lt_zpow_right hg1 hxy


instance [hv : v.IsRankOneDiscrete] : Infinite (↥(valueGroup v))ˣ := sorry

def bar [hv : v.IsRankOneDiscrete] : (ValueGroup₀ v) →*₀ ℤᵐ⁰ := by
  refine map' ?_
  set γ := hv.exists_generator_lt_one.choose
  set g : (valueGroup v) := by
    use γ; sorry with hg
  have hg : Subgroup.zpowers g = ⊤ := sorry
  exact (mulIntCyclicMulEquiv hg).symm.toMonoidHom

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
noncomputable def IsRankOneDiscrete.rankOne' {K : Type*} [Field K] (v : Valuation K Γ₀)
    [hv : IsRankOneDiscrete v] : RankOne' v where
  exists_val_nontrivial := by
    obtain ⟨x, hx⟩ := v.exists_isUniformizer_of_isCyclic_of_nontrivial
    exact ⟨x, hx.val_ne_zero, ne_of_lt hx.val_lt_one⟩
  hom := (toNNReal (ne_of_gt (lt_trans zero_lt_one he))).comp (bar v)
  strictMono' :=  (toNNReal_strictMono he).comp (f := (bar v)) (bar_strictMono v)

@[simps]
noncomputable def IsRankOneDiscrete.absoluteValue {K : Type*} [Field K]
    [∀ (x : K), Decidable (IsUnit x)] (v : Valuation K Γ₀) [hv : IsRankOneDiscrete v] :
    AbsoluteValue K ℝ :=
  letI hv' : v.RankOne' := hv.rankOne' he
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

variable {k F Γ₀ : Type*} [Field k] [Field F] [Algebra k F] [Algebra (RatFunc k) F]
  [FunctionField k F]
  /- [∀ (x : F), Decidable (IsUnit x)] -/ [LinearOrderedCommGroupWithZero Γ₀] --[Finite k]

variable (k F) in
def Place := {vr : ValuativeRel F // vr.IsRankLeOne ∧ vr.IsDiscrete ∧ vr.valuation.IsTrivialOn k}
--def Place := {vr : ValuativeRel F // IsRankOneDiscrete vr.valuation}

lemma Place.isRankOneDiscrete (w : Place k F) : IsRankOneDiscrete w.1.valuation := sorry -- #26872

open Ideal

instance (v : Valuation F Γ₀) [IsRankOneDiscrete v] : Algebra k v.valuationSubring := sorry

open Classical in
variable (k) in
def absNorm : ℕ := if Finite k then Nat.card k else 6

/-- The norm of a maximal ideal is `> 1` -/
lemma one_lt_absNorm (v : Valuation F Γ₀) [IsRankOneDiscrete v] :
    1 < (absNorm k) ^ (Valuation.degree k v.valuationSubring) := by
  sorry

/-- The norm of a maximal ideal as an element of `ℝ≥0` is `> 1` -/
lemma one_lt_absNorm_nnreal (v : Valuation F Γ₀) [hv : IsRankOneDiscrete v] :
    1 < ((absNorm k) ^ (Valuation.degree k v.valuationSubring) : ℝ≥0) := mod_cast one_lt_absNorm v

-- Product formula

open IntermediateField

variable (k F)

theorem prod_abs_eq_one [∀ (x : F), Decidable (IsUnit x)] {x : F} (hx : x ≠ 0) :
    (∏ᶠ w : Place k F, w.1.valuation.norm
      (w.isRankOneDiscrete.rankOne' (one_lt_absNorm_nnreal (k := k) w.1.valuation
        (hv := w.isRankOneDiscrete))) x) = 1 := by
  by_cases hx : ∃ (c : k), x = algebraMap k F c
  · obtain ⟨c, rfl⟩ := hx
    convert finprod_one
    rename_i w
    rw [norm_eq_one_iff]
    have : w.1.valuation.IsTrivialOn k := sorry -- Update Mathlib
    exact this.eq_one _ (by aesop)
  · let A := Algebra.adjoin k {x}
    let R := integralClosure A F
    have : Algebra A k⟮x⟯ := sorry -- Generalize arg. in CoeffRing.Basic
    have : IsScalarTower A k⟮x⟯ F := sorry -- Generalize arg. in CoeffRing.Basic
    have : IsFractionRing A k⟮x⟯ := sorry -- Generalize arg. in CoeffRing.Basic
    have : FiniteDimensional k⟮x⟯ F := sorry -- Generalize arg. in CoeffRing.Basic
    have : IsDedekindDomain A := sorry -- Generalize arg. in CoeffRing.Basic
    have : IsDedekindDomain R := sorry -- Generalize arg. in CoeffRing.Basic
    have : IsFractionRing R F := sorry -- Generalize arg. in CoeffRing.Basic
    have : Module.Finite A R := sorry -- Generalize arg. in CoeffRing.Basic
    --let I : Ideal R := Ideal.span {algebraMap A R ⟨x, Algebra.self_mem_adjoin_singleton k x⟩}
    let I : Ideal A := Ideal.span {⟨x, Algebra.self_mem_adjoin_singleton k x⟩}
    have hImax : I.IsMaximal := sorry
    have hI0 : I ≠ ⊥ := sorry --easy
    --obtain ⟨S, hprime, hprod⟩ := UniqueFactorizationMonoid.exists_prime_factors I hI
    let S := primesOverFinset I R
    let h := Ideal.sum_ramification_inertia (R := A) R k⟮x⟯ F (p := I) hI0
    sorry

instance (w : Place k F) : Algebra k (w.1.valuation F).valuationSubring := sorry

/-
        (n.toNat * (WithZero.log (v (algebraMap A F a))).toNat * (deg_v Fq v)) =
      
      ((h*e * (deg_v Fq (P.valuation F))) * d.toNat) :=-/

theorem sum_deg_eq_zero {x : F} (hx : x ≠ 0) :
    (∑ᶠ w : Place k F, Valuation.degree k w.1.valuation.valuationSubring) = 0 := by
  classical 
  have heq := prod_abs_eq_one k F hx 
  /- simp only [Valuation.norm, IsRankOneDiscrete.rankOne'_hom, bar, MulEquiv.toMonoidHom_eq_coe,
    coe_comp, Function.comp_apply] at heq -/
  --generalize_proofs hdis h0 hhom hhom' hequiv hinf h1 hmem htop at heq
  generalize_proofs hdis h1 at heq
  simp only [Valuation.norm, IsRankOneDiscrete.rankOne'_hom, coe_comp, Function.comp_apply] at heq
  simp only [bar, MulEquiv.toMonoidHom_eq_coe] at heq
  
  sorry

end FunctionField
