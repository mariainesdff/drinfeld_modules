import Mathlib.Algebra.Order.Monoid.LocallyFiniteOrder
import Mathlib.Analysis.AbsoluteValue.Equivalence
import Mathlib.NumberTheory.FunctionField
import Mathlib.NumberTheory.RamificationInertia.Basic
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.Valuation.Discrete.RankOne
import Mathlib.RingTheory.Valuation.ValuativeRel.Basic
import Mathlib.Topology.Algebra.Valued.NormedValued
import DrinfeldModules.ForMathlib.NumberTheory.FunctionField.Rosen.PrimeDegreeFinite
import Mathlib.NumberTheory.RatFunc.Ostrowski
import Mathlib.RingTheory.Valuation.RankOne
import Mathlib.RingTheory.UniqueFactorizationDomain.Finsupp
import DrinfeldModules.ForMathlib.RingTheory.RingHom
import Mathlib.RingTheory.Radical.Basic
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import DrinfeldModules.ForMathlib.RingTheory.Valuation.Discrete.Basic
import DrinfeldModules.ForMathlib.RingTheory.DedekindDomain.ComapMaximalIdeal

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

section RosenPartOne

/-
Notes:
- Given that [ht : Fact (Transcendental Fq x)] we can show `IsDedekindDomain Fq[x]` and
  then `IsDedekindDomain (R Fq x)`.

  When #38723 is merged I will update #37723 to also include `EuclideanDomain Fq[x]` which
  will give us what we need.

- I have some private definitions for this file - they are just to make the proof of
  `factors_equiv_zeros` a bit more convient - they should not be exported.

-/

variable (Fq : Type*) [Field Fq] {F : Type*} [Field F] [Algebra Fq F]
variable (x : F)
open IntermediateField Algebra ValuationSubring Valuation
open Ideal algebraAdjoinAdjoin UniqueFactorizationMonoid

section integralClosure

variable [Algebra (RatFunc Fq) F] [FunctionField Fq F] [IsScalarTower Fq (RatFunc Fq) F]
  [ht : Fact (Transcendental Fq x)]

instance : IsDedekindDomain Fq[x] :=
  IsDedekindDomain.of_ringEquiv (Polynomial.algEquivOfTranscendental Fq x ht.out).symm.toRingEquiv

-- X : Add this as a global instance given `[ht : Fact (Transcendental Fq x)]`?
local instance : FiniteDimensional Fq⟮x⟯ F :=
  FunctionField.finiteDimensional_of_adjoin_transcendental
    ht.out

instance : Algebra.IsAlgebraic Fq[x] F :=
  have := IsLocalization.isAlgebraic Fq⟮x⟯ (nonZeroDivisors Fq[x])
  Algebra.IsAlgebraic.trans Fq[x] Fq⟮x⟯ F

-- This might not be necessary.
private abbrev R : Subring F := (integralClosure Fq[x] F).toSubring

instance : Algebra Fq (R Fq x) := (integralClosure Fq[x] F).algebra'

instance : IsFractionRing (R Fq x) F := integralClosure.isFractionRing_of_algebraic (by simp)

instance : FiniteDimensional Fq⟮x⟯ F :=
  FunctionField.finiteDimensional_of_adjoin_transcendental ht.out

instance [Algebra.IsSeparable Fq⟮x⟯ F] : IsDedekindDomain (R Fq x) :=
  integralClosure.isDedekindDomain Fq[x] Fq⟮x⟯ F

omit [Algebra (RatFunc Fq) F] [FunctionField Fq F] [ht : Fact (Transcendental Fq x)]
    [IsScalarTower Fq (RatFunc Fq) F] in
theorem mem_integralClosure_adjoin : x ∈ integralClosure Fq[x] F := by
  simp only [mem_integralClosure_iff]
  change IsIntegral Fq[x] (algebraMap _ F (⟨x, self_mem_adjoin_singleton Fq x⟩ : Fq[x]))
  exact isIntegral_algebraMap

instance : CoeDep F x (R Fq x) where coe := ⟨x, mem_integralClosure_adjoin Fq x⟩

end integralClosure


/-! ### Prime factors of the ideal `(x)` are in correspondance with the zeros of `x`

Given `𝔭` a prime factor of the ideal `(x)` in `R` the place associated with `𝔭` is a zero of `x`.
-/

noncomputable section IsZero

variable [Algebra (RatFunc Fq) F] [FunctionField Fq F] [IsScalarTower Fq (RatFunc Fq) F]
variable [Algebra.IsSeparable Fq⟮x⟯ F] [ht : Fact (Transcendental Fq x)]


private def 𝔭 (p : Ideal (R Fq x)) (hp : p ∈ factors (span {(x : R Fq x)})) :
    IsDedekindDomain.HeightOneSpectrum (R Fq x) :=
  .ofPrime (prime_of_factor p hp)

open IsDedekindDomain.HeightOneSpectrum

variable (p : Ideal (R Fq x)) (hp : p ∈ factors (span {(x : R Fq x)}))

theorem adj_le_valuationSubring :
    Fq[x].toSubring ≤ ((𝔭 Fq x p hp).valuation F).valuationSubring.toSubring := by
  intro y hy
  simp_all only [Subring.mem_mk, Subalgebra.mem_toSubsemiring, mem_toSubring,
    mem_valuationSubring_iff]
  have : y ∈ R Fq x := by
    unfold R
    simp only [Subring.mem_mk, Subalgebra.mem_toSubsemiring, mem_integralClosure_iff]
    change IsIntegral Fq[x] (algebraMap _ F (⟨y, hy⟩ : Fq[x]))
    exact isIntegral_algebraMap
  change (valuation F (𝔭 Fq x p hp)) ((⟨y, hy⟩ : Fq[x]) : F) ≤ 1
  apply IsDedekindDomain.HeightOneSpectrum.valuation_le_one (𝔭 Fq x p hp) (⟨y, this⟩ : R Fq x)

theorem 𝔭_isZero : ((𝔭 Fq x p hp).valuation F) x < 1 :=
  (valuation_lt_one_iff_dvd (𝔭 Fq x p hp) (x : R Fq x)).mpr (dvd_of_mem_factors hp)

instance : IsScalarTower Fq (R Fq x) F := .of_algebraMap_eq (congrFun rfl)

theorem isTrivialOn_valuation_𝔭 : ((𝔭 Fq x p hp).valuation F).IsTrivialOn Fq := by
  apply IsTrivialOn.of_le_one
  intro a
  rw [IsScalarTower.algebraMap_apply Fq (R Fq x) F]
  apply IsDedekindDomain.HeightOneSpectrum.valuation_le_one

end IsZero

/-! ### Zeros of `x` are in correspondance with the prime factors of the ideal `(x)` in R

Given a place `S` which is a zero of `x`, the associated prime `𝔮` is a factor of
the ideal`(x)` in R.
-/

noncomputable section IsFactor

variable (S : ValuationSubring F) [S.valuation.IsTrivialOn Fq] [hS : Fact (S.valuation x < 1)]
-- Note : `Fact` is needed for algebra instances

theorem Fqx_le_valuationSubring : Fq[x].toSubring ≤ S.toSubring := by
  letI S' : Subalgebra Fq F := { S with
    algebraMap_mem' r := by simp [← valuation_le_one_iff] }
  apply Algebra.adjoin_singleton_le (S := S')
  change x ∈ S
  simp only [← valuation_le_one_iff]
  apply hS.out.le

variable [hD : IsDiscreteValuationRing S]

include hS in
theorem R_le_valuationSubring : R Fq x ≤ S.toSubring := by
  have hnF : ¬IsField ↥S := IsDiscreteValuationRing.not_isField _
  obtain ⟨H1, _⟩ := (((IsDiscreteValuationRing.TFAE S hnF).out 0 3).mp hD)
  unfold R
  have : IsIntegrallyClosedIn S.toSubring F := IsIntegralClosure.of_isIntegrallyClosed S S F
  rw [Subring.integralClosure_le_iff]
  intro y
  simp only [Subalgebra.algebraMap_apply, mem_toSubring]
  apply Fqx_le_valuationSubring Fq x S
  aesop

open IsDedekindDomain HeightOneSpectrum

instance : Algebra (R Fq x) S :=
  (Subring.inclusion (R_le_valuationSubring Fq x S)).toAlgebra

instance : IsScalarTower (R Fq x) S F :=
  IsScalarTower.of_algebraMap_smul fun _ ↦ congrFun rfl

variable [Algebra (RatFunc Fq) F] [FunctionField Fq F] [IsScalarTower Fq (RatFunc Fq) F]
  [ht : Fact (Transcendental Fq x)]

private def 𝔮 : IsDedekindDomain.HeightOneSpectrum (R Fq x) :=
  comapMaximalIdeal (R Fq x) S (comap_maximalIdeal_ne_bot_of_DVR _ _ F)

theorem x_mem_𝔮 : (x : R Fq x) ∈ (𝔮 Fq x S).asIdeal := by
  simp only [𝔮]
  obtain ⟨hS⟩ := hS
  change ⟨x, _⟩ ∈ IsLocalRing.maximalIdeal ↥S
  rw [valuation_lt_one_iff S ⟨x, by grind only [mem_of_valuation_le_one]⟩]
  apply hS

variable [Algebra.IsSeparable Fq⟮x⟯ F]

include hS in
theorem 𝔮_isFactor : (𝔮 Fq x S).asIdeal ∈ factors (span {(x : R Fq x)}) := by
  have ⟨ht⟩ := ht
  obtain ⟨q, hmem, hq⟩ :=
    exists_mem_factors_of_dvd (a := (span {(x : R Fq x)})) (p := (𝔮 Fq x S).asIdeal)
    (by aesop (add norm [Subtype.ext_iff], safe forward isAlgebraic_zero))
    (irreducible (𝔮 Fq x S)) (by simp_all [x_mem_𝔮])
  simp_all [associated_iff_eq]

end IsFactor


variable [Algebra (RatFunc Fq) F] [FunctionField Fq F] [IsScalarTower Fq (RatFunc Fq) F]
  [ht : Fact (Transcendental Fq x)] [Algebra.IsSeparable Fq⟮x⟯ F]


def factors_equiv_zeros : (factors (span {(x : R Fq x)})).toFinset ≃
    {S : ValuationSubring F | IsDiscreteValuationRing S ∧ S.valuation.IsTrivialOn Fq ∧
      S.valuation x < 1 } where
  toFun := fun ⟨y, hy⟩ ↦
    let S := ((𝔭 Fq x y (by simpa using hy)).valuation F).valuationSubring
    have hlt : S.valuation x < 1 :=
      (IsEquiv.lt_one_iff_lt_one
        (isEquiv_valuation_valuationSubring _)).mp (𝔭_isZero Fq x y (by simpa using hy))
    have ht : S.valuation.IsTrivialOn Fq := by
      unfold S
      rw [← IsEquiv.isTrivialOn_iff (isEquiv_valuation_valuationSubring _)]
      apply isTrivialOn_valuation_𝔭
    ⟨S, inferInstance, ht, hlt⟩
  invFun := fun ⟨S, hD, ht, hS⟩ ↦
    have hS' : Fact (S.valuation x < 1) := ⟨hS⟩
    let 𝔮 := 𝔮 Fq x S
    have : 𝔮.asIdeal ∈ factors (span {(x : R Fq x)}) := 𝔮_isFactor Fq x S
    ⟨𝔮.asIdeal, by simpa using this⟩
  left_inv y := by
    obtain ⟨y, hy⟩ := y
    simp [𝔭, 𝔮]
  right_inv y := by
    ext : 1
    obtain ⟨S, hD, ht, hS⟩ := y
    replace hS : Fact (S.valuation x < 1) := ⟨hS⟩
    simp [𝔭, 𝔮, IsDiscreteValuationRing.not_a_field S]

-- This also applies to the inverse of x.

instance [Fact (Transcendental Fq x)] : Fact (Transcendental Fq x⁻¹) := by
  aesop (add norm [Transcendental, IsAlgebraic.inv_iff])

variable [Algebra.IsSeparable Fq⟮x⁻¹⟯ F]

#check factors_equiv_zeros Fq x⁻¹

end RosenPartOne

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

-- TODO: generalize Valuation.norm to ring and add the lemmas below.

/- lemma norm_eq_one_iff [RankOne v] [∀ (x : L), Decidable (IsUnit x)] (x : L) :
  v.norm x = 1 ↔ v x = 1 := sorry

variable [∀ (x : L), Decidable (IsUnit x)]

lemma norm_def (hv : RankOne' v) (x : L) : v.norm hv x = hv.hom (ValueGroup₀.mk v x) := rfl -/

end norm

variable {e : NNReal} (he : 1 < e)

open Function WithZero WithZeroMulInt

-- TODO: use Mathlib's version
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


@[simps]
noncomputable def IsRankOneDiscrete.absoluteValue {K : Type*} [Field K]
    [∀ (x : K), Decidable (IsUnit x)] (v : Valuation K Γ₀) [hv : IsRankOneDiscrete v] :
    AbsoluteValue K ℝ :=
  letI hv' : v.RankOne := hv.rankOne v he
  { toFun    := v.norm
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

#exit -- Needs fixing

set_option backward.isDefEq.respectTransparency false in
theorem prod_abs_eq_one [∀ (x : F), Decidable (IsUnit x)] {x : F} (hx : x ≠ 0) :
    (∏ᶠ w : Place k F, w.1.valuation.norm
      (w.isRankOneDiscrete.rankOne _ (one_lt_absNorm_nnreal (k := k) w.1.valuation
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
