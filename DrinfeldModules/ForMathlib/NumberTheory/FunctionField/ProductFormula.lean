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
import DrinfeldModules.ForMathlib.RingTheory.Adjoin.Polynomial.Transcendental
import DrinfeldModules.FromFLT.DedekindDomain.IntegralClosure
import DrinfeldModules.ForMathlib.RingTheory.Valuation.Discrete.Normalized
import DrinfeldModules.ForMathlib.RingTheory.Algebraic.Basic
import DrinfeldModules.ForMathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.Valuation.Discrete.RankOne
import DrinfeldModules.ForMathlib.RingTheory.Valuation.Discrete.Equiv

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
  `primesOverFinsetEquivPlaceLtOne` a bit more convient - they should not be exported.
- In general I think most of the proof should be private and the theorem (the equivalence) public.

-/

section IsTrivialOn

variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
variable {F Fq : Type*} [Field F] [CommRing Fq] [Algebra Fq F]
variable (v : Valuation F Γ) [v.IsTrivialOn Fq]

instance : Algebra Fq v.valuationSubring := by
  apply ((algebraMap Fq F).codRestrict v.valuationSubring ?_).toAlgebra
  simp

end IsTrivialOn

attribute [grind .] Fact.out

variable (Fq : Type*) [Field Fq] {F : Type*} [Field F] [Algebra Fq F]
variable (x : F)
open IntermediateField Algebra ValuationSubring Valuation
open Ideal algebraAdjoinAdjoin UniqueFactorizationMonoid

section integralClosure

variable [Algebra (RatFunc Fq) F] [FunctionField Fq F] [IsScalarTower Fq (RatFunc Fq) F]
  [ht : Fact (Transcendental Fq x)]

-- X : Add this as a global instance given `[ht : Fact (Transcendental Fq x)]`?
local instance : FiniteDimensional Fq⟮x⟯ F :=
  FunctionField.finiteDimensional_of_adjoin_transcendental ht.out

instance : Algebra.IsAlgebraic Fq[x] F :=
  have := IsLocalization.isAlgebraic Fq⟮x⟯ (nonZeroDivisors Fq[x])
  Algebra.IsAlgebraic.trans Fq[x] Fq⟮x⟯ F

-- This might not be necessary.
private abbrev R : Subring F := (integralClosure Fq[x] F).toSubring

instance : Algebra Fq (R Fq x) := (integralClosure Fq[x] F).algebra'

instance : IsFractionRing (R Fq x) F := integralClosure.isFractionRing_of_algebraic (by simp)

instance : FiniteDimensional Fq⟮x⟯ F :=
  FunctionField.finiteDimensional_of_adjoin_transcendental ht.out

-- This needs to be explicit because of `R`. The instance is in
-- `DrinfeldModules.ForMathlib.RingTheory.Adjoin.Polynomial.Transcendental`
instance [Algebra.IsSeparable Fq⟮x⟯ F] : IsDedekindDomain (R Fq x) :=
  integralClosure.isDedekindDomain Fq[x] Fq⟮x⟯ F

omit [Algebra (RatFunc Fq) F] [FunctionField Fq F] [ht : Fact (Transcendental Fq x)]
    [IsScalarTower Fq (RatFunc Fq) F] in
theorem mem_integralClosure_adjoin : x ∈ integralClosure Fq[x] F := by
  simp only [mem_integralClosure_iff]
  change IsIntegral Fq[x] (algebraMap _ F (⟨x, self_mem_adjoin_singleton Fq x⟩ : Fq[x]))
  exact isIntegral_algebraMap

instance : CoeDep F x (R Fq x) where coe := ⟨x, mem_integralClosure_adjoin Fq x⟩

instance : Algebra Fq[x] (R Fq x) := Subalgebra.algebra' _

instance : IsScalarTower Fq (R Fq x) F := .of_algebraMap_eq (congrFun rfl)

instance [Algebra.IsSeparable Fq⟮x⟯ F] (w : IsDedekindDomain.HeightOneSpectrum (R Fq x)) :
    (w.valuation F).IsTrivialOn Fq := by
  apply IsTrivialOn.of_le_one
  intro a
  rw [IsScalarTower.algebraMap_apply Fq (R Fq x) F]
  apply IsDedekindDomain.HeightOneSpectrum.valuation_le_one

end integralClosure


/-! ### Prime factors of the ideal `(x)` are in correspondance with the zeros of `x`

Given `𝔭` a prime factor of the ideal `(x)` in `R` the place associated with `𝔭` is a zero of `x`.
-/

noncomputable section IsZero

variable [Algebra (RatFunc Fq) F] [FunctionField Fq F] [IsScalarTower Fq (RatFunc Fq) F]
variable [Algebra.IsSeparable Fq⟮x⟯ F] [ht : Fact (Transcendental Fq x)]

/-- Prime ideals in the integral closure over `span {(x : Fq[x])}` are non zero primes. -/
private def 𝔭 (p : Ideal (R Fq x))
    (hp : p ∈ primesOverFinset (span {(x : Fq[x])}) (R Fq x)) :
    IsDedekindDomain.HeightOneSpectrum (R Fq x) :=
  .ofPrime (prime_of_factor p (Multiset.mem_toFinset.mp hp))

open IsDedekindDomain.HeightOneSpectrum

variable (p : Ideal (R Fq x)) (hp : p ∈ primesOverFinset (span {(x : Fq[x])}) (R Fq x))

/-- Prime ideals in the integral closure over `span {(x : Fq[x])}` are zeros of `x`. -/
theorem 𝔭_isZero : ((𝔭 Fq x p hp).valuation F) x < 1 := by
  apply (valuation_lt_one_iff_dvd (𝔭 Fq x p hp) (x : R Fq x)).mpr
  simpa [Ideal.map_span] using dvd_of_mem_factors (Multiset.mem_toFinset.mp hp)

end IsZero

/-! ### Zeros of `x` are in correspondance with the prime factors of the ideal `(x)` in R

Given a place `S` which is a zero of `x`, the associated prime `𝔮` is a factor of
the ideal`(x)` in R.
-/

noncomputable section IsFactor

variable (F) in
@[ext]
structure Place where
  valuationSubring : ValuationSubring F
  isDiscrete : IsDiscreteValuationRing valuationSubring
  isTrivialOn : valuationSubring.valuation.IsTrivialOn Fq

attribute [instance] Place.isDiscrete Place.isTrivialOn

instance : CoeOut (Place Fq F) (ValuationSubring F) where
  coe p := p.valuationSubring

instance : CoeOut (Place Fq F) (Subring F) where
  coe p := p.valuationSubring.toSubring

instance (w : Place Fq F) : Algebra Fq ↥w.valuationSubring := by
  apply ((algebraMap Fq F).codRestrict w.valuationSubring ?_).toAlgebra
  simp [← valuation_le_one_iff w.valuationSubring ((algebraMap Fq F) _)]

instance (w : Place Fq F) : IsScalarTower Fq ↥w.valuationSubring F :=
  .of_algebraMap_eq (congrFun rfl)

/-- Package a valuation subring with the three structural conditions into a `Place`. -/
@[simps]
def Place.ofValuationSubring (S : ValuationSubring F)
    [IsDiscreteValuationRing S] [S.valuation.IsTrivialOn Fq] : Place Fq F where
  valuationSubring := S
  isDiscrete := inferInstance
  isTrivialOn := inferInstance

variable (P : Place Fq F) [hS : Fact (P.valuationSubring.valuation x < 1)]

theorem adjoin_le_valuationSubring : Fq[x].toSubring ≤ P := by
  let S' : Subalgebra Fq F := { P.valuationSubring with
    algebraMap_mem' r := by simp [← valuation_le_one_iff] }
  apply Algebra.adjoin_singleton_le (S := S')
  change x ∈ P.valuationSubring
  simp only [← valuation_le_one_iff]
  apply hS.out.le

include hS in
theorem R_le_valuationSubring : R Fq x ≤ P := by
  have : IsIntegrallyClosedIn P.valuationSubring.toSubring F :=
    IsIntegralClosure.of_isIntegrallyClosed P P F
  rw [Subring.integralClosure_le_iff]
  intro y
  simp only [Subalgebra.algebraMap_apply, mem_toSubring]
  apply adjoin_le_valuationSubring Fq x P
  aesop

open IsDedekindDomain HeightOneSpectrum

instance : Algebra (R Fq x) P :=
  (Subring.inclusion (R_le_valuationSubring Fq x P)).toAlgebra

instance : IsScalarTower (R Fq x) P.valuationSubring F :=
  IsScalarTower.of_algebraMap_smul fun _ ↦ congrFun rfl

variable [Algebra (RatFunc Fq) F] [FunctionField Fq F] [IsScalarTower Fq (RatFunc Fq) F]
  [ht : Fact (Transcendental Fq x)]

private def 𝔮 : IsDedekindDomain.HeightOneSpectrum (R Fq x) :=
  comapMaximalIdeal (R Fq x) P.valuationSubring (comap_maximalIdeal_ne_bot_of_DVR _ _ F)

theorem x_mem_𝔮 : (x : R Fq x) ∈ (𝔮 Fq x P).asIdeal := by
  simp only [𝔮]
  obtain ⟨hS⟩ := hS
  change ⟨x, _⟩ ∈ IsLocalRing.maximalIdeal P.valuationSubring
  rw [valuation_lt_one_iff P.valuationSubring ⟨x, by grind only [mem_of_valuation_le_one]⟩]
  apply hS

variable [Algebra.IsSeparable Fq⟮x⟯ F]

include hS in
theorem 𝔮_isFactor :
    (𝔮 Fq x P).asIdeal ∈ primesOverFinset (Ideal.span {(x : Fq[x])}) (R Fq x) := by
  have ⟨ht⟩ := ht
  obtain ⟨q, hmem, hq⟩ :=
    exists_mem_factors_of_dvd (a := (span {(x : R Fq x)})) (p := (𝔮 Fq x P).asIdeal)
    (by aesop (add norm [Subtype.ext_iff], safe forward isAlgebraic_zero))
    (irreducible (𝔮 Fq x P)) (by simp_all [x_mem_𝔮])
  simp_all only [factors_eq_normalizedFactors, associated_iff_eq, Multiset.mem_toFinset]
  simpa [associated_iff_eq, map_span] using hmem

end IsFactor

variable [Algebra (RatFunc Fq) F] [FunctionField Fq F] [IsScalarTower Fq (RatFunc Fq) F]
  [ht : Fact (Transcendental Fq x)] [Algebra.IsSeparable Fq⟮x⟯ F]

/-- Round-trip: applying `𝔭` to `(𝔮 P).asIdeal` produces a `HeightOneSpectrum` whose valuation
has `P.valuationSubring` as its valuation subring. -/
@[simp]
private lemma 𝔭_𝔮_valuationSubring (P : Place Fq F)
    [Fact (P.valuationSubring.valuation x < 1)] :
    ((𝔭 Fq x (𝔮 Fq x P).asIdeal (𝔮_isFactor Fq x P)).valuation F).valuationSubring =
      P.valuationSubring := by
  simp [𝔭, 𝔮, IsDiscreteValuationRing.not_a_field P.valuationSubring]

def primesOverFinsetEquivPlaceLtOne :
    primesOverFinset (span {(x : Fq[x])}) (R Fq x) ≃
    {P : Place Fq F |  P.valuationSubring.valuation x < 1 } where
  toFun := fun ⟨y, hy⟩ ↦
    let S := ((𝔭 Fq x y hy).valuation F).valuationSubring
    have hlt : S.valuation x < 1 :=
      (IsEquiv.lt_one_iff_lt_one
        (isEquiv_valuation_valuationSubring _)).mp (𝔭_isZero Fq x y hy)
    have ht : S.valuation.IsTrivialOn Fq := by
      unfold S
      rw [← IsEquiv.isTrivialOn_iff (isEquiv_valuation_valuationSubring _)]
      infer_instance
    ⟨⟨S, inferInstance, ht⟩, hlt⟩
  invFun := fun ⟨P, hP⟩ ↦
    haveI : Fact (P.valuationSubring.valuation x < 1) := ⟨hP⟩
    ⟨(𝔮 Fq x P).asIdeal, 𝔮_isFactor Fq x P⟩
  left_inv y := by
    obtain ⟨y, hy⟩ := y
    simp [𝔭, 𝔮]
  right_inv y := by
    obtain ⟨P, hP⟩ := y
    haveI : Fact (P.valuationSubring.valuation x < 1) := ⟨hP⟩
    apply Subtype.ext
    apply Place.ext
    exact 𝔭_𝔮_valuationSubring Fq x P

@[simp]
lemma primesOverFinsetEquivPlaceLtOne_apply_coe (y : Ideal (R Fq x))
    (hy : y ∈ primesOverFinset (span {(x : Fq[x])}) (R Fq x)) :
    ((primesOverFinsetEquivPlaceLtOne Fq x ⟨y, hy⟩) : Place Fq F).valuationSubring =
      ((𝔭 Fq x y hy).valuation F).valuationSubring := rfl

@[simp]
lemma primesOverFinsetEquivPlaceLtOne_symm_apply_coe (P : Place Fq F)
    (hP : P.valuationSubring.valuation x < 1) :
    haveI : Fact (P.valuationSubring.valuation x < 1) := ⟨hP⟩
    (((primesOverFinsetEquivPlaceLtOne Fq x).symm ⟨P, hP⟩) : Ideal (R Fq x)) =
      (𝔮 Fq x P).asIdeal := rfl

theorem finite_zeros : {P : Place Fq F | P.valuationSubring.valuation x < 1}.Finite :=
  Finite.of_equiv _ (primesOverFinsetEquivPlaceLtOne Fq x)

instance [Fact (Transcendental Fq x)] : Fact (Transcendental Fq x⁻¹) := by
  aesop (add norm [Transcendental, IsAlgebraic.inv_iff])

instance [Algebra.IsSeparable Fq⟮x⟯ F] : Algebra.IsSeparable Fq⟮x⁻¹⟯ F := by
  rw [adjoin_eq_adjoin_inv, inv_inv]
  infer_instance

open IntermediateField Set

theorem finite_poles : {P : Place Fq F | 1 < P.valuationSubring.valuation x}.Finite := by
  have := Finite.of_equiv _ (primesOverFinsetEquivPlaceLtOne Fq x⁻¹)
  simp_rw [← Valuation.one_lt_val_iff (x := x) _ (ht.out.ne_zero)] at this
  exact this

/-- Zeros: places where `x` has valuation `< 1`. -/
def Place.zeros : Finset (Place Fq F) := (finite_zeros Fq x).toFinset

/-- Poles: places where `x` has valuation `> 1`. -/
def Place.poles : Finset (Place Fq F) := (finite_poles Fq x).toFinset

open Classical in
/-- Support: places where `x` has non-unit valuation. -/
def Place.support : Finset (Place Fq F) := Place.zeros Fq x ∪ Place.poles Fq x

@[simp]
theorem Place.mem_zeros_iff {w : Place Fq F} :
    w ∈ Place.zeros Fq x ↔ w.valuationSubring.valuation x < 1 := by
  simp [Place.zeros]

@[simp]
theorem Place.mem_poles_iff {w : Place Fq F} :
    w ∈ Place.poles Fq x ↔ 1 < w.valuationSubring.valuation x := by
  simp [Place.poles]

@[simp]
theorem Place.mem_support_iff {w : Place Fq F} :
    w ∈ Place.support Fq x ↔ w.valuationSubring.valuation x ≠ 1 := by
  classical
  simp only [Place.support, Finset.mem_union, Place.mem_zeros_iff, Place.mem_poles_iff]
  exact lt_or_lt_iff_ne

open Classical in
theorem Place.zeros_union_poles_eq_support :
    Place.zeros Fq x ∪ Place.poles Fq x = Place.support Fq x := rfl

theorem Place.zeros_disjoint_poles : Disjoint (Place.zeros Fq x) (Place.poles Fq x) := by
  classical
  rw [Finset.disjoint_left]
  intro w hz hp
  simp only [Place.mem_zeros_iff] at hz
  simp only [Place.mem_poles_iff] at hp
  exact lt_asymm hz hp

theorem Place.poles_eq_zeros_inv : Place.poles Fq x = Place.zeros Fq x⁻¹ := by
    ext w
    simp [Valuation.one_lt_val_iff _ ht.out.ne_zero]

end RosenPartOne

section RosenPartTwo

variable (Fq : Type*) [Field Fq] {F : Type*} [Field F] [Algebra Fq F]
variable (x : F) [ht : Fact (Transcendental Fq x)]
open IntermediateField Algebra ValuationSubring Valuation
open algebraAdjoinAdjoin UniqueFactorizationMonoid

section HeightOneSpectrum

variable [Algebra (RatFunc Fq) F] [FunctionField Fq F] [IsScalarTower Fq (RatFunc Fq) F]
  [Algebra.IsSeparable Fq⟮x⟯ F]

open  IsDedekindDomain IsDedekindDomain.HeightOneSpectrum

instance : IsDedekindDomain (R Fq x) := integralClosure.isDedekindDomain Fq[x] Fq⟮x⟯ F
local instance : FiniteDimensional Fq⟮x⟯ F :=
  FunctionField.finiteDimensional_of_adjoin_transcendental ht.out
instance : Algebra.IsAlgebraic Fq[x] F :=
  have := IsLocalization.isAlgebraic Fq⟮x⟯ (nonZeroDivisors Fq[x])
  Algebra.IsAlgebraic.trans Fq[x] Fq⟮x⟯ F
instance : IsFractionRing (R Fq x) F := integralClosure.isFractionRing_of_algebraic (by simp)
instance : Algebra Fq[x] ↥(R Fq x) := Subalgebra.algebra' _
instance : IsScalarTower Fq[x] (↥(R Fq x)) F :=
  IsScalarTower.of_algebraMap_smul fun _ ↦ congrFun rfl
instance : IsIntegralClosure (↥(R Fq x)) Fq[x] F := by
  unfold R
  change IsIntegralClosure (integralClosure Fq[x] F) Fq[x] F
  exact integralClosure.isIntegralClosure Fq[x] F

instance : Algebra.IsIntegral Fq[x] ↥(R Fq x) :=
  IsIntegralClosure.isIntegral_algebra Fq[x] F

variable (w : HeightOneSpectrum (R Fq x))

lemma under_w_eq_span_x
    (hw : w.asIdeal ∈ primesOverFinset (Ideal.span {(x : Fq[x])}) (R Fq x)) :
    (under Fq[x] w).asIdeal = Ideal.span {(x : Fq[x])} := by
  replace hw : w.asIdeal ∣ Ideal.span {(x : R Fq x)} := by
    simpa [Ideal.map_span] using dvd_of_mem_factors (Multiset.mem_toFinset.mp hw)
  rw [Ideal.dvd_span_singleton] at hw
  have h_max : (Ideal.span {(x : Fq[x])}).IsMaximal := by
    apply Ideal.IsPrime.isMaximal
    · apply adjoin_transcendental_self_isPrime
    · simp [Subtype.ext_iff, ht.out.ne_zero]
  have h_proper : (under Fq[x] w).asIdeal ≠ ⊤ := Ideal.IsPrime.ne_top'
  exact (Ideal.IsMaximal.eq_of_le h_max h_proper (by aesop)).symm

open WithZero in
-- Step 1b: The valuation of x at the base prime is exactly 1 (additively),
-- which is Multiplicative.ofAdd (-1 : ℤ) in the valuation group.
lemma under_w_intValuation_x
    (hw : w.asIdeal ∈ primesOverFinset (Ideal.span {(x : Fq[x])}) (R Fq x)) :
    ((under Fq[x] w).valuation Fq⟮x⟯) (algebraMap Fq[x] Fq⟮x⟯ x) = exp (-1 : ℤ) := by
  rw [HeightOneSpectrum.valuation_of_algebraMap]
  have h_span_eq : Ideal.span {(x : Fq[x])} = (under Fq[x] w).asIdeal :=
    (under_w_eq_span_x Fq x w hw).symm
  have h_span_ne_bot : (x : Fq[x]) ≠ 0 := by
    simpa [Subtype.ext_iff] using ht.out.ne_zero
  unfold intValuation intValuationDef
  simp only [under_asIdeal, WithZero.exp_neg, coe_mk, MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk,
    Int.reduceNeg]
  rw [h_span_eq]
  rw [if_neg h_span_ne_bot]
  simp only [under_asIdeal, inv_inj]
  rw [Associates.count_self ?_]
  · rfl
  · simp only [Associates.irreducible_mk]
    exact irreducible (under Fq[x] w)

-- Step 1: The additive valuation of x at w is the ramification index.
-- This follows from your `valuation_comap` lemma by evaluating at the uniformizer.
open WithZero in
lemma val_eq_ramificationIdx (w : HeightOneSpectrum (R Fq x))
  (hw : w.asIdeal ∈ primesOverFinset (Ideal.span {(x : Fq[x])}) (R Fq x)) :
    w.valuation F x = exp (- Ideal.ramificationIdx (under Fq[x] w).asIdeal w.asIdeal : ℤ) := by
  change (HeightOneSpectrum.valuation F w) (algebraMap Fq⟮x⟯ F (algebraMap Fq[x] _ x : Fq⟮x⟯))
    = exp (- (under Fq[x] w).asIdeal.ramificationIdx w.asIdeal : ℤ)
  rw [← valuation_comap Fq[x] Fq⟮x⟯, under_w_intValuation_x _ _ _ hw]
  simp

instance : Algebra (R Fq x) (w.valuation F).valuationSubring := by
  refine (Subring.inclusion (fun y hy ↦ ?_)).toAlgebra
  simp only [mem_toSubring, mem_valuationSubring_iff]
  apply IsDedekindDomain.HeightOneSpectrum.valuation_le_one w (⟨y, hy⟩ : R Fq x)
-- TODO: PR this
instance : IsLocalization.AtPrime (w.valuation F).valuationSubring w.asIdeal := by
  have hEq := valuationSubringAtPrime_eq_valuationSubring w (K := F)
  have h2 : IsLocalization.AtPrime (valuationSubringAtPrime F w) w.asIdeal :=
    Localization.subalgebra.isLocalization_ofField _ _ _
  let hEquiv : valuationSubringAtPrime F w ≃+* (w.valuation F).valuationSubring :=
    RingEquiv.subringCongr (by grind) -- TODO : PR Unify?
    -- Note this name is really annoying to find...
    -- (Compared to say Subalgebra.equivOfEq)
  apply (IsLocalization.isLocalization_iff_of_ringEquiv _ hEquiv).mp h2

open Module in
-- TODO : Have `Valuation.deg = ValuationSubring.deg v.valuationSubring = ...`
-- Step 2: The degree of the place (residue field degree over F) equals the inertia degree.
-- Since A/p is canonically isomorphic to F, the extension degree [B/w : F] is exactly [B/w : A/p].
lemma deg_place_eq_inertiaDeg (w : HeightOneSpectrum (R Fq x))
  (hw : w.asIdeal ∈ primesOverFinset (Ideal.span {(x : Fq[x])}) (R Fq x)) :
    Valuation.degree Fq (w.valuation F).valuationSubring =
      Ideal.inertiaDeg (under Fq[x] w).asIdeal w.asIdeal := by
  have h_lhs : Valuation.degree Fq (w.valuation F).valuationSubring =
      finrank Fq (↥(R Fq x) ⧸ w.asIdeal) := by
    apply LinearEquiv.finrank_eq
    symm
    -- need to fix this in Mathlib there is an AlgEquiv just for powers only
    -- In PR #39287
    have hlEquiv : (R Fq x ⧸ w.asIdeal) ≃ₐ[Fq] (w.valuation F).valuationSubring
        ⧸ IsLocalRing.maximalIdeal (w.valuation F).valuationSubring := by
      apply AlgEquiv.ofRingEquiv (R := Fq) (f := IsLocalization.AtPrime.equivQuotMaximalIdeal
        (p := w.asIdeal) (R := ↥(R Fq x)) (w.valuation F).valuationSubring)
      sorry
    exact hlEquiv.toLinearEquiv
  rw [h_lhs]
  have : w.asIdeal.LiesOver (under Fq[x] w).asIdeal :=
    (Ideal.liesOver_iff w.asIdeal (under Fq[x] w).asIdeal).mpr rfl
  rw [Ideal.inertiaDeg_algebraMap]
  have h_base_deg : finrank Fq (Fq[x] ⧸ (under Fq[x] w).asIdeal) = 1 := by
    rw [under_w_eq_span_x _ _ _ hw, LinearEquiv.finrank_eq (N := Fq), finrank_self]
    sorry -- This was in PrimeDegreeFinite at some point...
  have h_max_under : (under Fq[x] w).asIdeal.IsMaximal := isMaximal (under Fq[x] w)
  let : Field (Fq[x] ⧸ (under Fq[x] w).asIdeal) := Ideal.Quotient.field (under Fq[x] w).asIdeal
  have : IsScalarTower Fq (Fq[x] ⧸ (under Fq[x] w).asIdeal) (↥(R Fq x) ⧸ w.asIdeal) :=
    IsScalarTower.of_algebraMap_eq (congrFun rfl)
  rw [← finrank_mul_finrank _ (Fq[x] ⧸ (under Fq[x] w).asIdeal), h_base_deg]
  simp

end HeightOneSpectrum

section formula

variable (S : ValuationSubring F) [IsDiscreteValuationRing S]

-- TODO : PR
instance : IsRankOneDiscrete S.valuation := by
  apply Valuation.isRankOneDiscrete_of_isEquiv (hv := IsDiscreteValuationRing.isRankOneDiscrete S F)
  -- This part needs to be PRed
  rw [isEquiv_iff_valuationSubring ((IsDiscreteValuationRing.maximalIdeal S).valuation F)
      S.valuation]
  apply ValuationSubring.toSubring_injective
  ext
  simp [← IsDiscreteValuationRing.map_algebraMap_eq_valuationSubring]

open WithZero

variable [Algebra (RatFunc Fq) F] [FunctionField Fq F] [IsScalarTower Fq (RatFunc Fq) F]
  [Algebra.IsSeparable Fq⟮x⟯ F]

/-- The zeros of `x` (as `Place`s) are in bijection with the primes of `R Fq x` lying over
`Ideal.span {(x : Fq[x])}`. -/
noncomputable def Place.zerosEquivFactors :
    Place.zeros Fq x ≃ primesOverFinset (Ideal.span {(x : Fq[x])}) (R Fq x) :=
  (Equiv.subtypeEquivRight (fun w => Place.mem_zeros_iff (Fq := Fq) (x := x) (w := w))).trans
    (primesOverFinsetEquivPlaceLtOne Fq x).symm

@[simp]
lemma Place.zerosEquivFactors_apply_coe (w : Place Fq F) (hw : w ∈ Place.zeros Fq x) :
    haveI : Fact (w.valuationSubring.valuation x < 1) :=
      ⟨(Place.mem_zeros_iff (Fq := Fq) (x := x) (w := w)).mp hw⟩
    ((Place.zerosEquivFactors Fq x ⟨w, hw⟩) : Ideal (R Fq x)) =
      (𝔮 Fq x w).asIdeal := rfl

theorem Place.valuation_pow_degree_finite : Function.HasFiniteMulSupport fun w : Place Fq F ↦
    w.valuationSubring.valuation.normalized x ^ degree Fq w.valuationSubring := by
  apply Set.Finite.subset (Place.support Fq x).finite_toSet
  intro w hw
  simp only [Function.mem_mulSupport] at hw
  rw [Finset.mem_coe, Place.mem_support_iff]
  intro hv
  apply hw
  have : w.valuationSubring.valuation.normalized x = 1 :=
    (Valuation.IsEquiv.normalized w.valuationSubring.valuation).eq_one_iff_eq_one.mp hv
  rw [this]
  simp

/-- Bridge: the per-term value `(normalized x)^deg` computed on the `Place` side equals the
analogous expression computed on the corresponding `HeightOneSpectrum` side. This packages the
two facts `w.valuationSubring = (q.valuation F).valuationSubring` and
`w.valuationSubring.valuation.normalized x = q.valuation F x` into a single equality of full
expressions. -/
private lemma Place.zeros_term_eq_heightOne (w : Place Fq F) (hw : w ∈ Place.zeros Fq x) :
    (w.valuationSubring.valuation.normalized x) ^ (Valuation.degree Fq w.valuationSubring) =
    ((𝔭 Fq x ((Place.zerosEquivFactors Fq x) ⟨w, hw⟩).val
        ((Place.zerosEquivFactors Fq x) ⟨w, hw⟩).property).valuation F x) ^
      Valuation.degree Fq ((𝔭 Fq x ((Place.zerosEquivFactors Fq x) ⟨w, hw⟩).val
        ((Place.zerosEquivFactors Fq x) ⟨w, hw⟩).property).valuation F).valuationSubring := by
  set P : Ideal (R Fq x) := ((Place.zerosEquivFactors Fq x) ⟨w, hw⟩).val with hP_def
  have hP_mem : P ∈ primesOverFinset (Ideal.span {(x : Fq[x])}) (R Fq x) :=
    ((Place.zerosEquivFactors Fq x) ⟨w, hw⟩).property
  set q : IsDedekindDomain.HeightOneSpectrum (R Fq x) := 𝔭 Fq x P hP_mem with hq_def
  -- The Place's valuation subring is the same as `q`'s, by the `𝔭 ∘ 𝔮` round-trip.
  haveI : Fact (w.valuationSubring.valuation x < 1) :=
    ⟨(Place.mem_zeros_iff (Fq := Fq) (x := x) (w := w)).mp hw⟩
  -- The Place's normalized valuation agrees with `q.valuation F` at `x`.
  have hnorm : w.valuationSubring.valuation.normalized x = q.valuation F x := by
    haveI : w.valuationSubring.valuation.normalized.IsRankOneDiscrete :=
      Valuation.isRankOneDiscrete_of_isEquiv (Valuation.IsEquiv.normalized _) inferInstance
    have h_equiv : w.valuationSubring.valuation.normalized.IsEquiv (q.valuation F) := by
      rw [Valuation.isEquiv_iff_valuationSubring]
      simp only [zerosEquivFactors_apply_coe, 𝔭_𝔮_valuationSubring, q, P]
      rw [← (Valuation.isEquiv_iff_valuationSubring _ _).mp (Valuation.IsEquiv.normalized _)]
      exact ValuationSubring.valuationSubring_valuation w.valuationSubring
    have h_range1 : WithZero.exp (-1 : ℤ) ∈ Set.range w.valuationSubring.valuation.normalized :=
      w.valuationSubring.valuation.normalized_exp_neg_one_mem_range
    have h_range2 : WithZero.exp (-1 : ℤ) ∈ Set.range (q.valuation F) :=
      q.valuation_exists_uniformizer F
    have h_eq : w.valuationSubring.valuation.normalized = q.valuation F :=
      eq_of_valuationSubring_eq_of_mem_range _ _ h_equiv h_range1 h_range2
    rw [h_eq]
  rw [hnorm]
  congr 1
  -- Goal: `Valuation.degree Fq w.valuationSubring =`
  -- `Valuation.degree Fq (q.valuation F).valuationSubring`.
  -- Naive `rw [← hSubring]` fails because `Valuation.degree Fq A` carries a dependent
  -- `[Algebra Fq ↥A]` instance whose type changes when `A` does. Instead, mirror the pattern in
  -- `deg_place_eq_inertiaDeg` / the `IsLocalization.AtPrime` instance: unfold to `Module.finrank`,
  -- and apply `LinearEquiv.finrank_eq` with an iso of residue fields built from the underlying
  -- subring equality via `RingEquiv.subringCongr`.
  change Module.finrank Fq (IsLocalRing.ResidueField w.valuationSubring) =
    Module.finrank Fq (IsLocalRing.ResidueField (q.valuation F).valuationSubring)
  refine LinearEquiv.finrank_eq (R := Fq) ?_
  -- Step 1: `RingEquiv` between carriers via `subringCongr` (uses `hSubring`).
  let e_ring : ↥w.valuationSubring ≃+* ↥(q.valuation F).valuationSubring :=
    RingEquiv.subringCongr (congrArg ValuationSubring.toSubring (by simp [q, P]))
  -- Step 2: push through residue field via `IsLocalRing.ResidueField.mapEquiv`.
  let e_resid : IsLocalRing.ResidueField ↥w.valuationSubring ≃+*
      IsLocalRing.ResidueField ↥(q.valuation F).valuationSubring :=
    IsLocalRing.ResidueField.mapEquiv e_ring
  -- Step 3: promote `e_resid` to an `AlgEquiv` over `Fq`, then convert to `LinearEquiv`.
  -- The algebra compatibility check (`e_resid` commutes with `algebraMap Fq`) reduces to
  -- `e_ring (algebraMap Fq ↥w.vSR r) = algebraMap Fq ↥(q.val F).vSR r`, which holds because
  -- `e_ring` is identity on underlying elements and both algebra maps factor through `Fq → F`.
  exact (AlgEquiv.ofRingEquiv (R := Fq) (f := e_resid) (fun r => rfl)).toLinearEquiv

/-- Per-term identity for the zero side: for `w ∈ Place.zeros Fq x` corresponding to a prime
`P ∈ primesOverFinset (span {(x : Fq[x])}) (R Fq x)` via `Place.zerosEquivFactors`, the contribution
`(normalized x)^deg` equals `exp(-(e_P · f_P))`. -/
private lemma Place.zeros_term_eq_exp (w : Place Fq F) (hw : w ∈ Place.zeros Fq x) :
    (w.valuationSubring.valuation.normalized x) ^ (Valuation.degree Fq w.valuationSubring) =
    WithZero.exp (-(Ideal.ramificationIdx (Ideal.span {(x : Fq[x])})
        ((Place.zerosEquivFactors Fq x) ⟨w, hw⟩).val *
      Ideal.inertiaDeg (Ideal.span {(x : Fq[x])})
        ((Place.zerosEquivFactors Fq x) ⟨w, hw⟩).val : ℤ)) := by
  rw [Place.zeros_term_eq_heightOne Fq x w hw]
  set P : Ideal (R Fq x) := ((Place.zerosEquivFactors Fq x) ⟨w, hw⟩).val with hP_def
  have hP_mem : P ∈ primesOverFinset (Ideal.span {(x : Fq[x])}) (R Fq x) :=
    ((Place.zerosEquivFactors Fq x) ⟨w, hw⟩).property
  set q : IsDedekindDomain.HeightOneSpectrum (R Fq x) := 𝔭 Fq x P hP_mem with hq_def
  have hq_mem : q.asIdeal ∈ primesOverFinset (Ideal.span {(x : Fq[x])}) (R Fq x) := hP_mem
  rw [val_eq_ramificationIdx Fq x q hq_mem,
      deg_place_eq_inertiaDeg Fq x q hq_mem,
      under_w_eq_span_x Fq x q hq_mem,
      show q.asIdeal = P from rfl,
      ← WithZero.exp_nsmul]
  congr 1
  ring

/-- Helper: the product over a finset of `exp(-n_i)` equals `exp(-∑ n_i)`. -/
private lemma WithZero.prod_exp_neg {α : Type*} (s : Finset α) (f : α → ℤ) :
    ∏ i ∈ s, WithZero.exp (-(f i)) = WithZero.exp (-(∑ i ∈ s, f i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.prod_insert hat, ih, Finset.sum_insert hat, neg_add, WithZero.exp_add]

/-- The product of `(normalized x)^deg` over zeros of `x` equals `exp(-[Fq⟮x⟯ : F])`.
This is the zero-side of the product formula: combine `val_eq_ramificationIdx`
(giving `exp(-e_p)` per factor) and `deg_place_eq_inertiaDeg` (giving `f_p` per factor)
via `Place.zerosEquivFactors`, then collapse `∏ exp(-(e·f)) = exp(-∑ e·f)` and apply
`Ideal.sum_ramification_inertia` to identify `∑ e·f = [Fq⟮x⟯ : F]`. -/
private lemma Place.prod_zeros_eq :
    ∏ w ∈ Place.zeros Fq x,
      (w.valuationSubring.valuation.normalized x) ^ (Valuation.degree Fq w.valuationSubring) =
    WithZero.exp (- (Module.finrank Fq⟮x⟯ F : ℤ)) := by
  -- Step 1: transport the product to one over `primesOverFinset` via `Place.zerosEquivFactors`,
  -- rewriting each term to `exp(-(e_P · f_P))` using `Place.zeros_term_eq_exp`.
  have step1 :
      ∏ w ∈ Place.zeros Fq x,
        (w.valuationSubring.valuation.normalized x) ^ (Valuation.degree Fq w.valuationSubring) =
      ∏ P ∈ primesOverFinset (Ideal.span {(x : Fq[x])}) (R Fq x),
        WithZero.exp (-(Ideal.ramificationIdx (Ideal.span {(x : Fq[x])}) P *
          Ideal.inertiaDeg (Ideal.span {(x : Fq[x])}) P : ℤ)) := by
    rw [← Finset.prod_attach (Place.zeros Fq x), ← Finset.prod_attach
      (primesOverFinset (Ideal.span {(x : Fq[x])}) (R Fq x))]
    exact Fintype.prod_equiv (Place.zerosEquivFactors Fq x) _ _ fun ⟨w, hw⟩ =>
      Place.zeros_term_eq_exp Fq x w hw
  rw [step1]
  -- Step 2: ∏ exp(-(e · f)) = exp(-∑ e · f)
  rw [WithZero.prod_exp_neg]
  -- Step 3: apply `Ideal.sum_ramification_inertia` to identify the sum with `finrank`.
  -- TODO : Prove these in Adjoin.Transcendental
  have hp_ne_bot : Ideal.span {(x : Fq[x])} ≠ ⊥ := by simpa [Subtype.ext_iff] using ht.out.ne_zero
  have hp_max : (Ideal.span {(x : Fq[x])}).IsMaximal :=
    Ideal.IsPrime.isMaximal (adjoin_transcendental_self_isPrime x) hp_ne_bot
  have hModuleFinite : Module.Finite Fq[x] (R Fq x) := IsIntegralClosure.finite Fq[x] Fq⟮x⟯ F _
  congr 1
  rw [neg_inj]
  exact_mod_cast Ideal.sum_ramification_inertia (R Fq x) Fq⟮x⟯ F hp_ne_bot

/-- The product of `(normalized x)^deg` over poles of `x` equals `exp([Fq⟮x⁻¹⟯ : F])`.
Mirror of `prod_zeros_eq`: poles of `x` are zeros of `x⁻¹` (in the integral closure of
`Fq[x⁻¹]`), and at each such place `normalized x = (normalized x⁻¹)⁻¹`, so the per-term
exponent flips sign. -/
private lemma Place.prod_poles_eq :
    ∏ w ∈ Place.poles Fq x,
      (w.valuationSubring.valuation.normalized x) ^ (Valuation.degree Fq w.valuationSubring) =
    WithZero.exp ((Module.finrank Fq⟮x⟯ F : ℤ)) := by
  rw [Place.poles_eq_zeros_inv]
  have hterm : ∀ w : Place Fq F,
      (w.valuationSubring.valuation.normalized x) ^ (Valuation.degree Fq w.valuationSubring) =
      ((w.valuationSubring.valuation.normalized x⁻¹) ^
      (Valuation.degree Fq w.valuationSubring))⁻¹ := by
    simp
  simp_rw [hterm, Finset.prod_inv_distrib, Place.prod_zeros_eq Fq x⁻¹, ← WithZero.exp_neg, neg_neg]
  rw [← adjoin_eq_adjoin_inv]

open Classical in
/-- **The product formula** for a function field `F` over `Fq`: for any non-zero `x : F`, the
product of `(|x|_w)^(deg w)` over all places of `F` (trivial on `Fq`) equals `1`. -/
theorem Place.prod_normalized_eq_one :
    (∏ᶠ w : Place Fq F, (w.valuationSubring.valuation.normalized x)
        ^ (Valuation.degree Fq w.valuationSubring)) = 1 := by
  rw [finprod_eq_prod_of_mulSupport_subset _
          (s := Place.support Fq x) (by
            intro w hw
            rw [Finset.mem_coe, Place.mem_support_iff]
            intro hv
            apply hw
            change w.valuationSubring.valuation.normalized x ^ _ = 1
            rw [(Valuation.IsEquiv.normalized w.valuationSubring.valuation).eq_one_iff_eq_one.mp hv]
            simp)]
  simp [← Place.zeros_union_poles_eq_support, Finset.prod_union (Place.zeros_disjoint_poles Fq x),
    Place.prod_zeros_eq Fq x, Place.prod_poles_eq Fq x]

-- TODO:
-- Note : We are missing the case where `x` is a unit.
-- For the theorem, I believe we need some hypothesis like `IsIntegrallyClosedIn Fq F`.


end formula

end RosenPartTwo

open MonoidWithZeroHom NNReal Valuation

section Preliminaries

namespace Valuation

variable {R Γ₀ : Type*} [Ring R] [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation R Γ₀)

-- NOTE: Use the one in Mathlib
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

-- Use `ValuationSubring`?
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

-- `∏_f (v.normalized x : ℤᵐ⁰) ^ n`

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
