/-
Copyright (c) 2026 María Inés de Frutos-Fernández, Xavier Généreux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: María Inés de Frutos-Fernández, Xavier Généreux
-/
import DrinfeldModules.ForMathlib.RingTheory.Adjoin.Polynomial.Transcendental
import DrinfeldModules.ForMathlib.RingTheory.DedekindDomain.ComapMaximalIdeal
import DrinfeldModules.ForMathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.NumberTheory.FunctionField

/-!
# The Support of a Place

function field, places, support

## Declaration of AI use
In this file, Xavier Généreux used the following tool(s):
`Claude Opus 4.7 / 4.8 (agent)`, closely supervised: prototyped the equiv lemmas.
-/

noncomputable section

/-
Notes:
- Given that [ht : Fact (Transcendental k x)] we can show `IsDedekindDomain k[x]` and
  then `IsDedekindDomain (R k x)`.

  When #38723 is merged I will update #37723 to also include `EuclideanDomain k[x]` which
  will give us what we need.
  Question: Should Transcendental be a class?
-/

/- ### A note about assumptions

In our applications, we are missing some results to attain full generality.

1. The integral closure of a `Fq[x]` is a Dedekind domain (Krull–Akizuki).

2. The theorem `Ideal.sum_ramification_inertia` requires `Module.Finite k[x] (R k x)`
  (E. Noether's finiteness of integral closures).

If we assume `[Algebra.IsSeparable k⟮x⟯ F]`, we get
1. `integralClosure.isDedekindDomain`
2. `IsIntegralClosure.finite`

The other option, which we follow, is to simply assume 2, i.e.,
`[h : ∀ x : F, Module.Finite k[x] (integralClosure k[x] F)]`
We can then deduce 1. via `IsDedekindDomain.of_finite`.
-/

variable (k : Type*) [Field k] {F : Type*} [Field F] [Algebra k F] (x : F)

open Algebra Ideal IntermediateField algebraAdjoinAdjoin UniqueFactorizationMonoid
  Valuation ValuationSubring

section integralClosure

/-- Notation for the integral closure of `k[X]` in `F`, as a subring. -/
abbrev R : Subring F := (integralClosure k[x] F).toSubring

instance : Algebra k (R k x) := (integralClosure k[x] F).algebra'

lemma Algebra.adjoin_singleton_isIntegral : IsIntegral k[x] x := by
  change IsIntegral k[x] (algebraMap k[x] F x)
  exact isIntegral_algebraMap

theorem mem_integralClosure_adjoin : x ∈ integralClosure k[x] F := by
  simp [mem_integralClosure_iff, Algebra.adjoin_singleton_isIntegral]

instance : CoeDep F x (R k x) where coe := ⟨x, mem_integralClosure_adjoin k x⟩

instance : Algebra k[x] (R k x) := Subalgebra.algebra' _

instance : FaithfulSMul k[x] (R k x) :=
  (faithfulSMul_iff_algebraMap_injective ..).mpr fun _ _ h ↦
    Subtype.val_injective (congrArg Subtype.val h :)

instance : IsScalarTower k (R k x) F := .of_algebraMap_eq (congrFun rfl)

instance : IsScalarTower k[x] (R k x) F :=
  IsScalarTower.of_algebraMap_smul fun _ ↦ congrFun rfl

instance : IsIntegralClosure (R k x) k[x] F := integralClosure.isIntegralClosure k[x] F

instance : Algebra.IsIntegral k[x] (R k x) := IsIntegralClosure.isIntegral_algebra k[x] F

variable [Algebra (RatFunc k) F] [FunctionField k F] [IsScalarTower k (RatFunc k) F]
  [ht : Fact (Transcendental k x)]

instance : FiniteDimensional k⟮x⟯ F :=
  FunctionField.finiteDimensional_of_adjoin_transcendental ht.out

instance : Algebra.IsAlgebraic k[x] F :=
  have := IsLocalization.isAlgebraic k⟮x⟯ (nonZeroDivisors k[x])
  Algebra.IsAlgebraic.trans k[x] k⟮x⟯ F

instance : IsFractionRing (R k x) F := integralClosure.isFractionRing_of_algebraic (by simp)

variable [h : ∀ x : F, Module.Finite k[x] (integralClosure k[x] F)]

instance : IsDedekindDomain (R k x) := IsDedekindDomain.of_finite k[x] k⟮x⟯ F (R k x)

end integralClosure

/-! ### Prime factors of the ideal `(x)` are the primes containing `x`. -/

open IsDedekindDomain HeightOneSpectrum

section Containing

variable [Algebra (RatFunc k) F] [FunctionField k F] [IsScalarTower k (RatFunc k) F]
  [h : ∀ x : F, Module.Finite k[x] (integralClosure k[x] F)] [ht : Fact (Transcendental k x)]

/-- Prime ideals in the integral closure over `span {(x : k[x])}` are non zero primes. -/
def 𝔭 (p : IsDedekindDomain.primesOverFinset (span {(x : k[x])}) (R k x)) :
    IsDedekindDomain.HeightOneSpectrum (R k x) :=
  .ofPrime (prime_of_factor p.val (Multiset.mem_toFinset.mp p.property))

@[simp]
lemma 𝔭_asIdeal (p : IsDedekindDomain.primesOverFinset (span {(x : k[x])}) (R k x)) :
    (𝔭 k x p).asIdeal = p := rfl

theorem mem_primesOverFinset_span_iff (p : HeightOneSpectrum (R k x)) :
    p.asIdeal ∈ IsDedekindDomain.primesOverFinset (span {(x : k[x])}) (R k x) ↔
      (x : R k x) ∈ p.asIdeal := by
  refine ⟨fun hp ↦ by simpa [map_span] using! dvd_of_mem_factors (Multiset.mem_toFinset.mp hp),
    fun hdvd ↦ ?_⟩
  simp only [Multiset.mem_toFinset, factors_eq_normalizedFactors, map_span, Set.image_singleton]
  rw [Ideal.mem_normalizedFactors_iff]
  · exact ⟨p.isPrime, by simpa⟩
  · rw [Ne, Ideal.span_singleton_eq_bot]
    simpa [Subtype.ext_iff] using ht.out.ne_zero

end Containing

section LE

variable {P : Place k F}

theorem adjoin_le_valuationSubring (hx : P.valuation x ≤ 1) :
    k[x].toSubring ≤ P.toValuationSubring.toSubring := by
  apply adjoin_singleton_le (S := P.toSubalgebra)
  simp [P.mem_toSubalgebra_iff_mem_toValuationSubring, ← valuation_le_one_iff, hx]

theorem R_le_valuationSubring (hx : P.valuation x ≤ 1) :
    R k x ≤ P.toValuationSubring.toSubring := by
  have : IsIntegrallyClosedIn P.toValuationSubring.toSubring F :=
    IsIntegralClosure.of_isIntegrallyClosed P P F
  rw [Subring.integralClosure_le_iff]
  intro y
  simp only [Subalgebra.algebraMap_apply, mem_toSubring]
  exact adjoin_le_valuationSubring k x hx (by aesop)

end LE

section Equiv

variable [Algebra (RatFunc k) F] [FunctionField k F] [IsScalarTower k (RatFunc k) F]
  [h : ∀ x : F, Module.Finite k[x] (integralClosure k[x] F)] [ht : Fact (Transcendental k x)]

/-- The correspondence between the primes of `R k x` above `(x)` and the
  height one prime ideals of `R k x` containing `x`. -/
def primesOverFinsetEquivContaining :
    (IsDedekindDomain.primesOverFinset (span {(x : k[x])}) (R k x)) ≃
      {p : HeightOneSpectrum (R k x) // (x : (R k x)) ∈ p.asIdeal} where
  toFun p     := ⟨𝔭 k x p, (mem_primesOverFinset_span_iff k x (𝔭 k x p)).mp p.property⟩
  invFun p    := ⟨p.val.asIdeal, (mem_primesOverFinset_span_iff k x p.val).mpr p.property⟩
  left_inv _  := rfl
  right_inv _ := rfl

/-- The correspondence between the primes of `R k x` above `(x)` and the
  places `P : Place k F` with `P.valuation x < 1`. -/
def primesOverFinsetEquivPlaceLtOne :
    IsDedekindDomain.primesOverFinset (span {(x : k[x])}) (R k x) ≃
      {P : Place k F | P.valuation x < 1} :=
  (primesOverFinsetEquivContaining k x).trans <|
  (Place.equivHeightOneSpectrumLtOne k (x : R k x)).symm.trans <|
  .subtypeEquivRight fun _ ↦
    ⟨fun h ↦ h.2, fun h ↦ ⟨fun s ↦ R_le_valuationSubring k x h.le s.property, h⟩⟩

@[simp]
lemma primesOverFinsetEquivPlaceLtOne_apply_coe
    (y : IsDedekindDomain.primesOverFinset (span {(x : k[x])}) (R k x)) :
    ((primesOverFinsetEquivPlaceLtOne k x y) : Place k F).toValuationSubring =
      ((𝔭 k x y).valuation F).valuationSubring := rfl

@[simp]
lemma primesOverFinsetEquivPlaceLtOne_symm_apply_coe (P : Place k F)
    (hP : P.valuation x < 1) :
    (((primesOverFinsetEquivPlaceLtOne k x).symm ⟨P, hP⟩ :
        IsDedekindDomain.primesOverFinset (span {(x : k[x])}) (R k x)) : Ideal (R k x)) =
      (P.toValuationSubring.comapMaximalIdeal
        (fun s ↦ R_le_valuationSubring k x hP.le s.property)).asIdeal := rfl

end Equiv

section Support

variable {x} [Algebra (RatFunc k) F] [FunctionField k F] [IsScalarTower k (RatFunc k) F]
  [h : ∀ x : F, Module.Finite k[x] (integralClosure k[x] F)]

theorem finite_zeros (hx : x ≠ 0) : {P : Place k F | P.valuation x < 1}.Finite := by
  by_cases ht : Transcendental k x
  · have : Fact (Transcendental k x) := ⟨ht⟩
    exact Finite.of_equiv _ (primesOverFinsetEquivPlaceLtOne k x)
  · simp only [Transcendental, not_not] at ht
    convert Set.finite_empty using 1
    ext P
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
    apply le_of_eq
    contrapose! ht
    exact Valuation.transcendental_of_ne_one k x hx ht.symm

variable (x) in
theorem finite_poles : {P : Place k F | 1 < P.valuation x}.Finite := by
  by_cases ht : Transcendental k x
  · have : Fact (Transcendental k x⁻¹) := ⟨by rwa [Transcendental, IsAlgebraic.inv_iff]⟩
    have := Finite.of_equiv _ (primesOverFinsetEquivPlaceLtOne k x⁻¹)
    simp_rw [← Valuation.one_lt_val_iff (x := x) _ (ht.ne_zero)] at this
    exact this
  · by_cases hx : x = 0
    · simp [hx]
    simp only [Transcendental, not_not] at ht
    convert Set.finite_empty using 1
    ext P
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
    apply le_of_eq
    contrapose! ht
    exact Valuation.transcendental_of_ne_one k x hx ht

namespace Place

variable (hx : x ≠ 0)

/-- Zeros: places where `x` has valuation `< 1`. -/
def zeros : Finset (Place k F) := (finite_zeros k hx).toFinset

variable (x) in
/-- Poles: places where `x` has valuation `> 1`. -/
def poles : Finset (Place k F) := (finite_poles k x).toFinset

open Classical in
/-- Support: places where `x` has non-unit valuation. -/
def support : Finset (Place k F) := zeros k hx ∪ poles k x

@[simp, grind =]
theorem mem_zeros_iff {w : Place k F} :
    w ∈ zeros k hx ↔ w.valuation x < 1 := by
  simp [zeros]

@[simp, grind =]
theorem mem_poles_iff {w : Place k F} :
    w ∈ poles k x ↔ 1 < w.valuation x := by
  simp [poles]

@[simp]
theorem mem_support_iff {w : Place k F} :
    w ∈ support k hx ↔ w.valuation x ≠ 1 := by
  simp [support]

open Classical in
theorem zeros_union_poles_eq_support :
    zeros k hx ∪ poles k x = support k hx := rfl

theorem zeros_disjoint_poles : Disjoint (zeros k hx) (poles k x) := by
  grind [Finset.disjoint_left]

theorem poles_eq_zeros_inv : poles k x = zeros k (x := x⁻¹) (by simp [hx]) := by
  ext w
  simp [Valuation.one_lt_val_iff _ hx]

end Place

end Support
