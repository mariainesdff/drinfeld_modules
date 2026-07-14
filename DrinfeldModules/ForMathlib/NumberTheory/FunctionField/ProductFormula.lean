/-
Copyright (c) 2026 María Inés de Frutos-Fernández, Xavier Généreux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: María Inés de Frutos-Fernández, Xavier Généreux
-/
import DrinfeldModules.ForMathlib.Algebra.GroupWithZero.WithZero
import DrinfeldModules.ForMathlib.FieldTheory.IntermediateField.Adjoin.Defs
import DrinfeldModules.ForMathlib.NumberTheory.FunctionField.Rosen.PrimeDegreeFinite
import DrinfeldModules.ForMathlib.RingTheory.Adjoin.Polynomial.Transcendental
import DrinfeldModules.ForMathlib.RingTheory.DedekindDomain.ComapMaximalIdeal
import DrinfeldModules.ForMathlib.RingTheory.DedekindDomain.IntegralClosure
import DrinfeldModules.ForMathlib.RingTheory.Valuation.Discrete.Normalized
import DrinfeldModules.FromFLT.DedekindDomain.IntegralClosure
import Mathlib.NumberTheory.RamificationInertia.Basic
import Mathlib.RingTheory.Valuation.Discrete.IsDiscreteValuationRing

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

/-
TODO :
- Clean-up proofs

Notes:
- Given that [ht : Fact (Transcendental k x)] we can show `IsDedekindDomain k[x]` and
  then `IsDedekindDomain (R k x)`.

  When #38723 is merged I will update #37723 to also include `EuclideanDomain k[x]` which
  will give us what we need.
  Question: Should Transcendental be a class?

- I have some private definitions for this file - they are just to make the proof of
  `primesOverFinsetEquivPlaceLtOne` a bit more convient - they should not be exported.
- In general I think most of the proof should be private and the theorem (the equivalence) public.

-/

/- ### A note about assumptions
In our applications, we are missing some results to attain full generality.

1. The integral closure of a `Fq[x]` is a Dedekind domain (Krull–Akizuki).

2. The theorem `Ideal.sum_ramification_inertia` requires `Module.Finite k[x] (R k x)`
   (E. Noether's finiteness of integral closures).

If we assume `[Algebra.IsSeparable k⟮x⟯ F]`, we get
1. `integralClosure.isDedekindDomain`
2. `IsIntegralClosure.finite`

The other option is to simply assume 2. `[h : ∀ x : F, Module.Finite k[x] (integralClosure k[x] F)]`
We can then deduce 1. via `IsDedekindDomain.of_finite`.
-/

section IsTrivialOn

variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
variable {F k : Type*} [Field F] [CommRing k] [Algebra k F]
variable (v : Valuation F Γ) [v.IsTrivialOn k]

instance : Algebra k v.valuationSubring := by
  apply ((algebraMap k F).codRestrict v.valuationSubring ?_).toAlgebra
  simp

end IsTrivialOn

section ProductFormula

variable (k : Type*) [Field k] {F : Type*} [Field F] [Algebra k F]
variable (x : F)

open IntermediateField Algebra ValuationSubring Valuation
open Ideal algebraAdjoinAdjoin UniqueFactorizationMonoid

section integralClosure

-- This might not be necessary.
private abbrev R : Subring F := (integralClosure k[x] F).toSubring

instance : Algebra k (R k x) := (integralClosure k[x] F).algebra'

theorem mem_integralClosure_adjoin : x ∈ integralClosure k[x] F := by
  simp only [mem_integralClosure_iff]
  change IsIntegral k[x] (algebraMap k[x] F x)
  convert isIntegral_algebraMap

instance : CoeDep F x (R k x) where coe := ⟨x, mem_integralClosure_adjoin k x⟩

instance : Algebra k[x] (R k x) := Subalgebra.algebra' _

instance : IsScalarTower k (R k x) F := .of_algebraMap_eq (congrFun rfl)

instance : IsScalarTower k[x] (R k x) F :=
  IsScalarTower.of_algebraMap_smul fun _ ↦ congrFun rfl

instance : IsIntegralClosure (R k x) k[x] F := by
  unfold R
  change IsIntegralClosure (integralClosure k[x] F) k[x] F
  exact integralClosure.isIntegralClosure k[x] F

instance : Algebra.IsIntegral k[x] (R k x) :=
  IsIntegralClosure.isIntegral_algebra k[x] F

variable [Algebra (RatFunc k) F] [FunctionField k F] [IsScalarTower k (RatFunc k) F]
variable [ht : Fact (Transcendental k x)]

instance : FiniteDimensional k⟮x⟯ F :=
  FunctionField.finiteDimensional_of_adjoin_transcendental ht.out

instance : Algebra.IsAlgebraic k[x] F :=
  have := IsLocalization.isAlgebraic k⟮x⟯ (nonZeroDivisors k[x])
  Algebra.IsAlgebraic.trans k[x] k⟮x⟯ F

instance : IsFractionRing (R k x) F := integralClosure.isFractionRing_of_algebraic (by simp)

variable [h : ∀ x : F, Module.Finite k[x] (integralClosure k[x] F)]

instance : IsDedekindDomain (R k x) :=
  IsDedekindDomain.of_finite k[x] k⟮x⟯ F (R k x)

instance (w : IsDedekindDomain.HeightOneSpectrum (R k x)) :
    (w.valuation F).IsTrivialOn k := by
  apply IsTrivialOn.of_le_one
  intro a
  rw [IsScalarTower.algebraMap_apply k (R k x) F]
  apply IsDedekindDomain.HeightOneSpectrum.valuation_le_one

end integralClosure

/-! ### Prime factors of the ideal `(x)` are the primes containing x -/

section Containing

variable [Algebra (RatFunc k) F] [FunctionField k F] [IsScalarTower k (RatFunc k) F]
variable [h : ∀ x : F, Module.Finite k[x] (integralClosure k[x] F)] [ht : Fact (Transcendental k x)]

/-- Prime ideals in the integral closure over `span {(x : k[x])}` are non zero primes. -/
private def 𝔭 (p : IsDedekindDomain.primesOverFinset (span {(x : k[x])}) (R k x)) :
    IsDedekindDomain.HeightOneSpectrum (R k x) :=
  .ofPrime (prime_of_factor p.1 (Multiset.mem_toFinset.mp p.2))

open IsDedekindDomain.HeightOneSpectrum IsDedekindDomain

@[simp]
lemma 𝔭_asIdeal (p : IsDedekindDomain.primesOverFinset (span {(x : k[x])}) (R k x)) :
    (𝔭 k x p).asIdeal = p := rfl

theorem mem_primesOverFinset_span_iff (p : HeightOneSpectrum (R k x)) :
    p.asIdeal ∈ IsDedekindDomain.primesOverFinset (span {(x : k[x])}) (R k x) ↔
      (x : R k x) ∈ p.asIdeal := by
  constructor
  · intro hp
    simpa [map_span] using! dvd_of_mem_factors (Multiset.mem_toFinset.mp hp)
  · intro hdvd
    have hx0 : span {(x : R k x)} ≠ ⊥ := by
      rw [Ne, Ideal.span_singleton_eq_bot]; simpa [Subtype.ext_iff] using ht.out.ne_zero
    simp only [Multiset.mem_toFinset, factors_eq_normalizedFactors, map_span, Set.image_singleton]
    rw [Ideal.mem_normalizedFactors_iff]
    · exact ⟨p.isPrime, by simpa⟩
    · exact hx0

end Containing

section LE

variable (P : Place k F) [hlt : Fact (P.valuation x < 1)]

theorem adjoin_le_valuationSubring : k[x].toSubring ≤ P.toValuationSubring.toSubring := by
  apply adjoin_singleton_le (S := P.toSubalgebra)
  change x ∈ P.toValuationSubring
  simp only [← valuation_le_one_iff, hlt.out.le]

theorem R_le_valuationSubring : R k x ≤ P.toValuationSubring.toSubring := by
  have : IsIntegrallyClosedIn P.toValuationSubring.toSubring F :=
    IsIntegralClosure.of_isIntegrallyClosed P P F
  rw [Subring.integralClosure_le_iff]
  intro y
  simp only [Subalgebra.algebraMap_apply, mem_toSubring]
  apply adjoin_le_valuationSubring k x P
  aesop

end LE

variable [Algebra (RatFunc k) F] [FunctionField k F] [IsScalarTower k (RatFunc k) F]
variable [ht : Fact (Transcendental k x)] [h : ∀ x : F, Module.Finite k[x] (integralClosure k[x] F)]

open IsDedekindDomain in
def primesOverFinsetEquivContaining :
    (IsDedekindDomain.primesOverFinset (span {(x : k[x])}) ↥(R k x))
    ≃ {p : HeightOneSpectrum (R k x) // (x : (R k x)) ∈ p.asIdeal} where
  toFun p := ⟨𝔭 k x p, (mem_primesOverFinset_span_iff k x (𝔭 k x p)).mp p.2⟩
  invFun p := ⟨p.1.asIdeal, (mem_primesOverFinset_span_iff k x p.1).mpr p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

open IsDedekindDomain HeightOneSpectrum in
def primesOverFinsetEquivPlaceLtOne :
    IsDedekindDomain.primesOverFinset (span {(x : k[x])}) (R k x) ≃
      {P : Place k F | P.valuation x < 1} :=
  (primesOverFinsetEquivContaining k x).trans <|
  (Place.equivHeightOneSpectrumLtOne k (x : R k x)).symm.trans <|
  .subtypeEquivRight fun P ↦
    ⟨fun h ↦ h.2, fun h ↦
      have : Fact (P.valuation x < 1) := ⟨h⟩
      ⟨fun s ↦ R_le_valuationSubring k x P s.2, h⟩⟩

open IsDedekindDomain HeightOneSpectrum

@[simp]
lemma primesOverFinsetEquivPlaceLtOne_apply_coe
    (y : IsDedekindDomain.primesOverFinset (span {(x : k[x])}) (R k x)) :
    ((primesOverFinsetEquivPlaceLtOne k x y) : Place k F).toValuationSubring =
      ((𝔭 k x y).valuation F).valuationSubring := rfl

@[simp]
lemma primesOverFinsetEquivPlaceLtOne_symm_apply_coe (P : Place k F)
    (hP : P.valuation x < 1) :
    have : Fact (P.valuation x < 1) := ⟨hP⟩
    (((primesOverFinsetEquivPlaceLtOne k x).symm ⟨P, hP⟩ :
        IsDedekindDomain.primesOverFinset (span {(x : k[x])}) (R k x)) : Ideal (R k x)) =
      (comapMaximalIdealOfLE P.toValuationSubring
        (fun s ↦ R_le_valuationSubring k x P s.2)).asIdeal := rfl

theorem finite_zeros : {P : Place k F | P.valuation x < 1}.Finite :=
  Finite.of_equiv _ (primesOverFinsetEquivPlaceLtOne k x)

instance : Fact (Transcendental k x⁻¹) := by
  aesop (add norm [Transcendental, IsAlgebraic.inv_iff])

-- TODO: move?
-- instance : Module.Finite k[x⁻¹] (R k x⁻¹) := by
--   rw [adjoin_eq_adjoin_inv, inv_inv]
--   infer_instance

open IntermediateField Set

theorem finite_poles : {P : Place k F | 1 < P.valuation x}.Finite := by
  have := Finite.of_equiv _ (primesOverFinsetEquivPlaceLtOne k x⁻¹)
  simp_rw [← Valuation.one_lt_val_iff (x := x) _ (ht.out.ne_zero)] at this
  exact this

/-- Zeros: places where `x` has valuation `< 1`. -/
def Place.zeros : Finset (Place k F) := (finite_zeros k x).toFinset

/-- Poles: places where `x` has valuation `> 1`. -/
def Place.poles : Finset (Place k F) := (finite_poles k x).toFinset

open Classical in
/-- Support: places where `x` has non-unit valuation. -/
def Place.support : Finset (Place k F) := Place.zeros k x ∪ Place.poles k x

@[simp, grind =]
theorem Place.mem_zeros_iff {w : Place k F} :
    w ∈ Place.zeros k x ↔ w.valuation x < 1 := by
  simp [Place.zeros]

@[simp, grind =]
theorem Place.mem_poles_iff {w : Place k F} :
    w ∈ Place.poles k x ↔ 1 < w.valuation x := by
  simp [Place.poles]

@[simp]
theorem Place.mem_support_iff {w : Place k F} :
    w ∈ Place.support k x ↔ w.valuation x ≠ 1 := by
  classical
  simp only [Place.support, Finset.mem_union, Place.mem_zeros_iff, Place.mem_poles_iff]
  exact lt_or_lt_iff_ne

open Classical in
theorem Place.zeros_union_poles_eq_support :
    Place.zeros k x ∪ Place.poles k x = Place.support k x := rfl

theorem Place.zeros_disjoint_poles : Disjoint (Place.zeros k x) (Place.poles k x) := by
  grind [Finset.disjoint_left]

theorem Place.poles_eq_zeros_inv : Place.poles k x = Place.zeros k x⁻¹ := by
    ext w
    simp [Valuation.one_lt_val_iff _ ht.out.ne_zero]

section HeightOneSpectrum

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum

variable (w : HeightOneSpectrum (R k x))

lemma under_w_eq_span_x
    (hw : w.asIdeal ∈ IsDedekindDomain.primesOverFinset (span {(x : k[x])}) (R k x)) :
    (under k[x] w).asIdeal = span {(x : k[x])} := by
  replace hw : w.asIdeal ∣ span {(x : R k x)} := by
    simpa [Ideal.map_span] using! dvd_of_mem_factors (Multiset.mem_toFinset.mp hw)
  rw [Ideal.dvd_span_singleton] at hw
  have h_max : (span {(x : k[x])}).IsMaximal := by
    apply Ideal.IsPrime.isMaximal
    · apply adjoin_transcendental_self_isPrime
    · rw [Ne, Ideal.span_singleton_eq_bot]; simpa [Subtype.ext_iff] using ht.out.ne_zero
  have h_proper : (under k[x] w).asIdeal ≠ ⊤ := Ideal.IsPrime.ne_top'
  exact (Ideal.IsMaximal.eq_of_le h_max h_proper (by aesop)).symm

open WithZero in
lemma under_w_intValuation_x
    (hw : w.asIdeal ∈ IsDedekindDomain.primesOverFinset (span {(x : k[x])}) (R k x)) :
    ((under k[x] w).valuation k⟮x⟯) (algebraMap k[x] k⟮x⟯ x) = exp (-1 : ℤ) := by
  rw [HeightOneSpectrum.valuation_of_algebraMap]
  have h_span_eq : span {(x : k[x])} = (under k[x] w).asIdeal :=
    (under_w_eq_span_x k x w hw).symm
  have h_span_ne_bot : (x : k[x]) ≠ 0 := by simpa [Subtype.ext_iff] using ht.out.ne_zero
  unfold intValuation intValuationDef
  simp only [under_asIdeal, exp_neg, coe_mk, MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk,
    Int.reduceNeg, h_span_eq, if_neg h_span_ne_bot, under_asIdeal, inv_inj, exp_inj,
    Nat.cast_eq_one]
  apply Associates.count_self
  simp only [Associates.irreducible_mk]
  exact irreducible (under k[x] w)

open WithZero in
lemma val_eq_ramificationIdx (w : HeightOneSpectrum (R k x))
  (hw : w.asIdeal ∈ IsDedekindDomain.primesOverFinset (span {(x : k[x])}) (R k x)) :
    w.valuation F x = exp (- Ideal.ramificationIdx (under k[x] w).asIdeal w.asIdeal : ℤ) := by
  change (w.valuation F) (algebraMap k⟮x⟯ F (algebraMap k[x] _ x : k⟮x⟯))
    = exp (- (under k[x] w).asIdeal.ramificationIdx w.asIdeal : ℤ)
  rw [← valuation_comap k[x] k⟮x⟯, under_w_intValuation_x _ _ _ hw]
  simp

instance : Algebra (R k x) (w.valuation F).valuationSubring :=
  ((algebraMap (R k x) F).codRestrict (w.valuation F).valuationSubring.toSubring
    (fun r ↦ by simpa [mem_valuationSubring_iff] using valuation_le_one w r)).toAlgebra

-- TODO: PR this
instance : IsLocalization.AtPrime (w.valuation F).valuationSubring w.asIdeal := by
  have hEq := valuationSubringAtPrime_eq_valuationSubring w (K := F)
  have h : IsLocalization.AtPrime (valuationSubringAtPrime F w) w.asIdeal :=
    Localization.subalgebra.isLocalization_ofField _ _ _
  let hEquiv : valuationSubringAtPrime F w ≃+* (w.valuation F).valuationSubring :=
    .subringCongr (by grind)
    -- TODO : PR Unify?
    -- Note this name is really annoying to find...
    -- (Compared to say Subalgebra.equivOfEq)
  apply (IsLocalization.isLocalization_iff_of_ringEquiv _ hEquiv).mp h

open Module in
lemma deg_place_eq_inertiaDeg (w : HeightOneSpectrum (R k x))
  (hw : w.asIdeal ∈ IsDedekindDomain.primesOverFinset (span {(x : k[x])}) (R k x)) :
    Module.finrank k (IsLocalRing.ResidueField (w.valuation F).valuationSubring) =
      Ideal.inertiaDeg (under k[x] w).asIdeal w.asIdeal := by
  have h_lhs : Module.finrank k (IsLocalRing.ResidueField (w.valuation F).valuationSubring) =
      finrank k (R k x ⧸ w.asIdeal) :=
    LinearEquiv.finrank_eq <|
    -- Bundled version in PR #39287
    (AlgEquiv.ofRingEquiv (f := IsLocalization.AtPrime.equivQuotMaximalIdeal _ _)
      (fun a ↦ rfl)).toLinearEquiv.symm
  have : w.asIdeal.LiesOver (under k[x] w).asIdeal :=
    (Ideal.liesOver_iff w.asIdeal (under k[x] w).asIdeal).mpr rfl
  have : IsScalarTower k k[x] (R k x) := .of_algebraMap_eq (congrFun rfl)
  rw [h_lhs, Ideal.inertiaDeg_algebraMap]
  have e : (k[x] ⧸ (under k[x] w).asIdeal) ≃ₐ[k] k :=
    (Ideal.quotientEquivAlgOfEq k (under_w_eq_span_x k x w hw)).trans
      (Algebra.algEquiv_adjoin_quotient_self ht.out)
  refine Algebra.finrank_eq_of_equiv_equiv e.symm (.refl _) ?_
  ext r
  change algebraMap _ _ (e.symm ((algebraMap k k) r)) = algebraMap k _ r
  rw [e.symm.commutes r, (IsScalarTower.algebraMap_apply k _ _ r).symm]

end HeightOneSpectrum

-- TODO : PR
instance (S : ValuationSubring F) [IsDiscreteValuationRing S] :
    IsRankOneDiscrete S.valuation := by
  apply Valuation.isRankOneDiscrete_of_isEquiv
    (hv := IsDiscreteValuationRing.isRankOneDiscrete S F)
  -- This part needs to be PRed
  rw [isEquiv_iff_valuationSubring ((IsDiscreteValuationRing.maximalIdeal S).valuation F)
      S.valuation]
  apply ValuationSubring.toSubring_injective
  ext
  simp [← IsDiscreteValuationRing.map_algebraMap_eq_valuationSubring]

open WithZero

/-- The zeros of `x` (as `Place`s) are in bijection with the primes of `R k x` lying over
`span {(x : k[x])}`. -/
def Place.zerosEquivFactors :
    Place.zeros k x ≃ IsDedekindDomain.primesOverFinset (span {(x : k[x])}) (R k x) :=
  (Equiv.subtypeEquivRight (fun w => Place.mem_zeros_iff (k := k) (x := x) (w := w))).trans
    (primesOverFinsetEquivPlaceLtOne k x).symm

@[simp]
lemma Place.𝔭_zerosEquivFactors_valuationSubring (w : Place k F) (hw : w ∈ Place.zeros k x) :
    ((𝔭 k x (Place.zerosEquivFactors k x ⟨w, hw⟩)).valuation F).valuationSubring =
      w.toValuationSubring :=
  valuationSubring_valuation_comapMaximalIdealOfLE _ _

theorem Place.mulSupport_valuation_pow_degree_subset :
    (Function.mulSupport fun w : Place k F ↦ w.valuation.normalized x
      ^ w.degree) ⊆ Place.support k x := by
  intro w hw
  simp only [Function.mem_mulSupport] at hw
  rw [Finset.mem_coe, Place.mem_support_iff]
  intro hv
  apply hw
  simp [w.valuation.normalized_isEquiv.eq_one_iff_eq_one.mp hv]

/-- Bridge: the per-term value `(normalized x)^deg` computed on the `Place` side equals the
analogous expression computed on the corresponding `HeightOneSpectrum` side. -/
private lemma Place.zeros_term_eq_heightOne (w : Place k F) (hw : w ∈ Place.zeros k x) :
    (w.valuation.normalized x) ^ (w.degree) =
    ((𝔭 k x ((Place.zerosEquivFactors k x) ⟨w, hw⟩)).valuation F x) ^ Module.finrank k
      (IsLocalRing.ResidueField
        ((𝔭 k x ((Place.zerosEquivFactors k x) ⟨w, hw⟩)).valuation F).valuationSubring) := by
  let P := ((Place.zerosEquivFactors k x) ⟨w, hw⟩)
  let q : IsDedekindDomain.HeightOneSpectrum (R k x) := 𝔭 k x P
  have : Fact (w.valuation x < 1) :=
    ⟨(Place.mem_zeros_iff (k := k) (x := x) (w := w)).mp hw⟩
  -- The Place's normalized valuation agrees with `q.valuation F` at `x`.
  have hval : w.valuation.normalized x = q.valuation F x := by
    have : w.valuation.normalized.IsRankOneDiscrete :=
      Valuation.isRankOneDiscrete_of_isEquiv w.valuation.normalized_isEquiv inferInstance
    have h_equiv : w.valuation.normalized.IsEquiv (q.valuation F) := by
      simp [isEquiv_iff_valuationSubring, Place.𝔭_zerosEquivFactors_valuationSubring, q, P]
    have h_range1 : exp (-1 : ℤ) ∈ Set.range w.valuation.normalized := by
      obtain ⟨π, hπ⟩ := exists_isUniformizer_of_isCyclic_of_nontrivial w.valuation
      exact w.valuation.normalized_exp_neg_one_mem_range ⟨π, hπ⟩
    have h_range2 : exp (-1 : ℤ) ∈ Set.range (q.valuation F) :=
      q.valuation_exists_uniformizer F
    have h_eq : w.valuation.normalized = q.valuation F :=
      IsRankOneDiscrete.eq_of_isEquiv_of_mem_range h_equiv h_range1 h_range2
    rw [h_eq]
  rw [hval]
  congr 1
  -- Note here we already know that `w.toValuationSubring = (q.valuation F).valuationSubring`.
  -- However, a rewrite will not work.
  change Module.finrank k (IsLocalRing.ResidueField w.toValuationSubring) =
    Module.finrank k (IsLocalRing.ResidueField (q.valuation F).valuationSubring)
  refine LinearEquiv.finrank_eq (R := k) ?_
  -- Step 1: `RingEquiv` between carriers via `subringCongr`
  let e_ring : w.toValuationSubring ≃+* (q.valuation F).valuationSubring :=
    RingEquiv.subringCongr (congrArg ValuationSubring.toSubring (by simp [q, P]))
  -- Step 2: push through residue field via `IsLocalRing.ResidueField.mapEquiv`.
  let e_resid : IsLocalRing.ResidueField w.toValuationSubring ≃+*
      IsLocalRing.ResidueField (q.valuation F).valuationSubring :=
    IsLocalRing.ResidueField.mapEquiv e_ring
  -- Step 3: promote `e_resid` to an `AlgEquiv` over `k`, then convert to `LinearEquiv`.
  exact (AlgEquiv.ofRingEquiv (R := k) (f := e_resid) (fun r => rfl)).toLinearEquiv

/-- Per-term identity for the zero side: for `w ∈ Place.zeros k x` corresponding to a prime
`P ∈ primesOverFinset (span {(x : k[x])}) (R k x)` via `Place.zerosEquivFactors`, the contribution
`(normalized x)^deg` equals `exp(-(e_P · f_P))`. -/
private lemma Place.zeros_term_eq_exp (w : Place k F) (hw : w ∈ Place.zeros k x) :
    (w.valuation.normalized x) ^ (w.degree) =
    exp (-(ramificationIdx (span {(x : k[x])}) ((Place.zerosEquivFactors k x) ⟨w, hw⟩).val *
      inertiaDeg (span {(x : k[x])}) ((Place.zerosEquivFactors k x) ⟨w, hw⟩).val : ℤ)) := by
  rw [Place.zeros_term_eq_heightOne k x w hw]
  let P := ((Place.zerosEquivFactors k x) ⟨w, hw⟩)
  let q : IsDedekindDomain.HeightOneSpectrum (R k x) := 𝔭 k x P
  have hq_mem : q.asIdeal ∈ IsDedekindDomain.primesOverFinset (span {(x : k[x])}) (R k x) := P.2
  rw [val_eq_ramificationIdx k x q hq_mem, deg_place_eq_inertiaDeg k x q hq_mem,
      under_w_eq_span_x k x q hq_mem, show q.asIdeal = P from rfl, ← exp_nsmul]
  congr 1
  ring

-- TODO : PR?
lemma WithZero.prod_exp {α : Type*} (s : Finset α) (f : α → ℤ) :
    ∏ i ∈ s, exp (f i) = exp (∑ i ∈ s, f i) := by
  simp_rw [exp_eq_coe_ofAdd, ofAdd_sum, ← coeMonoidHom_apply, map_prod]

/-- The product of `(normalized x)^deg` over zeros of `x` equals `exp(-[k⟮x⟯ : F])`. -/
lemma Place.prod_zeros_eq :
    ∏ w ∈ Place.zeros k x, (w.valuation.normalized x) ^ (w.degree) =
    exp (- (Module.finrank k⟮x⟯ F : ℤ)) :=
  calc ∏ w ∈ Place.zeros k x, (w.valuation.normalized x) ^ (w.degree)
      -- Transport along `Place.zerosEquivFactors`; per-term identity from `zeros_term_eq_exp`.
      = ∏ P ∈ IsDedekindDomain.primesOverFinset (span {(x : k[x])}) (R k x),
          exp (-(ramificationIdx (span {(x : k[x])}) P *
            inertiaDeg (span {(x : k[x])}) P : ℤ)) := by
        rw [← Finset.prod_attach (Place.zeros k x), ← Finset.prod_attach
          (IsDedekindDomain.primesOverFinset (span {(x : k[x])}) (R k x))]
        exact Fintype.prod_equiv (Place.zerosEquivFactors k x) _ _ fun ⟨w, hw⟩ ↦
          Place.zeros_term_eq_exp k x w hw
    -- Collapse `∏ exp (f P) = exp (∑ f P)`.
    _ = exp (∑ P ∈ IsDedekindDomain.primesOverFinset (span {(x : k[x])}) (R k x),
          -(ramificationIdx (span {(x : k[x])}) P *
            inertiaDeg (span {(x : k[x])}) P : ℤ)) := WithZero.prod_exp _ _
    -- `∑ e · f = [k⟮x⟯ : F]` by `Ideal.sum_ramification_inertia`.
    _ = exp (- (Module.finrank k⟮x⟯ F : ℤ)) := by
        have hp_ne_bot : span {(x : k[x])} ≠ ⊥ := by
          rw [Ne, Ideal.span_singleton_eq_bot]; simpa [Subtype.ext_iff] using ht.out.ne_zero
        have hMax : (span {(x : k[x])}).IsMaximal :=
          IsPrime.isMaximal (adjoin_transcendental_self_isPrime x) hp_ne_bot
        have hFin : Module.Finite k[x] (R k x) := inferInstance
        congr 1
        simp only [Finset.sum_neg_distrib, neg_inj]
        exact_mod_cast Ideal.sum_ramification_inertia (R k x) k⟮x⟯ F hp_ne_bot

/-- The product of `(normalized x)^deg` over poles of `x` equals `exp([k⟮x⁻¹⟯ : F])`.
Mirror of `prod_zeros_eq`: poles of `x` are zeros of `x⁻¹` (in the integral closure of
`k[x⁻¹]`), and at each such place `normalized x = (normalized x⁻¹)⁻¹`, so the per-term
exponent flips sign. -/
lemma Place.prod_poles_eq :
    ∏ w ∈ Place.poles k x,
      (w.valuation.normalized x) ^ (w.degree) =
    exp ((Module.finrank k⟮x⟯ F : ℤ)) := by
  have hterm (w : Place k F) : (w.valuation.normalized x) ^ (w.degree) =
      ((w.valuation.normalized x⁻¹) ^ (w.degree))⁻¹ := by
    simp
  simp_rw [Place.poles_eq_zeros_inv, hterm, Finset.prod_inv_distrib, Place.prod_zeros_eq k x⁻¹,
    ← exp_neg, neg_neg]
  rw [← adjoin_eq_adjoin_inv]

/-- **The product formula** for a function field `F` over `k`: for any non-zero `x : F`, the
product of `(|x|_w)^(deg w)` over all places of `F` (trivial on `k`) equals `1`. -/
theorem FunctionField.prod_normalized_valuation_eq_one :
    (∏ᶠ w : Place k F, (w.valuation.normalized x) ^ (w.degree)) = 1 := by
  classical
  simp [finprod_eq_prod_of_mulSupport_subset _ (Place.mulSupport_valuation_pow_degree_subset k x),
    ← Place.zeros_union_poles_eq_support, Finset.prod_union (Place.zeros_disjoint_poles k x),
    Place.prod_zeros_eq k x, Place.prod_poles_eq k x]

variable {k} in
omit [FunctionField k F] [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F] h in
theorem FunctionField.prod_normalized_valuation_eq_one_of_algebraMap {c : k} (hc : c ≠ 0) :
    (∏ᶠ w : Place k F, (w.valuation.normalized (algebraMap _ F c)) ^ (w.degree)) = 1 := by
  classical
  apply finprod_eq_one_of_forall_eq_one
  intro v
  rw [pow_eq_one_iff, normalized_eq_one_iff]
  exact Or.inl (IsTrivialOn.eq_one _ hc)

omit [Algebra (RatFunc k) F] [FunctionField k F] [IsScalarTower k (RatFunc k) F] h in
lemma FunctionField.transcendental_or_C (hk : algebraicClosure k F = ⊥) (x : F) :
    Transcendental k x ∨ ∃ (c : k), algebraMap k F c = x := by
  by_cases ht : Transcendental k x
  · exact Or.inl ht
  · have ha : IsAlgebraic k x := by -- TODO: add lemma to Mathlib
      rw [IsAlgebraic]
      simp only [transcendental_iff, not_forall] at ht
      obtain ⟨c, hc, hc0⟩ := ht
      exact ⟨c, hc0, hc⟩
    right
    simpa [← mem_algebraicClosure_iff, hk, IntermediateField.mem_bot, mem_range] using ha

-- TODO: rename (this should be the main one)
theorem FunctionField.prod_normalized_valuation_eq_one_of_ne_zero (hk : algebraicClosure k F = ⊥)
    {y : F} (hy : y ≠ 0) :
    (∏ᶠ w : Place k F, (w.valuation.normalized y) ^ (w.degree)) = 1 := by
  rcases FunctionField.transcendental_or_C k hk y with ht | hc
  · have : Fact (Transcendental k y) := Fact.mk ht
    apply FunctionField.prod_normalized_valuation_eq_one
  · obtain ⟨c, rfl⟩ := hc
    exact FunctionField.prod_normalized_valuation_eq_one_of_algebraMap (by aesop)

-- TODO:
-- Note : We are missing the case where `x` is a unit.
-- For the theorem, I believe we need some hypothesis like `IsIntegrallyClosedIn k F`.

open WithZero in
/-- The **additive product formula**: the degree-weighted sum of the additive normalized
valuations of a non-zero `x : F` over all places is zero. -/
theorem FunctionField.sum_normalized_additive_valuation_eq_zero (hx : x ≠ 0) :
    (∑ᶠ w : Place k F, w.degree • WithZero.log (w.valuation.normalized x)) = 0 := by
  rw [← exp_eq_one, ← FunctionField.prod_normalized_valuation_eq_one k x, exp_finsum]
  exact finprod_congr (fun w ↦ by rw [exp_nsmul, exp_log (by simp [hx])])

open WithZero in
/-- The additive product formula, split along `Place.support = Place.zeros ∪ Place.poles`:
away from the support the normalized valuation is `1` and the summand vanishes. -/
theorem FunctionField.sum_zeros_add_sum_poles_eq_zero (hx : x ≠ 0) :
    ∑ w ∈ Place.zeros k x, w.degree • log (w.valuation.normalized x) +
      ∑ w ∈ Place.poles k x, w.degree • log (w.valuation.normalized x) = 0 := by
  classical
  have hsub : Function.support (fun w : Place k F ↦
      w.degree • log (w.valuation.normalized x)) ⊆ ↑(Place.support k x) := by
    intro w hw
    contrapose! hw
    simp_all [(w.valuation).normalized_eq_one_iff.mpr]
  rw [← Finset.sum_union (Place.zeros_disjoint_poles k _), Place.zeros_union_poles_eq_support,
    ← finsum_eq_finsetSum_of_support_subset _ hsub]
  exact FunctionField.sum_normalized_additive_valuation_eq_zero k x hx

end ProductFormula

open MonoidWithZeroHom NNReal Valuation
