/-
Copyright (c) 2026 María Inés de Frutos-Fernández, Xavier Généreux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: María Inés de Frutos-Fernández, Xavier Généreux
-/
import DrinfeldModules.CoeffRing.DefsP
import DrinfeldModules.ForMathlib.FieldTheory.RatFunc.AsPolynomial
import DrinfeldModules.ForMathlib.FieldTheory.RatFunc.Basic
import DrinfeldModules.ForMathlib.NumberTheory.FunctionField.Rosen.PrimeDegreeFinite
import DrinfeldModules.ForMathlib.RingTheory.ClassGroup
import DrinfeldModules.ForMathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import DrinfeldModules.ForMathlib.RingTheory.RingHom
import DrinfeldModules.ForMathlib.RingTheory.Valuation.Discrete.Normalized
import DrinfeldModules.ForMathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.NumberTheory.ClassNumber.AdmissibleCardPowDegree
import Mathlib.NumberTheory.ClassNumber.Finite
import Mathlib.NumberTheory.RatFunc.Ostrowski
import Mathlib.RingTheory.Valuation.Discrete.RankOne
import Mathlib.RingTheory.Valuation.RankOne
import DrinfeldModules.ForMathlib.RingTheory.DedekindDomain.ComapMaximalIdeal
import DrinfeldModules.ForMathlib.RingTheory.Adjoin.Polynomial.Transcendental

universe u

open Valuation

-- TODO: move to `ForMathlib`.
instance IsLocalRing.instUniqueHeightOneSpectrum {R : Type*} [CommRing R]
    [IsDomain R] [IsDiscreteValuationRing R] :
    Unique (IsDedekindDomain.HeightOneSpectrum R) where
  default := IsDedekindDomain.HeightOneSpectrum.ofPrime
    ((IsLocalRing.maximalIdeal R).prime_of_isPrime (IsDiscreteValuationRing.not_a_field R)
      (Ideal.IsMaximal.isPrime' _))
  uniq p := IsDedekindDomain.HeightOneSpectrum.ext (IsLocalRing.eq_maximalIdeal p.isMaximal)

-- TODO: move to `ForMathlib`.
namespace ValuationSubring

variable {F : Type*} [Field F] (A : ValuationSubring F)

/-- The valuation of a DVR valuation subring is rank-one discrete. -/
instance valuation_isRankOneDiscrete [IsDiscreteValuationRing A] :
    A.valuation.IsRankOneDiscrete := by
  have heq : A.valuation.IsEquiv (IsDedekindDomain.HeightOneSpectrum.valuation F
      (IsDiscreteValuationRing.maximalIdeal ↥A)) := by
    rw [Valuation.isEquiv_iff_val_le_one]
    intro x
    simp only [ValuationSubring.valuation_le_one_iff]
    refine ⟨fun hx ↦ (IsDiscreteValuationRing.maximalIdeal ↥A).valuation_le_one ⟨x, hx⟩,
      fun hx ↦ ?_⟩
    · rw [show (x ∈ A ↔ x ∈ (algebraMap A F).range) by simp]
      apply IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one F
      intro v
      rwa [Subsingleton.elim v]
  exact heq.isRankOneDiscrete_iff.mpr (IsDiscreteValuationRing.isRankOneDiscrete A F)

end ValuationSubring

-- `Valuation.isTrivialOn_iff_mem_valuationSubring`,
-- `ValuationSubring.algebraMap_mem_of_isTrivialOn` and
-- `ValuationSubring.isTrivialOn_of_algebraMap_mem` now live in `DefsP`.

section Polynomial

open IsDedekindDomain.HeightOneSpectrum Polynomial WithZero RatFunc

variable (Fq : Type*) [Field Fq] (F : Type u) [Field F] [Finite Fq] [DecidableEq (RatFunc Fq)]

/-- The place at infinity of `RatFunc Fq`. -/
noncomputable def inftyPlace : Place Fq (RatFunc Fq) :=
  Place.ofValuationSubring Fq (inftyValuation Fq).valuationSubring

omit [Finite Fq] in
@[simp]
lemma inftyPlace_valuationSubring :
    (inftyPlace Fq).toValuationSubring = (inftyValuation Fq).valuationSubring := rfl

lemma RatFunc.denom_eq_one_of_mem_coeffRing (B : Type*) [CommRing B] [Algebra B (RatFunc Fq)]
    (hB : ∀ (x : B), algebraMap _ _ x ∈ coeffRing Fq (inftyPlace Fq)) :
    ∀ (x : B), (algebraMap B (RatFunc Fq) x).denom = 1 := by
  have : Fintype Fq := Fintype.ofFinite Fq
  simp only [mem_coeffRing_iff] at hB
  revert hB
  contrapose!
  rintro ⟨b, hb1⟩
  have hb0 : ((algebraMap B (RatFunc Fq)) b).denom ≠ 0 :=
    RatFunc.denom_ne_zero ((algebraMap B (RatFunc Fq)) b)
  obtain ⟨p, hp_irred, hp_dvd⟩ :
      ∃ p, Irreducible p ∧ p ∣ ((algebraMap B (RatFunc Fq)) b).denom := by
    apply WfDvdMonoid.exists_irreducible_factor _ hb0
    rwa [(RatFunc.monic_denom _).isUnit_iff]
  set mp : IsDedekindDomain.HeightOneSpectrum Fq[X] :=
    ofPrime (Ideal.prime_span_singleton_iff.mpr hp_irred.prime)
  have hmp : mp.asIdeal = Ideal.span {p} := rfl
  use b, Place.ofValuationSubring Fq (mp.valuation (RatFunc Fq)).valuationSubring
  refine ⟨?_, ?_⟩
  · rw [ne_eq, ← Place.valuationSubring_inj, Place.ofValuationSubring_valuationSubring,
      inftyPlace_valuationSubring, ← Valuation.isEquiv_iff_valuationSubring]
    exact adicValuation_not_isEquiv_infty_valuation mp
  · rw [Place.ofValuationSubring_valuationSubring, Valuation.mem_valuationSubring_iff, not_le]
    rw [← RatFunc.num_div_denom ((algebraMap B (RatFunc Fq)) b), div_eq_mul_inv]
    have hnum : 1 ≤ mp.valuation _
        ((algebraMap _ (RatFunc Fq)) ((algebraMap B (RatFunc Fq)) b).num) := by
      rw [← not_lt, valuation_lt_one_iff_dvd, hmp, span_singleton_dvd_span_singleton_iff_dvd]
      exact fun this ↦ Irreducible.not_isUnit hp_irred
        (IsCoprime.isUnit_of_dvd' (RatFunc.isCoprime_num_denom _) this hp_dvd)
    simp only [map_mul, map_inv₀]
    rw [eq_of_le_of_ge (valuation_le_one mp _) hnum, one_mul,
      one_lt_inv₀ (by simp [Valuation.pos_iff, hb0]), valuation_lt_one_iff_dvd, hmp,
      span_singleton_dvd_span_singleton_iff_dvd]
    exact hp_dvd

open RatFunc in
theorem polynomial_isCoeffRing :
    IsCoeffRing Fq (inftyPlace Fq) Fq[X] where
  reg p S hne := by
    have : Fintype Fq := Fintype.ofFinite Fq
    have hne' : ¬ S.valuation.IsEquiv (inftyValuation Fq) := by
      rw [Valuation.isEquiv_iff_valuationSubring]
      simp only [ValuationSubring.valuationSubring_valuation, ← inftyPlace_valuationSubring Fq,
        Place.valuationSubring_inj]
      exact hne
    obtain ⟨u, hu, _⟩ := RatFunc.valuation_isEquiv_adic_of_not_isEquiv_infty hne'
    rw [← S.valuation_le_one_iff, Valuation.IsEquiv.le_one_iff_le_one hu]
    exact valuation_le_one u p
  univ B _ _ hB := by
    have hdenom : ∀ (x : B), (algebraMap B (RatFunc Fq) x).denom = 1 :=
      RatFunc.denom_eq_one_of_mem_coeffRing _ _ hB
    have hnum (x : B) : (algebraMap B (RatFunc Fq) x).num = (algebraMap B (RatFunc Fq) x) := by
      conv_rhs => rw [← RatFunc.num_div_denom (algebraMap B (RatFunc Fq) x)]
      simp only [hdenom, _root_.map_one, div_one, RatFunc.coePolynomial]
    set f : B →+* Fq[X] := {
      toFun x       := (algebraMap B (RatFunc Fq) x).num
      map_one'      := by simp only [_root_.map_one, RatFunc.num_one]
      map_mul' x y  := by simpa using RatFunc.mul_num_of_denom_eq_one (hdenom x) (hdenom y)
      map_zero'     := by simp only [_root_.map_zero, RatFunc.num_zero]
      map_add' x y  := by simpa using RatFunc.add_num_of_denom_eq_one (hdenom x) (hdenom y)
    } with hf
    use f
    ext x
    simp only [hf, RingHom.coe_comp, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
      Function.comp_apply]
    rw [← RatFunc.coePolynomial, hnum x]

end Polynomial

noncomputable section

section CoeffRing

open IsDedekindDomain.HeightOneSpectrum Polynomial WithZero

variable (Fq : Type*) [Field Fq] {F : Type u} [Field F] [Algebra Fq F] (R : Place Fq F)

open Function Multiplicative Set Valuation IntermediateField

section Polynomial

variable [p : R.ExistsPole (coeffRing Fq R)]

open coeffRing

lemma Polynomial.aeval_pole_injective :
    Injective (aeval (R := Fq) (pole Fq R)) := by
  set x := (pole Fq R) with hx_def
  rw [RingHom.injective_iff_ker_eq_bot, RingHom.ker_eq_bot_iff_eq_zero]
  intro p hp
  by_cases hd : p.natDegree = 0
  · rw [eq_C_of_natDegree_eq_zero hd] at hp ⊢
    simpa [aeval_C, _root_.map_eq_zero, C_eq_zero] using hp
  · by_contra hp0
    set v := R.valuation
    have hpolex : 1 < v x.val := one_lt_valuation_pole Fq R
    have hp_val : v ((aeval x.val).toRingHom p) = 0 := by simp_all
    have hpv0 : v x.val ≠ 0 := ne_of_gt (lt_trans zero_lt_one hpolex)
    have hvd : ∀ {d : ℕ} (hd : d ∈ p.support),
        v ((algebraMap Fq F) (p.coeff d) * x.val ^ d) = v x.val ^ d := by
      intro d hd
      rw [map_mul, map_pow, Valuation.IsTrivialOn.eq_one _ (mem_support_iff.mp hd), one_mul]
    have hlc : v ((algebraMap Fq F) (p.coeff p.natDegree) * x.val ^ p.natDegree) =
        (v x.val) ^ p.natDegree := hvd (natDegree_mem_support_of_nonzero hp0)
    have hp_val' : v ((aeval x.val).toRingHom p) =
        v ((algebraMap Fq F) p.leadingCoeff * x.val ^ p.natDegree) := by
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_def, eval₂_def]
      apply Valuation.map_sum_eq_of_lt _ (natDegree_mem_support_of_nonzero hp0)
      intro d hd
      have hd' : d ∈ p.support := by
        rw [← Finset.mem_coe] at hd ⊢
        exact Set.mem_of_subset_of_mem (by simp only [Finset.coe_sdiff, Set.diff_subset]) hd
      rw [hvd hd', hlc, pow_lt_pow_iff_right₀ hpolex]
      · simp only [Finset.mem_sdiff, mem_support_iff, ne_eq, Finset.mem_singleton] at hd
        exact lt_of_le_of_ne (le_natDegree_of_mem_supp d hd') hd.2
    rw [Eq.comm] at hp_val'
    simp_all [pow_eq_zero_iff hd]

lemma Polynomial.aeval_algebraMap_pole_injective :
    Injective (aeval (R := Fq) (algebraMap _ F (pole Fq R))).toRingHom := by
  intro a₁ a₂ h
  apply Polynomial.aeval_pole_injective Fq R (FaithfulSMul.algebraMap_injective _ F _)
  simpa [Polynomial.aeval_algebraMap_apply] using h

lemma Polynomial.transcendental_pole : Transcendental Fq (pole Fq R) :=
    transcendental_iff_injective.mpr (Polynomial.aeval_pole_injective ..)

lemma Polynomial.transcendental_algebraMap_pole :
    Transcendental Fq (algebraMap _ F (pole Fq R)) :=
  transcendental_iff_injective.mpr (Polynomial.aeval_algebraMap_pole_injective _ _)

local notation "π" => (coeffRing.pole Fq R)
open Algebra

/-- The intermediate field of `F` over `Fq` generated by the image of a pole of `R`. -/
abbrev fieldAdjoinPole : IntermediateField Fq F :=
  IntermediateField.adjoin Fq {algebraMap (coeffRing Fq R) F (pole Fq R)}

/-- The polynomial ring `Fq[X]` is `Fq`-algebra isomorphic to `Fq[π]`, since the pole `π` is
transcendental over `Fq`. -/
def Polynomial.algEquiv_adjoinPole : Fq[X] ≃ₐ[Fq] Fq[π] :=
  Polynomial.algEquivOfTranscendental Fq _ (transcendental_pole _ _)

instance : Algebra Fq[π] (RatFunc Fq) :=
  ((algebraMap _ _).comp (Polynomial.algEquiv_adjoinPole Fq R).symm.toRingHom).toAlgebra

instance : Algebra Fq[π] (fieldAdjoinPole Fq R) :=
  (RingHom.adjoinAlgebraMapOfAlgebra (pole Fq R)).toAlgebra

instance : Algebra (Algebra.adjoin Fq {algebraMap _ F (pole Fq R)}) (fieldAdjoinPole Fq R) :=
  (Subalgebra.inclusion <| algebra_adjoin_le_adjoin _ {((algebraMap _ _) _)}).toRingHom.toAlgebra

set_option backward.isDefEq.respectTransparency false in
instance : IsFractionRing Fq[π] (fieldAdjoinPole Fq R) := by
  rw [IsFractionRing.isFractionRing_iff_of_base_ringEquiv (fieldAdjoinPole Fq R)
    (Algebra.RingHom.adjoinAlgebraMapEquiv (A := Fq) (C := F) (pole Fq R))]
  convert algebraAdjoinAdjoin.instIsFractionRingSubtypeMemSubalgebraAdjoinAdjoin Fq
      {(algebraMap (coeffRing Fq R) F) (pole Fq R)}
  rw [Algebra.compHom_algebraMap_eq _ (Algebra.RingHom.adjoinAlgebraMapEquiv (A := Fq)
    (C := F) (pole Fq R)).toRingHom]
  simp [RingHom.comp_assoc]
  rfl

instance : IsScalarTower Fq[π] (fieldAdjoinPole Fq R) F := inferInstance

/-- `RatFunc Fq` is ring isomorphic to `fieldAdjoinPole Fq R`, induced (on fraction fields) by the
isomorphism `Fq[X] ≃ Fq[π]`. -/
def RatFunc.ringEquiv_fieldAdjoinPole : RatFunc Fq ≃+* (fieldAdjoinPole Fq R) :=
  IsFractionRing.ringEquivOfRingEquiv (Polynomial.algEquiv_adjoinPole Fq R).toRingEquiv

end Polynomial

section integralClosure

open coeffRing Algebra

local notation "π" => (coeffRing.pole Fq R)

variable [R.ExistsPole (coeffRing Fq R)] (S : Place Fq F) (hSR : S ≠ R)

include hSR in
theorem adjoin_pole_le_valuationSubring :
    Fq[(algebraMap _ F π)].toSubring ≤ S.toValuationSubring.toSubring := by
  apply Algebra.adjoin_singleton_le (S := S.toSubalgebra)
  simpa using (pole Fq R).prop S hSR

include hSR in
theorem integralClosure_adjoin_pole_le_valuationSubring :
    (integralClosure Fq[π] F).toSubring ≤ S.toValuationSubring.toSubring := by
  have : IsIntegrallyClosedIn S.toValuationSubring.toSubring F :=
    IsIntegralClosure.of_isIntegrallyClosed S.toValuationSubring _ F
  rw [Subring.integralClosure_le_iff]
  intro y
  apply adjoin_pole_le_valuationSubring Fq R S hSR
  exact (algebraMap Fq[π] Fq[algebraMap _ F π] y).property

attribute [-instance] IsIntegralClosure.of_isIntegrallyClosed

theorem pole_mem_R : (pole Fq R).val ∈ (integralClosure Fq[π] F) := by
  simp only [mem_integralClosure_iff]
  change IsIntegral (Algebra.adjoin Fq {(pole Fq R)})
    (algebraMap _ F (algebraMap _ (coeffRing Fq R) (⟨(pole Fq R),
    Algebra.self_mem_adjoin_singleton Fq (pole Fq R)⟩
    : (Algebra.adjoin Fq {(pole Fq R)}))))
  exact isIntegral_algebraMap

instance algebra_Fq_integralClosure : Algebra Fq (integralClosure Fq[π] F) :=
  (integralClosure Fq[π] F).algebra'

instance : IsScalarTower Fq (integralClosure Fq[π] F) F := .of_algebraMap_eq (congrFun rfl)

variable [Algebra (RatFunc Fq) F] [FunctionField Fq F] [IsScalarTower Fq (RatFunc Fq) F]

instance finiteDimensional_fieldAdjoinPole_F :
    FiniteDimensional (fieldAdjoinPole Fq R) F :=
  FunctionField.finiteDimensional_of_adjoin_transcendental
    (Polynomial.transcendental_algebraMap_pole _ _)

instance isAlgebraic_Fqπ_F : Algebra.IsAlgebraic Fq[π] F :=
  have := IsLocalization.isAlgebraic (fieldAdjoinPole Fq R) (nonZeroDivisors Fq[π])
  Algebra.IsAlgebraic.trans Fq[π] (fieldAdjoinPole Fq R) F

instance isFractionRing_integralClosure : IsFractionRing (integralClosure Fq[π] F) F :=
  integralClosure.isFractionRing_of_algebraic (by simp)

instance fact_transcendental_pole : Fact (Transcendental Fq π) :=
  ⟨transcendental_pole Fq R⟩

variable [Algebra.IsSeparable (fieldAdjoinPole Fq R) F]

instance isDedekindDomain_integralClosure :
    IsDedekindDomain (integralClosure Fq[π] F) :=
  integralClosure.isDedekindDomain Fq[π] (fieldAdjoinPole Fq R) F

/-- The image of `Fq` in `F` lies in the valuation subring of every height-one prime of the
integral closure (its elements are integral, hence of valuation `≤ 1`). -/
instance instIsTrivialOn_prime_valuation
    (p : IsDedekindDomain.HeightOneSpectrum (integralClosure Fq[π] F)) :
    IsTrivialOn Fq (p.valuation F) := by
  apply IsTrivialOn.of_le_one
  intro c
  rw [IsScalarTower.algebraMap_apply Fq (integralClosure Fq[π] F) F]
  apply IsDedekindDomain.HeightOneSpectrum.valuation_le_one

theorem prime_place_ne_R
    (p : IsDedekindDomain.HeightOneSpectrum (integralClosure Fq[π] F)) :
    Place.ofValuationSubring Fq (p.valuation F).valuationSubring ≠ R := by
  intro h
  have hmem : (pole Fq R).val ∈ (p.valuation F).valuationSubring :=
    IsDedekindDomain.HeightOneSpectrum.valuation_le_one p ⟨(pole Fq R), pole_mem_R Fq R⟩
  rw [← Place.ofValuationSubring_valuationSubring Fq ((p.valuation F).valuationSubring), h]
    at hmem
  exact pole_spec Fq R hmem

include hSR in
/-- The height-one prime of `integralClosure Fq[π] F` corresponding to a place `S ≠ R`:
the pullback of the maximal ideal of `S`. -/
def 𝔭 : IsDedekindDomain.HeightOneSpectrum (integralClosure Fq[π] F) :=
  letI : Algebra (integralClosure Fq[π] F) S.toValuationSubring :=
    (Subring.inclusion (integralClosure_adjoin_pole_le_valuationSubring Fq R S hSR)).toAlgebra
  letI : IsScalarTower (integralClosure Fq[π] F) S.toValuationSubring F :=
    IsScalarTower.of_algebraMap_smul fun _ ↦ congrFun rfl
  comapMaximalIdeal (integralClosure Fq[π] F) S.toValuationSubring
    (comap_maximalIdeal_ne_bot_of_DVR _ _ F)

include hSR in
theorem localization_at_𝔭_eq_valuationSubring :
    valuationSubringAtPrime F (𝔭 Fq R S hSR) = S.toValuationSubring := by
  letI : Algebra (integralClosure Fq[π] F) S.toValuationSubring :=
    (Subring.inclusion (integralClosure_adjoin_pole_le_valuationSubring Fq R S hSR)).toAlgebra
  letI : IsScalarTower (integralClosure Fq[π] F) S.toValuationSubring F :=
    IsScalarTower.of_algebraMap_smul fun _ ↦ congrFun rfl
  exact valuationSubringAtPrime_comapMaximalIdeal_eq S.toValuationSubring
    (IsDiscreteValuationRing.not_a_field S.toValuationSubring)

/-- Places of `F` over `Fq` that differ from `R` correspond to the height-one primes of the
integral closure `integralClosure Fq[π] F`. This is the bundled `Place` replacement for the
`ValuationSubring`-based equivalence in `BasicVS`. -/
def place_equiv_primes :
    {S : Place Fq F // S ≠ R} ≃
      IsDedekindDomain.HeightOneSpectrum (integralClosure Fq[π] F) where
  toFun := fun ⟨S, hSR⟩ =>
    𝔭 Fq R S hSR
  invFun p := ⟨Place.ofValuationSubring Fq (p.valuation F).valuationSubring,
    prime_place_ne_R Fq R p⟩
  left_inv := fun ⟨S, hSR⟩ => by
    apply Subtype.ext
    apply Place.valuationSubring_injective
    change ((𝔭 Fq R S hSR).valuation F).valuationSubring = S.toValuationSubring
    rw [← valuationSubringAtPrime_eq_valuationSubring]
    exact localization_at_𝔭_eq_valuationSubring Fq R S hSR
  right_inv p := by
    haveI : IsDedekindDomain ↥(integralClosure Fq[π] F).toSubring :=
      inferInstanceAs (IsDedekindDomain (integralClosure Fq[π] F))
    haveI : IsFractionRing ↥(integralClosure Fq[π] F).toSubring F :=
      inferInstanceAs (IsFractionRing (integralClosure Fq[π] F) F)
    simp only [𝔭]
    exact comapMaximalIdeal_valuationSubring_valuation
      (R := (integralClosure Fq[π] F).toSubring) p

set_option backward.isDefEq.respectTransparency false in
open Localization in
/-- The integral closure `integralClosure Fq[π] F` and the coefficient ring `coeffRing Fq R`
have the same underlying subring of `F`. -/
theorem coeffRing_eq_R :
    (integralClosure Fq[π] F).toSubring = (coeffRing Fq R).toSubring := by
  have heq : (⨅ v' : IsDedekindDomain.HeightOneSpectrum (integralClosure Fq[π] F),
      (Localization.subalgebra.ofField F _
        v'.asIdeal.primeCompl_le_nonZeroDivisors).toSubring)
      = (⊥ : Subalgebra (integralClosure Fq[π] F) F).toSubring := by
    ext x
    simp [← IsDedekindDomain.HeightOneSpectrum.iInf_localization_eq_bot
      (integralClosure Fq[π] F) F]
  rw [← Algebra.toSubring_bot _ ((integralClosure Fq[π] F).toSubring), ← heq,
    coeffRing_toSubring_eq_iInf]
  symm
  apply Equiv.iInf_congr (place_equiv_primes Fq R) (fun ⟨S, hSR⟩ ↦ ?_)
  rw [show (place_equiv_primes Fq R) ⟨S, hSR⟩ = 𝔭 Fq R S hSR from rfl,
    ← valuationSubringAtPrime_toSubring, localization_at_𝔭_eq_valuationSubring Fq R S hSR]

set_option backward.isDefEq.respectTransparency false in
theorem coeffRing_eq_integralClosure :
    (coeffRing Fq R) = (integralClosure Fq[π] F).restrictScalars Fq :=
  Subalgebra.toSubring_injective (coeffRing_eq_R Fq R).symm

set_option backward.isDefEq.respectTransparency false in
instance inst_isIntegralClosure : IsIntegralClosure (coeffRing Fq R) Fq[π] F := by
  change IsIntegralClosure (coeffRing Fq R).toSubring Fq[π].toSubring F
  rw [← coeffRing_eq_R Fq R]
  apply integralClosure.isIntegralClosure

instance coeffRing_isDedekindDomain : IsDedekindDomain (coeffRing Fq R) :=
  IsIntegralClosure.isDedekindDomain Fq[π] (fieldAdjoinPole Fq R) F (coeffRing Fq R)

lemma IsCoeffRing.isDedekindDomain (A : Type u) [CommRing A]
    [Algebra A F] [FaithfulSMul A F] [IsCoeffRing Fq R A] : IsDedekindDomain A :=
  IsDedekindDomain.of_ringEquiv (isCoeffRingEquivCoeffRing Fq R A)

theorem IsCoeffRing.isDomain (A : Type u) [CommRing A] [Algebra A F]
    [FaithfulSMul A F] [IsCoeffRing Fq R A] : IsDomain A :=
  (IsCoeffRing.isDedekindDomain Fq R A).toIsDomain

set_option backward.isDefEq.respectTransparency false in
instance inst_isFractionRing : IsFractionRing (coeffRing Fq R) F :=
  IsIntegralClosure.isFractionRing_of_finite_extension
    Fq[π] (fieldAdjoinPole Fq R) F (coeffRing Fq R)

set_option backward.isDefEq.respectTransparency false in
theorem IsCoeffRing.isFractionRing (A : Type u) [CommRing A] [Algebra A F] [FaithfulSMul A F]
    [IsCoeffRing Fq R A] : IsFractionRing A F := by
  rw [IsFractionRing.isFractionRing_iff_of_base_ringEquiv F (isCoeffRingEquivCoeffRing Fq R A)]
  convert inst_isFractionRing Fq R
  · congr 1
    simp only [RingEquiv.toRingHom_eq_coe, Algebra.algebraMap_self, RingHomCompTriple.comp_eq]
    ext x
    obtain ⟨y, rfl⟩ := (isCoeffRingEquivCoeffRing Fq R A).surjective x
    simp only [RingHom.coe_comp, RingHom.coe_coe, Function.comp_apply, RingEquiv.symm_apply_apply]
    rw [isCoeffRingEquivCoeffRing_apply]
    aesop

instance : Algebra.IsIntegral ↥Fq[π] ↥(coeffRing Fq R) :=
  Algebra.isIntegral_def.mpr fun x ↦ IsIntegralClosure.isIntegral _ F x

instance inst_isAlgebraic : Algebra.IsAlgebraic Fq[π] (coeffRing Fq R) :=
  Algebra.IsIntegral.isAlgebraic

open Polynomial

section AbsoluteValue

variable [Finite Fq]

local instance : Fintype Fq := Fintype.ofFinite Fq

def abv : AbsoluteValue ↥Fq[π] ℤ where
  toFun r  := cardPowDegree ((Polynomial.algEquiv_adjoinPole Fq R).symm r)
  map_mul' := by simp
  nonneg'  := by simp
  eq_zero' := by simp
  add_le' r s := by
    rw [map_add]
    exact cardPowDegree.add_le
      ((algEquiv_adjoinPole Fq R).symm r) ((algEquiv_adjoinPole Fq R).symm s)

def habv : (abv Fq R).IsAdmissible (R := Fq[π]) where
  map_lt_map_iff' {r} {s} := by
    simp only [abv, AbsoluteValue.coe_mk, MulHom.coe_mk]
    rw [cardPowDegreeIsAdmissible.map_lt_map_iff']
    rfl
  card x := cardPowDegreeIsAdmissible.card x
  exists_partition' n ε hε {b} hb A := by
    let c := (Polynomial.algEquiv_adjoinPole Fq R).symm b
    have hc : c ≠ 0 := by simp [c, hb]
    let B := (Polynomial.algEquiv_adjoinPole Fq R).symm.toFun.comp A
    obtain ⟨t, ht⟩ := cardPowDegreeIsAdmissible.exists_partition'
      n hε hc B
    use t
    intro n m h
    specialize ht n m h
    simp only [AlgEquiv.toEquiv_eq_coe, Equiv.toFun_as_coe, EquivLike.coe_coe, Function.comp_apply,
      zsmul_eq_mul, B, c] at ht
    simp_rw [abv, AbsoluteValue.coe_mk, MulHom.coe_mk, _root_.map_sub, zsmul_eq_mul]
    -- The `%` on `Fq[π]` is transported along `algEquiv_adjoinPole`, so both sides agree
    -- definitionally once the equiv is peeled off.
    convert ht <;> exact (AlgEquiv.symm_apply_eq (algEquiv_adjoinPole Fq R)).mpr rfl

instance : Infinite ↥Fq[π] :=
  Transcendental.infinite (x := (⟨pole Fq R, Algebra.self_mem_adjoin_singleton _ _⟩ : Fq[π]))
    ((transcendental_algebraMap_iff Subtype.val_injective).mp
      (Polynomial.transcendental_pole Fq R))

section ClassGroup

instance fintype_classGroup : Fintype (ClassGroup (coeffRing Fq R)) := by
  classical
  exact ClassGroup.fintypeOfAdmissibleOfFinite (fieldAdjoinPole Fq R) F (habv Fq R)

lemma finite_classGroup (A : Type u) [CommRing A] [IsDomain A]
    [Algebra A F] [FaithfulSMul A F] [IsCoeffRing Fq R A] :
    Finite (ClassGroup A) :=
  Finite.of_equiv _ (RingEquiv.classGroupEquiv (isCoeffRingEquivCoeffRing Fq R A)).symm.toEquiv

def IsCoeffRing.classNumber (A : Type u) [CommRing A] [IsDomain A]
    [Algebra A F] [FaithfulSMul A F] [IsCoeffRing Fq R A] : ℕ :=
  Nat.card (ClassGroup A)

theorem IsCoeffRing.classNumber_ne_zero (A : Type u) [CommRing A]
    [IsDomain A] [Algebra A F] [FaithfulSMul A F] [IsCoeffRing Fq R A] :
    IsCoeffRing.classNumber Fq R A ≠ 0 := by
  unfold classNumber
  exact Nat.card_ne_zero.mpr ⟨instNonemptyOfInhabited, finite_classGroup Fq R A⟩

end ClassGroup

end AbsoluteValue

section HeightOneSpectrum

open IsDedekindDomain

omit [Algebra (RatFunc Fq) F] [FunctionField Fq F] [IsScalarTower Fq (RatFunc Fq) F]
  [Algebra.IsSeparable (fieldAdjoinPole Fq R) F] in
lemma prime_pole : Prime (⟨coeffRing.pole Fq R,
    Algebra.self_mem_adjoin_singleton Fq (pole Fq R)⟩ : Fq[π]) := by
  let x := algEquivOfTranscendental (R := Fq) (pole Fq R) (transcendental_pole Fq R)
    Polynomial.X
  have hx : Prime x := (MulEquiv.prime_iff (algEquivOfTranscendental Fq (pole Fq R)
    (transcendental_pole Fq R))).mpr prime_X
  convert hx
  rw [algEquivOfTranscendental_apply_X Fq (pole Fq R) (transcendental_pole Fq R)]

omit [Algebra (RatFunc Fq) F] [FunctionField Fq F] [IsScalarTower Fq (RatFunc Fq) F]
  [Algebra.IsSeparable (fieldAdjoinPole Fq R) F] in
lemma prime_pole_sub_C (c : Fq) : Prime (⟨coeffRing.pole Fq R - (algebraMap Fq _ c), by
    have := Polynomial.aeval_mem_adjoin_singleton Fq (p := X - (algebraMap Fq _ c)) (pole Fq R)
    simpa using this⟩ : Fq[π]) := by
  let x := algEquivOfTranscendental (R := Fq) (pole Fq R) (transcendental_pole Fq R)
    (Polynomial.X - (C c))
  have hx : Prime x := (MulEquiv.prime_iff (algEquivOfTranscendental Fq (pole Fq R)
    (transcendental_pole Fq R))).mpr (prime_X_sub_C c)
  convert hx
  simp

instance : Nontrivial (HeightOneSpectrum Fq[π]) where
  exists_pair_ne := by
    let P := HeightOneSpectrum.ofPrime (Ideal.prime_span_singleton_iff.mpr (prime_pole Fq R))
    use P, (HeightOneSpectrum.ofPrime
      (Ideal.prime_span_singleton_iff.mpr (prime_pole_sub_C Fq R 1)))
    simp only [HeightOneSpectrum.ofPrime, map_one, ne_eq, HeightOneSpectrum.mk.injEq, P]
    intro h
    apply Ideal.IsPrime.one_notMem P.isPrime
    let p : Fq[π] := ⟨pole Fq R, Algebra.self_mem_adjoin_singleton Fq (pole Fq R)⟩
    let p1 : Fq[π] := ⟨pole Fq R - 1, by
      have := Polynomial.aeval_mem_adjoin_singleton Fq (p := X - 1) (pole Fq R)
      simpa using this⟩
    have hsub : p - p1 = 1 := by simp [Subtype.ext_iff, p, p1]
    simp only [← hsub, HeightOneSpectrum.ofPrime_asIdeal, P]
    exact Ideal.sub_mem _ (Ideal.mem_span_singleton_self p) (h ▸ Ideal.mem_span_singleton_self p1)

instance : Nontrivial (HeightOneSpectrum (coeffRing Fq R)) :=
  Algebra.IsIntegral.nontrivial_heightOneSpectrum Fq[π] (coeffRing Fq R)

theorem IsCoeffRing.nontrivial_heightOneSpectrum (A : Type u) [CommRing A] [Algebra A F]
    [FaithfulSMul A F] [IsCoeffRing Fq R A] : Nontrivial (HeightOneSpectrum A) :=
  HeightOneSpectrum.RingEquiv.nontrivial_heightOneSpectrum (isCoeffRingEquivCoeffRing Fq R A)

end HeightOneSpectrum

end integralClosure

end CoeffRing

end
