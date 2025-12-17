import DrinfeldModules.ForMathlib.FieldTheory.RatFunc.Basic
import DrinfeldModules.CoeffRing.Defs
import DrinfeldModules.ForMathlib.NumberTheory.FunctionField.Rosen.PrimeDegreeFinite
import DrinfeldModules.ForMathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.Algebra.Polynomial.Degree.CardPowDegree
import Mathlib.NumberTheory.ClassNumber.Finite
import Mathlib.RingTheory.KrullDimension.Basic
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.DedekindDomain.AdicValuation

/-
TODO :
- add `Algebra.self_mem_adjoin_singleton` to simp set
-/

set_option autoImplicit false -- DO NOT DELETE BEFORE PRing


noncomputable section
section isRankOneDiscrete

variable {Γ A: Type*} [LinearOrderedCommGroupWithZero Γ] [Ring A] (v : Valuation A Γ)
  [v.IsRankOneDiscrete]

open WithZero

theorem Valuation.isRankOneDiscrete_eq_pow {π : A} (hπ : v.IsUniformizer π) (a : A) (h : v a ≠ 0) :
    ∃ n : ℤ, v a = v π ^ n := by
  have := Valuation.IsUniformizer.zpowers_eq_valueGroup hπ
  have hmem : (Units.mk0 (v a) h : Γˣ) ∈ MonoidWithZeroHom.valueGroup v := by
    refine MonoidWithZeroHom.mem_valueGroup v (by simp)
  rw [this] at hmem
  rw [Subgroup.mem_zpowers_iff] at hmem
  obtain ⟨n, hn⟩ := hmem
  use n
  simp_all
  norm_cast
  simp_all



example {π : A} (hπ : v.IsUniformizer π) (a : A) : ℤᵐ⁰ := by
  -- obtain ⟨π, hπ⟩ : ∃ π : A, v.IsUniformizer π := sorry
  exact
    if h : v a = 0 then (0 : ℤᵐ⁰) else by
    let y := v a
    let n := (Valuation.isRankOneDiscrete_eq_pow v hπ a h).choose
    exact exp n


def Valuation.IsRankOneDiscrete.normalised : Valuation A ℤᵐ⁰ :=
  sorry

end isRankOneDiscrete

section AdicValuation

open IsDedekindDomain

variable {R : Type*} (K : Type*) [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] (v : HeightOneSpectrum R)

-- This is in Mathlib
open scoped algebraMap in
theorem IsDedekindDomain.HeightOneSpectrum.valuation_div_le_one_iff
    (a : R) {b : R} (hb : b ≠ 0) (h : b ∈ v.asIdeal → a ∉ v.asIdeal) :
    (valuation K v) (a / b) ≤ 1 ↔ b ∉ v.asIdeal := sorry

open scoped algebraMap in
theorem IsDedekindDomain.HeightOneSpectrum.valuation_exists_uniformizer' :
    ∃ (π : R), (valuation K v) π = WithZero.exp (-1) := by
  have ⟨π, hπ⟩ := IsDedekindDomain.HeightOneSpectrum.intValuation_exists_uniformizer v
  use π
  grind [IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]

open Localization HeightOneSpectrum

instance : IsDedekindDomain (subalgebra.ofField K _ v.asIdeal.primeCompl_le_nonZeroDivisors) :=
  IsLocalization.AtPrime.isDedekindDomain R v.asIdeal
    (subalgebra.ofField K _ v.asIdeal.primeCompl_le_nonZeroDivisors)

instance : IsLocalRing (subalgebra.ofField K _ v.asIdeal.primeCompl_le_nonZeroDivisors) :=
  IsLocalization.AtPrime.isLocalRing
    (subalgebra.ofField K _ v.asIdeal.primeCompl_le_nonZeroDivisors) v.asIdeal

/-- Given a Dedekind domain `R` in `K`, its field of fractions, the localization of `R` at
a prime is a valuation subring of `K`. -/
def IsDedekindDomain.ValuationSubring.ofPrime : ValuationSubring K := ValuationSubring.ofSubring
    (subalgebra.ofField K _ v.asIdeal.primeCompl_le_nonZeroDivisors).toSubring (fun x ↦
      by simpa [IsLocalization.IsInteger] using ValuationRing.isInteger_or_isInteger
          (subalgebra.ofField K _ v.asIdeal.primeCompl_le_nonZeroDivisors) x)

open ValuationSubring

open scoped algebraMap in
theorem ofPrime_le_valuationValuationSubring : ofPrime K v ≤ (valuation K v).valuationSubring := by
  rintro x ⟨a, s, hs, rfl⟩
  suffices (valuation K v) (a / (s : K)) ≤ 1 by rwa [division_def (a : K) s] at this
  rwa [valuation_div_le_one_iff (K := K) v a (by aesop) (fun _ ↦ by contradiction)]

instance : Algebra R (ofPrime K v) :=
  (subalgebra.ofField K _ v.asIdeal.primeCompl_le_nonZeroDivisors).algebra'

instance : IsScalarTower R (ofPrime K v) K := IsScalarTower.of_algebraMap_eq (fun _ ↦ rfl)

instance : FaithfulSMul R (ofPrime K v) := by
  simpa [faithfulSMul_iff_algebraMap_injective, Function.Injective.of_comp_iff
    (FaithfulSMul.algebraMap_injective (ofPrime K v) K),
    IsScalarTower.algebraMap_eq R (ofPrime K v) K] using IsFractionRing.injective R K

instance : IsDedekindDomain (ofPrime K v) :=
  IsLocalization.AtPrime.isDedekindDomain R v.asIdeal
  (subalgebra.ofField K _ v.asIdeal.primeCompl_le_nonZeroDivisors)

open WithZero in
open scoped algebraMap in
theorem ofPrimeIdealOfLE_valuationSubring_eq : (ofPrime K v).idealOfLE (valuation K v).valuationSubring
    (ofPrime_le_valuationValuationSubring ..) = IsLocalRing.maximalIdeal (ofPrime K v) := by
  let π : IsDedekindDomain.HeightOneSpectrum (ofPrime K v) := {
    asIdeal := (ofPrime K v).idealOfLE (valuation K v).valuationSubring
      (ofPrime_le_valuationValuationSubring ..)
    isPrime := ValuationSubring.prime_idealOfLE _ _ (ofPrime_le_valuationValuationSubring ..)
    ne_bot := by
      simp only [ValuationSubring.idealOfLE, Submodule.ne_bot_iff, Ideal.mem_comap]
      obtain ⟨π, hπ⟩ := IsDedekindDomain.HeightOneSpectrum.valuation_exists_uniformizer' K v
      use (algebraMap R (ofPrime K v) π)
      constructor
      · rw [Valuation.mem_maximalIdeal_iff K (valuation K v)]
        change (valuation K v) π < 1
        rw [hπ, ← WithZero.exp_zero]
        grind [WithZero.exp_lt_exp]
      · have := (WithZero.exp_ne_zero (a := (1 : ℤ))).symm
        aesop
  }
  simpa only [IsLocalRing.isMaximal_iff, ValuationSubring.idealOfLE] using π.isMaximal

theorem ofPrime_eq_valuationSubring : ofPrime K v = (valuation K v).valuationSubring := by
  apply ValuationSubring.toLocalSubring_injective
  apply IsMax.eq_of_le (ValuationSubring.isMax_toLocalSubring (ofPrime K v))
  use (ofPrime_le_valuationValuationSubring ..)
  change IsLocalHom (ValuationSubring.inclusion ..)
  simp only [(IsLocalRing.local_hom_TFAE
    (ValuationSubring.inclusion _ _ (ofPrime_le_valuationValuationSubring K v))).out 0 3]
  convert le_rfl
  simpa [ValuationSubring.idealOfLE] using ofPrimeIdealOfLE_valuationSubring_eq K v

end AdicValuation

-- X : Should these be PRed?
-- They are not strictly needed because one can use `SetLike.coe_injective <| by simp` instead.
section Algebra

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
  {ι : Sort*} (S : ι → Subalgebra R A)

@[simp]
theorem sInf_toSubring (S : Set (Subalgebra R A)) :
    (sInf S).toSubring = sInf (Subalgebra.toSubring '' S) :=
  SetLike.coe_injective <| by simp

@[simp]
theorem Algebra.iInf_toSubring : (iInf S).toSubring = ⨅ (i : ι), (S i).toSubring :=
  SetLike.coe_injective <| by simp

end Algebra

namespace Subalgebra

variable (A : Type*) [CommRing A] (R : Subring A)

-- TODO : PR
theorem bot_toSubring : (⊥ : Subalgebra R A).toSubring = R := by
  aesop (add norm mem_carrier.symm)

variable {R L : Type*} [CommRing R] [CommRing L] [Algebra R L]
    {K K' : Subalgebra R L} (h : K ≤ K')

variable (F : Type*) [CommSemiring F] [Algebra F K]

end Subalgebra

section Valuation.IsRankOneDiscrete

open Multiplicative WithZero Valuation IsRankOneDiscrete

variable (F : Type*) [Field F] (v₁ v₂ : Valuation F ℤᵐ⁰) (h : v₁.IsEquiv v₂)
variable [v₁.IsRankOneDiscrete] [v₂.IsRankOneDiscrete]

open IsFractionRing in
theorem exists_pow_Uniformizer' {K : Type*} [Field K]
    {v : Valuation K ℤᵐ⁰} [hv : v.IsRankOneDiscrete] {r : K} (hr : r ≠ 0)
    (π : v.Uniformizer) : ∃ (n : ℤ), ∃ (u : v.valuationSubringˣ), ↑r = (π.val : K) ^ n * ↑↑u := by
  have : IsFractionRing v.valuationSubring K :=
    ValuationSubring.instIsFractionRingSubtypeMem v.valuationSubring
  obtain heq := IsFractionRing.mk'_num_den' v.valuationSubring r
  rw [← heq]
  obtain ⟨n₁, u₁, h₁⟩ := Valuation.exists_pow_Uniformizer (r := num v.valuationSubring r) (by simp [hr]) π
  obtain ⟨n₂, u₂, h₂⟩ := Valuation.exists_pow_Uniformizer (r := den v.valuationSubring r) (by simp) π
  change ∃ (n : ℤ), ∃ (u : v.valuationSubringˣ), (num (↥v.valuationSubring) r) / ((den (↥v.valuationSubring) r) : K) = ↑π.val ^ n * ↑u
  rw [h₁, h₂]
  simp
  use n₁ - (n₂ : ℤ)
  use (u₁ * u₂⁻¹)
  push_cast
  field_simp
  rw [mul_comm]
  field_simp
  rw [← Subring.coe_mul v.valuationSubring.toSubring ↑u₂⁻¹ ↑u₂]
  rw [← Units.val_mul u₂⁻¹ u₂]
  rw [inv_mul_cancel u₂]
  simp
  refine Eq.symm (zpow_natCast_sub_natCast₀ ?_ n₁ n₂)
  exact Uniformizer.ne_zero π

end Valuation.IsRankOneDiscrete

section adjoin

noncomputable section

-- TODO : PR this (`A[a] → A(↑a)`) with the other two maps (`A[a] → A[↑a]`) and (`A(a) → A(↑a)`).

open IntermediateField

variable {A B C : Type*} [Field A] [CommRing B] [Field C] [Algebra A B] [Algebra B C] [Algebra A C]

variable [IsScalarTower A B C] (a : B)

variable (C) in
def RingHom.adjoin_algebraMapEquiv [FaithfulSMul B C] :
    Algebra.adjoin A {a} ≃+* Algebra.adjoin A {(algebraMap B C) a} := by
  apply RingEquiv.ofBijective (RingHom.ofAlgebra.adjoin_algebraMap a)
  refine (Function.bijective_iff_existsUnique ⇑(ofAlgebra.adjoin_algebraMap a)).mpr ?_
  intro y
  induction y using Algebra.adjoin_singleton_induction with | f p =>
  use ⟨p.aeval a, by simp⟩
  constructor
  · ext
    simp [Polynomial.aeval_algebraMap_apply]
  · intro y hy
    simp_all [Subtype.eq_iff, Polynomial.aeval_algebraMap_apply]

-- `A[a] → A[↑a]`
-- `A(a) → A(↑a)`

-- `A[a] → A(↑a)`
-- Xavier: How should we PR this? (Is there a more general statement that would subsume this?)
-- I think this is ok, but it should be in the `IntermediateField` namespace (added)
noncomputable def RingHom.algebraAdjoinAdjoinAlgebraMap :
    Algebra.adjoin A {a} →+* A⟮((algebraMap B C) a)⟯ := by
  apply RingHom.comp _ (RingHom.ofAlgebra.adjoin_algebraMap (A := A) (C := C) a)
  exact (Subalgebra.inclusion <| algebra_adjoin_le_adjoin A {((algebraMap B C) a)}).toRingHom

instance algebraAdjoinAdjoin.algebraMap : Algebra (Algebra.adjoin A {a}) A⟮(algebraMap B C) a⟯ :=
  RingHom.toAlgebra (RingHom.algebraAdjoinAdjoinAlgebraMap _)

instance : SMul (Algebra.adjoin A {a}) A⟮(algebraMap B C) a⟯ :=
  (algebraAdjoinAdjoin.algebraMap _).toSMul

instance : IsScalarTower (Algebra.adjoin A {a}) A⟮(algebraMap B C) a⟯ C :=
  IsScalarTower.of_algebraMap_eq' (by rfl)

end

end adjoin

section Polynomial

variable (R : Type*) [CommRing R]

variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]

variable (L : Type*) [Field L] [Algebra R L] {v : Valuation L Γ}

open Polynomial in
lemma valuation_aeval_monomial_le_valuation_pow
  (hv : ∀ a : R, a ≠ 0 → v (algebraMap R L a) ≤ 1) (w : L) (n : ℕ) {a : R} (ha : a ≠ 0) :
    v ((monomial n a).aeval w) ≤ (v w) ^ n := by
  simp [← C_mul_X_pow_eq_monomial, map_mul, map_pow]
  refine mul_le_of_le_one_left' (hv a ha)

open Polynomial in
theorem valuation_aeval_le_valuation_X_pow_natDegree_of_one_lt_valuation_X (w : L)
    (hpos : 1 < v w) (hv : ∀ a : R, a ≠ 0 → v (algebraMap R L a) ≤ 1)
    {p : Polynomial R} : v (p.aeval w) ≤ v w ^ p.natDegree := by
  nth_rw 1 [as_sum_range p, map_sum]
  apply Valuation.map_sum_le _
  · intro i hi
    simp
    refine mul_le_of_le_one_of_le ?_ ?_
    · by_cases h : p.coeff i = 0
      · simp_all
      · apply hv _ h
    · refine pow_le_pow_right₀ ?_ ?_
      · exact hpos.le
      · exact Finset.mem_range_succ_iff.mp hi

end Polynomial

section IsNoetherian

-- TODO: PR these generalizations

theorem isNoetherian_of_surjective' {R S M P : Type*} [Semiring R] [Semiring S] (σ : R →+* S)
    [RingHomSurjective σ]
    [AddCommMonoid M] [AddCommMonoid P] [Module R M] [Module S P] (f : M →ₛₗ[σ] P)
    (hf : LinearMap.range f = ⊤) [IsNoetherian R M] :
    IsNoetherian S P :=
  ⟨fun s =>
    have : (s.comap f).map f = s := Submodule.map_comap_eq_self <| hf.symm ▸ le_top
    this ▸ (IsNoetherian.noetherian _).map _⟩

theorem isNoetherian_of_linearEquiv' {R S M P : Type*} [Semiring R] [Semiring S] (σ : R →+* S)
    {σ' : S →+* R} [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
    [AddCommMonoid M] [AddCommMonoid P] [Module R M] [Module S P] (f : M ≃ₛₗ[σ] P)
    [IsNoetherian R M]  : IsNoetherian S P :=
  isNoetherian_of_surjective' σ f.toLinearMap f.range

theorem LinearEquiv.isNoetherian_iff' {R S M P : Type*} [Semiring R] [Semiring S] (σ : R →+* S)
    {σ' : S →+* R} [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
    [AddCommMonoid M] [AddCommMonoid P] [Module R M] [Module S P] (f : M ≃ₛₗ[σ] P) :
     IsNoetherian R M ↔ IsNoetherian S P :=
  ⟨fun _ ↦ isNoetherian_of_linearEquiv' σ f, fun _ ↦ isNoetherian_of_linearEquiv' σ' f.symm⟩

end IsNoetherian

section Ring

local instance {R S : Type*} [CommRing S] [CommRing R] (e : R ≃+* S) :
    RingHomInvPair e.toRingHom e.symm.toRingHom where
  comp_eq := by simp
  comp_eq₂ := by simp

def RingHom.toLinearMap {R S : Type*} [CommRing S] [CommRing R] (e : R ≃+* S) :
    R ≃ₛₗ[e.toRingHom] S where
  toFun r        := e r
  map_add' r r'  := by simp
  map_smul' r r' := by simp
  invFun s       := e.symm s
  left_inv r     := by simp
  right_inv s    := by simp

-- TODO: PR
lemma Ring.dimensionLEOne_iff {R : Type*} [CommRing R] :
    Ring.DimensionLEOne R ↔ ∀ {p : Ideal R}, p ≠ ⊥ → p.IsPrime → p.IsMaximal :=
  ⟨fun _ _ a a_1 ↦ Ring.DimensionLEOne.maximalOfPrime a a_1, fun h ↦ ⟨h⟩⟩

theorem RingEquiv.dimensionLEOne {R S : Type*} [CommRing R] [CommRing S]
    [hS : Ring.DimensionLEOne S] (e : R ≃+* S) :
    Ring.DimensionLEOne R where
  maximalOfPrime {P} hP_ne hP_prime := by
    rw [← Ideal.map_comap_eq_self_of_equiv e.symm P,
      Ideal.isMaximal_map_iff_of_bijective _ e.symm.bijective]
    apply (Ring.dimensionLEOne_iff.mp hS) ?_ (P.comap_isPrime e.symm)
    simp [Ideal.map_eq_bot_iff_of_injective e.injective, hP_ne]

theorem RingEquiv.isNoetherianRing {R S : Type*} [CommRing R] [CommRing S]
    [hS : IsNoetherianRing S] (e : R ≃+* S) :
    IsNoetherianRing R := by
  rw [isNoetherianRing_iff, LinearEquiv.isNoetherian_iff' e.toRingHom (RingHom.toLinearMap e)]
  exact hS

theorem RingEquiv.isIntegral_of {R S : Type*} [CommRing R] [CommRing S]
    (hS : ∀ {x : FractionRing S}, IsIntegral S x → ∃ y, (algebraMap S (FractionRing S)) y = x)
    (e : R ≃+* S) {x : FractionRing R} (hx : IsIntegral R x) :
    ∃ y, (algebraMap R (FractionRing R)) y = x := by
  set e' : FractionRing R ≃+* FractionRing S := IsFractionRing.ringEquivOfRingEquiv e with he'
  have hx' : IsIntegral S (e' x) := by
    let : Algebra R S := e.toRingHom.toAlgebra
    have heq (r : R) : (algebraMap R S) r = e r := rfl
    have (r : R) : (algebraMap R (FractionRing S)) r =
        (algebraMap S (FractionRing S)) (algebraMap R S r) := rfl
    rw [he', RingEquiv.isIntegral_iff e.symm]
    · let f : FractionRing R ≃ₐ[R] FractionRing S :=
      { e' with
        commutes' r := by  simp [he', this, heq] }
      exact (isIntegral_algEquiv f).mpr hx
    · ext s
      simp [this, heq, apply_symm_apply]
  obtain ⟨y', hy'⟩ := hS hx'
  use e.symm y'
  rw [← IsFractionRing.ringEquivOfRingEquiv_algebraMap (K := FractionRing S) e.symm, hy', he',
    ← IsFractionRing.ringEquivOfRingEquiv_symm, symm_apply_apply]

theorem RingEquiv.isDedekindDomain {R S : Type*} [CommRing S] [hS : IsDedekindDomain S]
    [CommRing R] (e : R ≃+* S) : IsDedekindDomain R := by
  rw [isDedekindDomain_iff R (FractionRing R)]
  refine ⟨MulEquiv.isDomain _ (e : R ≃* S), RingEquiv.isNoetherianRing e,
    RingEquiv.dimensionLEOne e, ?_⟩
  rw [isDedekindDomain_iff S (FractionRing S)] at hS
  exact RingEquiv.isIntegral_of hS.2.2.2 e

end Ring

universe u

section LinearOrderedCommGroupWithZero

open IsDedekindDomain.HeightOneSpectrum Polynomial WithZero

variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]

-- NOTE: I have changed `Type*` to `Type u` because of problems with universes (TODO: generalize)
variable (Fq : Type*) [Field Fq] (F : Type u) [Field F] (v : Valuation F Γ)

variable {F}

lemma RatFunc.denom_eq_one_of_adic_valuations_le_one {K : Type*} [Field K] (B : Type*) [CommRing B]
    [Algebra B (RatFunc K)] [DecidableEq (RatFunc K)] [Fintype K]
    (hB : ∀ (x : B) (w : Valuation (RatFunc K) ℤᵐ⁰) [IsTrivialOnConstants K w] [w.IsRankOneDiscrete]
      (_ : ¬ w.IsEquiv (FunctionField.inftyValuation K)), w (algebraMap B (RatFunc K) x) ≤ 1) :
    ∀ (x : B), (algebraMap B (RatFunc K) x).denom = 1 := by
  revert hB
  contrapose!
  rintro ⟨b, hb1⟩
  have hb0 : ((algebraMap B (RatFunc K)) b).denom ≠ 0 :=
    RatFunc.denom_ne_zero ((algebraMap B (RatFunc K)) b)
  obtain ⟨p, hp_irred, hp_dvd⟩ :
      ∃ p, Irreducible p ∧ p ∣ ((algebraMap B (RatFunc K)) b).denom := by
    apply WfDvdMonoid.exists_irreducible_factor _ hb0
    rwa [(RatFunc.monic_denom _).isUnit_iff]
  set mp : IsDedekindDomain.HeightOneSpectrum K[X] :=
    ofPrime (Ideal.prime_span_singleton_iff.mpr hp_irred.prime)
  have hmp : mp.asIdeal = Ideal.span {p} := rfl
  use b, mp.valuation _
  rw [← RatFunc.num_div_denom ((algebraMap B (RatFunc K)) b), Valuation.map_div,
    div_eq_mul_inv]
  have : 1 ≤ mp.valuation _ ((algebraMap _ (RatFunc K)) ((algebraMap B (RatFunc K)) b).num) := by
    rw [← not_lt, valuation_lt_one_iff_dvd, hmp, span_singleton_dvd_span_singleton_iff_dvd]
    exact fun this ↦ Irreducible.not_isUnit hp_irred
      (IsCoprime.isUnit_of_dvd' (RatFunc.isCoprime_num_denom _) this hp_dvd)
  rw [eq_of_le_of_ge (valuation_le_one mp _) this, one_mul,
    one_lt_inv₀ (by simp [Valuation.pos_iff, hb0]), valuation_lt_one_iff_dvd, hmp,
    span_singleton_dvd_span_singleton_iff_dvd]
  exact ⟨inferInstance, isRankOneDiscrete_valuation _ mp,
    RatFunc.adicValuation_not_isEquiv_infty_valuation mp, hp_dvd⟩

open Function Multiplicative Set Valuation

lemma polynomial_isCoeffRing [DecidableEq (RatFunc Fq)] [Fintype Fq] :
    IsCoeffRing Fq (FunctionField.inftyValuation Fq) Fq[X] where
  reg p w hw htw hwv := by
    obtain ⟨u, hu, _⟩ := RatFunc.valuation_isEquiv_adic_of_not_isEquiv_infty_of_fintype hwv
    rw [Valuation.IsEquiv.le_one_iff_le_one hu]
    exact valuation_le_one u p
  univ B _ _ hB := by
    have hdenom : ∀ (x : B), (algebraMap B (RatFunc Fq) x).denom = 1 := by
      apply RatFunc.denom_eq_one_of_adic_valuations_le_one _
      convert hB
    have hnum (x : B) : (algebraMap B (RatFunc Fq) x).num = (algebraMap B (RatFunc Fq) x) := by
      conv_rhs => rw [← RatFunc.num_div_denom (algebraMap B (RatFunc Fq) x)]
      simp only [hdenom, _root_.map_one, div_one, RatFunc.coePolynomial]
    set f : B →+* Fq[X] := {
      toFun x       := (algebraMap B (RatFunc Fq) x).num
      map_one'      := by simp only [_root_.map_one, RatFunc.num_one]
      map_mul' x y  :=  by simpa using RatFunc.mul_num_of_denom_eq_one (hdenom x) (hdenom y)
      map_zero'     := by simp only [_root_.map_zero, RatFunc.num_zero]
      map_add' x y  := by simpa using RatFunc.add_num_of_denom_eq_one (hdenom x) (hdenom y)
    } with hf
    use f
    ext x
    simp only [hf, RingHom.coe_comp, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
      Function.comp_apply]
    rw [← RatFunc.coePolynomial, hnum x]

variable [Algebra Fq F]

open IntermediateField

--TODO: reorganize file
section Polynomial

variable [IsTrivialOnConstants Fq v] [p : IsCoeffRing.ExistsPole v (coeffRing Fq v)]

lemma Polynomial.aeval_pole_injective :
    Injective (aeval (R := Fq) (coeffRing.pole v (coeffRing Fq v))).toRingHom:= by
  set x := (coeffRing.pole v (coeffRing Fq v)) with hx_def
  rw [RingHom.injective_iff_ker_eq_bot, RingHom.ker_eq_bot_iff_eq_zero]
  intro p hp
  by_cases hd : p.natDegree = 0
  · rw [eq_C_of_natDegree_eq_zero hd] at hp ⊢
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C, _root_.map_eq_zero] at hp
    rwa [C_eq_zero]
  · by_contra hp0
    have hp_val : v ((aeval x.val).toRingHom p) = 0 := by simp_all
    have h1 : v ((algebraMap Fq F) p.leadingCoeff) = 1 :=
      IsTrivialOnConstants.trivial _ (leadingCoeff_ne_zero.mpr hp0)
    have hpv0 : v x ≠ 0 := ne_of_gt (lt_trans zero_lt_one (coeffRing.pole_spec v (coeffRing Fq v)))
    have hvd : ∀ {d : ℕ} (hd : d ∈ p.support),
        v ((algebraMap Fq F) (p.coeff d) * x ^ d) = v x ^ d := by
      intro d hd
      rw [Valuation.map_mul, _root_.map_pow, IsTrivialOnConstants.trivial _ (mem_support_iff.mp hd),
        one_mul]
    have hlc : v ((algebraMap Fq F) (p.coeff p.natDegree) * x ^ p.natDegree) =
        (v x) ^ p.natDegree := hvd (natDegree_mem_support_of_nonzero hp0)
    have hp_val' : v ((aeval x.val).toRingHom p) =
        v ((algebraMap Fq F) p.leadingCoeff * x ^ p.natDegree) := by
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_def, eval₂_def]
      apply map_sum_eq_of_lt _ (natDegree_mem_support_of_nonzero hp0)
      intro d hd
      have hd' : d ∈ p.support := by
        rw [← Finset.mem_coe] at hd ⊢
        exact mem_of_subset_of_mem (by simp only [Finset.coe_sdiff, diff_subset]) hd
      rw [hvd hd', hlc, pow_lt_pow_iff_right₀ ]
      · simp only [Finset.mem_sdiff, mem_support_iff, ne_eq, Finset.mem_singleton] at hd
        exact lt_of_le_of_ne (le_natDegree_of_mem_supp d hd') hd.2
      · exact (coeffRing.pole_spec v (coeffRing Fq v))
    simp only [h1, Valuation.map_mul, one_mul, Valuation.map_pow] at hp_val'
    rw [hp_val', pow_eq_zero_iff hd] at hp_val
    exact absurd hp_val hpv0

lemma Polynomial.aeval_algebraMap_pole_injective :
    Injective (aeval (R := Fq) (algebraMap _ F (coeffRing.pole v (coeffRing Fq v)))).toRingHom:= by
  intro a₁ a₂ h
  apply Polynomial.aeval_pole_injective Fq v (FaithfulSMul.algebraMap_injective _ F _)
  simpa [Polynomial.aeval_algebraMap_apply] using h

-- TODO: rename
set_option linter.unusedSectionVars false in --TODO: remove
lemma Polynomial.transcendental_pole : Transcendental Fq (coeffRing.pole v (coeffRing Fq v)) :=
    transcendental_iff_injective.mpr (Polynomial.aeval_pole_injective ..)

-- TODO: rename
lemma Polynomial.transcendental_algebraMap_pole : Transcendental Fq (algebraMap _ F (coeffRing.pole v (coeffRing Fq v))) :=
    transcendental_iff_injective.mpr (Polynomial.aeval_algebraMap_pole_injective _ _)

-- TODO: rename
abbrev R_aux : Subalgebra Fq (coeffRing Fq v) := Algebra.adjoin Fq {(coeffRing.pole v (coeffRing Fq v))}

abbrev K_aux : IntermediateField Fq F :=
  IntermediateField.adjoin Fq {algebraMap (coeffRing Fq v) F (coeffRing.pole v (coeffRing Fq v))}

def Polynomial.algEquiv_R_aux :
    Fq[X] ≃ₐ[Fq] (R_aux Fq v) :=
  ((Transcendental.equivPolynomialRangeAEval _ (Polynomial.transcendental_pole _ _))).trans
    ((Algebra.equivRangeAevalAdjoinSingleton (R := Fq) (coeffRing.pole v (coeffRing Fq v))))

instance : Algebra (R_aux Fq v) (RatFunc Fq) :=
  ((algebraMap _ _).comp (Polynomial.algEquiv_R_aux Fq v).symm.toRingHom).toAlgebra

instance : SMul (R_aux Fq v) (RatFunc Fq) := Algebra.toSMul

instance : Algebra (R_aux Fq v) (K_aux Fq v) := by
  unfold R_aux K_aux
  apply RingHom.toAlgebra
  apply RingHom.algebraAdjoinAdjoinAlgebraMap (coeffRing.pole v (coeffRing Fq v))

instance : Algebra (Algebra.adjoin Fq {algebraMap _ F (coeffRing.pole v (coeffRing Fq v))}) (K_aux Fq v) := by
  unfold K_aux
  apply RingHom.toAlgebra
  exact (Subalgebra.inclusion <| algebra_adjoin_le_adjoin _ {((algebraMap _ _) _)}).toRingHom

instance : IsFractionRing (R_aux Fq v) (K_aux Fq v) := by
  rw [IsFractionRing.isFractionRing_iff_of_base_ringEquiv (K_aux Fq v)
    (RingHom.adjoin_algebraMapEquiv (A := Fq) F (coeffRing.pole v (coeffRing Fq v)))]
  convert algebraAdjoinAdjoin.instIsFractionRingSubtypeMemSubalgebraAdjoinAdjoin Fq
      {(algebraMap (↥(coeffRing Fq v)) F) (coeffRing.pole v (coeffRing Fq v))}
  rw [Algebra.compHom_algebraMap_eq (↥(K_aux Fq v))
      (RingHom.adjoin_algebraMapEquiv F (coeffRing.pole v (coeffRing Fq v))).toRingHom]
  simp [RingHom.comp_assoc]
  rfl

instance : IsScalarTower (R_aux Fq v) (K_aux Fq v) F :=
  inferInstance

def RatFunc.ringEquiv_K_aux : RatFunc Fq ≃+* (K_aux Fq v) :=
  IsFractionRing.ringEquivOfRingEquiv (Polynomial.algEquiv_R_aux Fq v).toRingEquiv

end Polynomial

section integralClosure

variable [IsCoeffRing.ExistsPole v (coeffRing Fq v)] (w : Valuation F Γ) [w.IsRankOneDiscrete]
  [IsTrivialOnConstants Fq w]

lemma val_le_one_of_not_isEquiv (hw : ¬w.IsEquiv v)
    (x : Algebra.adjoin Fq {(coeffRing.pole v (coeffRing Fq v)).val} ) :
    w ((Algebra.adjoin Fq {(coeffRing.pole v (coeffRing Fq v)).val}).val.toRingHom x) ≤ 1 := by
  obtain ⟨p, hp⟩ := by simpa only
    [Algebra.adjoin_singleton_eq_range_aeval, AlgHom.mem_range] using x.2
  change w (x : F) ≤ 1
  simp only [← hp, Polynomial.aeval_def, Polynomial.eval₂_def]
  apply Valuation.map_sum_le _ (fun n hn ↦ ?_)
  rw [Valuation.map_mul, Valuation.map_pow]
  simp [IsTrivialOnConstants.trivial _ (Polynomial.mem_support_iff.mp hn)]
  exact pow_le_one₀ zero_le' ((coeffRing.pole v (coeffRing Fq v)).prop w hw)

lemma R_aux_le_integer (hw : ¬w.IsEquiv v) :
    ((R_aux Fq v).toSubring.map (algebraMap _ F)) ≤ w.valuationSubring.toSubring := by
  aesop (add norm [SetLike.le_def])

lemma R_aux_le_integer_apply (hw : ¬w.IsEquiv v) (x : R_aux Fq v) : w (algebraMap _ F x) ≤ 1 := by
  aesop

theorem integralClosure_R_aux_le_valuationSubring (hw : ¬w.IsEquiv v) :
    (integralClosure (R_aux Fq v) F).toSubring ≤ w.valuationSubring.toSubring := by
  intro x hx
  simp
  obtain ⟨p, hpm, heq⟩ := hx
  have hdeg : 1 ≤ p.natDegree := by
    by_contra!
    simp only [Nat.lt_one_iff, Polynomial.natDegree_eq_zero] at this
    obtain ⟨a, rfl⟩ := this
    aesop
  by_contra!
  rw [← Polynomial.eraseLead_add_C_mul_X_pow p, eval₂_add, eval₂_mul, eval₂_C, eval₂_X_pow] at heq
  replace heq : eval₂ (algebraMap (↥(R_aux Fq v)) F) x p.eraseLead =
    - (algebraMap (↥(R_aux Fq v)) F) p.leadingCoeff * x ^ p.natDegree := by grind
  replace heq := congr(w $heq)
  simp [Monic.leadingCoeff hpm] at heq
  obtain hle := valuation_aeval_le_valuation_X_pow_natDegree_of_one_lt_valuation_X (R_aux Fq v)
    (Γ := Γ) F x this (fun _ _ ↦ R_aux_le_integer_apply Fq v w hw _) (p := p.eraseLead)
  simp [aeval] at hle
  rw [heq, pow_le_pow_iff_right₀ this] at hle
  replace hle := le_trans hle (p.eraseLead_natDegree_le)
  grind

variable (hw : ¬w.IsEquiv v)

open Set

attribute [-instance] IsIntegralClosure.of_isIntegrallyClosed

instance : Algebra Fq (valuationSubring w) := RingHom.toAlgebra <|
    (algebraMap Fq F).codRestrict (valuationSubring w) (by simp)

instance : IsScalarTower Fq w.valuationSubring F :=
  IsScalarTower.of_algebraMap_eq (congrFun rfl)

theorem pole_mem_R : (coeffRing.pole v (coeffRing Fq v)).val ∈ (integralClosure (R_aux Fq v) F) := by
  simp only [R_aux, mem_integralClosure_iff]
  change IsIntegral (Algebra.adjoin Fq {(coeffRing.pole v (coeffRing Fq v))})
    (algebraMap _ F (algebraMap _ (coeffRing Fq v) (⟨(coeffRing.pole v (coeffRing Fq v)),
    Algebra.self_mem_adjoin_singleton Fq (coeffRing.pole v (coeffRing Fq v))⟩
    : (Algebra.adjoin Fq {(coeffRing.pole v (coeffRing Fq v))}))))
  exact isIntegral_algebraMap

-- TODO : Check why we need this?
-- When using `(integralClosure (R_aux Fq v) F)`, everything breaks - almost all associated
-- instances fail to synthesize.
def R : Subring F := (integralClosure (R_aux Fq v) F).toSubring

local instance : Algebra Fq (R Fq v) := (integralClosure (↥(R_aux Fq v)) F).algebra'

def g : R Fq v →+* w.valuationSubring where
  toFun x := ⟨x, integralClosure_R_aux_le_valuationSubring Fq v w hw (SetLike.coe_mem x)⟩
  map_one' := rfl
  map_mul' x y := by simp
  map_zero' := rfl
  map_add' x y := by simp

instance : IsScalarTower Fq (R Fq v) F := IsScalarTower.of_algebraMap_eq (congrFun rfl)

variable [Algebra (RatFunc Fq) F] [FunctionField Fq F] [IsScalarTower Fq (RatFunc Fq) F]
  [IsTrivialOnConstants Fq v]

local instance : FiniteDimensional (K_aux Fq v) F := by
  unfold K_aux
  apply FunctionField.finiteDimensional_of_transcendental
  apply Polynomial.transcendental_algebraMap_pole

local instance : Algebra.IsAlgebraic (R_aux Fq v) F := by
  have := IsLocalization.isAlgebraic (K_aux Fq v) (nonZeroDivisors (R_aux Fq v))
  apply Algebra.IsAlgebraic.trans (R_aux Fq v) (K_aux Fq v) F

instance : IsFractionRing (R Fq v) F := integralClosure.isFractionRing_of_algebraic (by simp)

open IsLocalRing in
theorem 𝔭_ne_bot [Algebra (RatFunc Fq) F] [IsScalarTower Fq (RatFunc Fq) F] [FunctionField Fq F] :
    (RingHom.ker ((residue w.valuationSubring).comp (g Fq v w hw))) ≠ ⊥ := by
  by_contra! hinj
  rw [← RingHom.injective_iff_ker_eq_bot] at hinj
  let f := IsFractionRing.lift (A := (R Fq v)) hinj (K := F)
  have hFin : FiniteDimensional Fq (ResidueField (w.valuationSubring)) :=
    FunctionField.residueField_finite (w.valuationSubring)
    (fun a ha ↦ by
      change (w.valuationSubring.valuation) ((algebraMap Fq F) a) = 1
      simp [Valuation.IsEquiv.eq_one_iff_eq_one
        (IsEquiv.symm (isEquiv_valuation_valuationSubring w)), IsTrivialOnConstants.trivial a ha])
  have : ¬ Algebra.IsAlgebraic Fq F := by
    refine Algebra.transcendental_iff_not_isAlgebraic.mp ?_
    use (algebraMap _ _ (RatFunc.X : RatFunc Fq))
    sorry -- Transcendental Fq ((algebraMap (RatFunc Fq) F) RatFunc.X)
  apply this
  apply @Algebra.IsAlgebraic.of_finite _ _ _ _ _ _ ?_
  let : Algebra F (ResidueField (w.valuationSubring)) := f.toAlgebra
  have : IsScalarTower Fq F (ResidueField (w.valuationSubring)) := by
    apply IsScalarTower.of_algebraMap_eq
    intro a
    rw [RingHom.algebraMap_toAlgebra f, IsScalarTower.algebraMap_apply _ (R Fq v) F _,
      IsFractionRing.lift_algebraMap]
    rfl -- TODO?: add a lemma for this
  letI : IsNoetherian Fq (ResidueField w.valuationSubring) :=
    isNoetherian_of_isNoetherianRing_of_finite Fq (ResidueField w.valuationSubring)
  exact FiniteDimensional.left Fq F (ResidueField w.valuationSubring)

def 𝔭 : IsDedekindDomain.HeightOneSpectrum (R Fq v) where
  asIdeal := (RingHom.ker ((IsLocalRing.residue w.valuationSubring).comp (g Fq v w hw)))
  isPrime :=
    have := RingHom.ker_isPrime ((IsLocalRing.residue (w.valuationSubring)))
    Ideal.comap_isPrime (g Fq v w hw) (RingHom.ker ((IsLocalRing.residue ↥w.valuationSubring)))
  ne_bot := 𝔭_ne_bot _ _ _ _

instance : IsDedekindDomain (R_aux Fq v) := (Polynomial.algEquiv_R_aux Fq v).symm.isDedekindDomain

instance [Algebra.IsSeparable (K_aux Fq v) F] : IsDedekindDomain (R Fq v) :=
  integralClosure.isDedekindDomain (R_aux Fq v) (K_aux Fq v) F

variable [Algebra.IsSeparable (K_aux Fq v) F]

open Localization

instance : IsDedekindDomain (subalgebra.ofField F _
    (𝔭 Fq v w hw).asIdeal.primeCompl_le_nonZeroDivisors) :=
  IsLocalization.AtPrime.isDedekindDomain (R Fq v) (𝔭 Fq v w hw).asIdeal
  (subalgebra.ofField F _ (𝔭 Fq v w hw).asIdeal.primeCompl_le_nonZeroDivisors)

instance : IsLocalRing (subalgebra.ofField F _
    (𝔭 Fq v w hw).asIdeal.primeCompl_le_nonZeroDivisors) :=
  IsLocalization.AtPrime.isLocalRing (subalgebra.ofField F _
    (𝔭 Fq v w hw).asIdeal.primeCompl_le_nonZeroDivisors) (𝔭 Fq v w hw).asIdeal

def R_𝔭 : ValuationSubring F := ValuationSubring.ofSubring
    (subalgebra.ofField F _ (𝔭 Fq v w hw).asIdeal.primeCompl_le_nonZeroDivisors).toSubring (fun x ↦
      by simpa [IsLocalization.IsInteger] using ValuationRing.isInteger_or_isInteger
          (subalgebra.ofField F _ (𝔭 Fq v w hw).asIdeal.primeCompl_le_nonZeroDivisors) x)

instance : Algebra (R Fq v) (R_𝔭 Fq v w hw) :=
  (subalgebra.ofField F _ (𝔭 Fq v w hw).asIdeal.primeCompl_le_nonZeroDivisors).algebra'

instance : IsScalarTower (R Fq v) (R_𝔭 Fq v w hw) F := IsScalarTower.of_algebraMap_eq (fun _ ↦ rfl)

instance : FaithfulSMul (R Fq v) (R_𝔭 Fq v w hw) := by
  rw [faithfulSMul_iff_algebraMap_injective]
  obtain h : Function.Injective (algebraMap (R Fq v) F) :=
    IsFractionRing.injective (↥(R Fq v)) F
  obtain hp : Function.Injective (algebraMap (R_𝔭 Fq v w hw) F) :=
    FaithfulSMul.algebraMap_injective (R_𝔭 Fq v w hw) F
  rw [IsScalarTower.algebraMap_eq _ (R_𝔭 Fq v w hw) _] at h
  simpa [Function.Injective.of_comp_iff hp] using h

instance : IsDedekindDomain (R_𝔭 Fq v w hw) :=
  instIsDedekindDomainSubtypeMemSubalgebraSubringROfFieldPrimeComplAsIdeal𝔭 Fq v w hw

theorem R_𝔭_le_valuationSubring : (R_𝔭 Fq v w hw) ≤ w.valuationSubring := by
  intro x hx
  simp_all only [mem_valuationSubring_iff]
  obtain ⟨a, s, hs, rfl⟩ := hx
  simp at hs ⊢
  have h1le : 1 ≤ w ((algebraMap (↥(R Fq v)) F) s) := by
    simp only [𝔭, RingHom.mem_ker, RingHom.coe_comp, comp_apply, IsLocalRing.residue_eq_zero_iff,
      IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, ValuationSubring.valuation_eq_one_iff,
      ← Valuation.IsEquiv.eq_one_iff_eq_one (w.isEquiv_valuation_valuationSubring),
      Decidable.not_not] at hs
    rw [← hs]
    rfl
  have hle1 : w ((algebraMap (↥(R Fq v)) F) a) ≤ 1 := by
    obtain ⟨a, ha⟩ := a
    apply integralClosure_R_aux_le_valuationSubring Fq v w hw
    simpa using ha
  rw [one_le_val_iff w (by intro h; simp [h] at h1le)] at h1le
  apply mul_le_one' hle1 (by simpa using h1le)

theorem idealOfLE_eq : (R_𝔭 Fq v w hw).idealOfLE w.valuationSubring
    (R_𝔭_le_valuationSubring ..) = IsLocalRing.maximalIdeal (R_𝔭 Fq v w hw) := by
  obtain myLE : (R_𝔭 Fq v w hw) ≤ w.valuationSubring := (R_𝔭_le_valuationSubring Fq v w hw)
  have := ValuationSubring.prime_idealOfLE _ _ myLE
  let π : IsDedekindDomain.HeightOneSpectrum (R_𝔭 Fq v w hw) := {
    asIdeal := (R_𝔭 Fq v w hw).idealOfLE w.valuationSubring myLE
    isPrime := this
    ne_bot := by
      rw [ValuationSubring.idealOfLE, Submodule.ne_bot_iff]
      obtain ⟨(x : R Fq v), hx, h0⟩ := by simpa only [Submodule.ne_bot_iff] using 𝔭_ne_bot Fq v w hw
      use (algebraMap (R Fq v) (R_𝔭 Fq v w hw) x)
      constructor
      · simpa using hx
      · contrapose! h0
        obtain hinj := FaithfulSMul.algebraMap_injective (R Fq v) (R_𝔭 Fq v w hw)
        rw [injective_iff_map_eq_zero (algebraMap (R Fq v) (R_𝔭 Fq v w hw))] at hinj
        apply hinj _ h0
  }
  have : Ideal.IsMaximal ((R_𝔭 Fq v w hw).idealOfLE w.valuationSubring myLE) := by
    exact π.isMaximal
  simp [IsLocalRing.isMaximal_iff] at this
  rwa [ValuationSubring.idealOfLE] at this

theorem localization_at_𝔭_eq_valuationSubring : (R_𝔭 Fq v w hw) = w.valuationSubring := by
  apply ValuationSubring.toLocalSubring_injective
  apply IsMax.eq_of_le (ValuationSubring.isMax_toLocalSubring (R_𝔭 Fq v w hw))
  rw [LocalSubring.le_def]
  use (R_𝔭_le_valuationSubring ..)
  change IsLocalHom (ValuationSubring.inclusion ..)
  letI : IsLocalRing (R_𝔭 Fq v w hw) := IsLocalization.AtPrime.isLocalRing
    (subalgebra.ofField F _ (𝔭 Fq v w hw).asIdeal.primeCompl_le_nonZeroDivisors)
    (𝔭 Fq v w hw).asIdeal
  letI : IsLocalRing ↥w.valuationSubring := ValuationSubring.isLocalRing w.valuationSubring
  simp_rw [(IsLocalRing.local_hom_TFAE
    (ValuationSubring.inclusion _ _ (R_𝔭_le_valuationSubring Fq v w hw))).out 0 3]
  convert le_rfl
  simpa [ValuationSubring.idealOfLE] using idealOfLE_eq Fq v w hw

theorem IsEquiv_val_R_p_w : IsEquiv (R_𝔭 Fq v w hw).valuation w := by
  refine (isEquiv_iff_valuationSubring _ _).mpr ?_
  simp
  exact (localization_at_𝔭_eq_valuationSubring Fq v w hw)

theorem IsEquiv_val_R_p_val_p : IsEquiv (R_𝔭 Fq v w hw).valuation (valuation F (𝔭 Fq v w hw)) := by
  refine (isEquiv_iff_valuationSubring _ _).mpr ?_
  simp
  apply ofPrime_eq_valuationSubring

theorem IsEquiv_w_val_p : IsEquiv w (valuation F (𝔭 Fq v w hw)) :=
  IsEquiv.trans (IsEquiv_val_R_p_w Fq v w hw).symm (IsEquiv_val_R_p_val_p Fq v w hw)

instance : IsFractionRing ((integralClosure (R_aux Fq v) F)) F :=
    integralClosure.isFractionRing_of_algebraic (by simp)

instance : IsDedekindDomain ((integralClosure (R_aux Fq v) F)) :=
  instIsDedekindDomainSubtypeMemSubringROfIsSeparableIntermediateFieldK_aux Fq v

theorem prime_not_IsEquiv (p : IsDedekindDomain.HeightOneSpectrum (integralClosure (R_aux Fq v) F)) :
    ¬ (p.valuation F).IsEquiv v := by
  simp [isEquiv_iff_val_le_one]
  push_neg
  obtain hv : v ((algebraMap (↥(coeffRing Fq v)) F) (coeffRing.pole v (coeffRing Fq v))) > 1 :=
    (coeffRing.pole_spec v (coeffRing Fq v))
  use (coeffRing.pole v (coeffRing Fq v)).val
  left
  simp_all only [Subalgebra.algebraMap_apply, gt_iff_lt, and_true]
  exact IsDedekindDomain.HeightOneSpectrum.valuation_le_one p ⟨(coeffRing.pole v (coeffRing Fq v)), pole_mem_R Fq v⟩

theorem prime_surj (p : IsDedekindDomain.HeightOneSpectrum (integralClosure (R_aux Fq v) F)) :
    Function.Surjective (p.valuation F):= valuation_surjective F p

end integralClosure

end LinearOrderedCommGroupWithZero

section MultiplicativeWithZero

open WithZero IsDedekindDomain HeightOneSpectrum Valuation Localization

variable (Fq : Type*) [Field Fq] {F : Type u} [Field F] (v : Valuation F ℤᵐ⁰)
variable [Algebra (RatFunc Fq) F] [FunctionField Fq F] [Algebra Fq F]
  [IsScalarTower Fq (RatFunc Fq) F] [IsTrivialOnConstants Fq v]
  [IsCoeffRing.ExistsPole v ↥(coeffRing Fq v)] [Algebra.IsSeparable (↥(K_aux Fq v)) F]

-- theorem iInf_valuationSubring_eq_coeffRing :
--     ⨅ (x : { w : Valuation F ℤᵐ⁰ // w.IsRankOneDiscrete ∧ Function.Surjective w ∧ IsTrivialOnConstants Fq w ∧
--       ¬ w.IsEquiv v }) , x.val.valuationSubring.toSubring = (coeffRing Fq v).toSubring := by
--   ext x
--   constructor
--   · intro hx
--     rw [Subring.mem_iInf] at hx
--     intro w ht hd hw
--     -- w is equiv to a surjective valuation and we can use that one.
--     sorry --
--     -- exact hx ⟨w, hd, ht, hw⟩
--   · intro hx
--     rw [Subring.mem_iInf]
--     rintro ⟨w, _, _, _, hw⟩
--     exact hx w hw

-- theorem discrete_valuation_eq_of_equiv {K : Type*} [Field K]
--   (v1 v2 : Valuation K (WithZero (Multiplicative ℤ))) (h1 : Function.Surjective v1)
--   (h2 : Function.Surjective v2) (h : v1.IsEquiv v2) : v1 = v2 := sorry

-- theorem valuation_𝔭_eq  (w : Valuation F ℤᵐ⁰) (hs : Function.Surjective w)
--     (hD : w.IsRankOneDiscrete) (ht : IsTrivialOnConstants Fq w) (hw : ¬ w.IsEquiv v) :
--     valuation F (𝔭 Fq v w hw) = w := by
--   apply discrete_valuation_eq_of_equiv
--   · exact valuation_surjective F (𝔭 Fq v w hw)
--   · exact hs
--   · apply (IsEquiv_w_val_p Fq v w hw).symm

instance Valuation.setoidIsEquiv : Setoid (Valuation F (WithZero (Multiplicative ℤ))) where
  r := IsEquiv
  iseqv := ⟨fun _ ↦ IsEquiv.refl, (IsEquiv.symm ·), (IsEquiv.trans · ·)⟩

#check Quotient Valuation.setoidIsEquiv
#check {w : Quotient Valuation.setoidIsEquiv // w.out.IsRankOneDiscrete ∧ ⟦v⟧ ≠ w}

theorem Valuation.IsRankOneDiscrete.ofIsEquiv {v₁ v₂ : Valuation F ℤᵐ⁰} (h : v₁.IsEquiv v₂)
    [IsRankOneDiscrete v₁] : IsRankOneDiscrete v₂ := by
  sorry

local instance (p : IsDedekindDomain.HeightOneSpectrum (integralClosure (R_aux Fq v) F)) :
    (⟦valuation F p⟧ : Quotient Valuation.setoidIsEquiv).out.IsRankOneDiscrete := Valuation.IsRankOneDiscrete.ofIsEquiv
  ((Quotient.mk_out (valuation F p) : (⟦(valuation F p)⟧.out).IsEquiv _)).symm

theorem valuation_out_equiv
    (p : IsDedekindDomain.HeightOneSpectrum (integralClosure (R_aux Fq v) F)) :
    ¬(⟦valuation F p⟧ : Quotient Valuation.setoidIsEquiv).out.IsEquiv v := by
  have := (prime_not_IsEquiv Fq v p)
  contrapose! this
  apply Valuation.IsEquiv.trans _ this
  exact Setoid.symm (Quotient.mk_out (valuation F p))

variable [Fintype Fq]

theorem iInf_valuationSubring_eq_coeffRing' : ⨅ (x : {w : Quotient Valuation.setoidIsEquiv // w.out.IsRankOneDiscrete ∧ w ≠ ⟦v⟧}),
       x.val.out.valuationSubring.toSubring = (coeffRing Fq v).toSubring := by
  ext x
  constructor
  · intro hx
    rw [Subring.mem_iInf] at hx
    intro w ht hd hw
    have hEquiv : w.IsEquiv ⟦w⟧.out := Setoid.symm (Quotient.mk_out w)
    have hD : ⟦w⟧.out.IsRankOneDiscrete := Valuation.IsRankOneDiscrete.ofIsEquiv hEquiv
    simpa [Valuation.IsEquiv.le_one_iff_le_one hEquiv] using hx ⟨⟦w⟧, hD, by simpa [Quotient.eq]⟩
  · intro hx
    rw [Subring.mem_iInf]
    rintro ⟨w, hD, hw⟩
    specialize hx w.out (by simpa [Quotient.eq_mk_iff_out] using hw)
    simpa using hx

def valuation_equiv_primes :
    {w : Quotient Valuation.setoidIsEquiv // w.out.IsRankOneDiscrete ∧ w ≠ ⟦v⟧}
    ≃ IsDedekindDomain.HeightOneSpectrum (integralClosure (R_aux Fq v) F) where
  toFun := fun ⟨w, hD, hw⟩ ↦ (𝔭 Fq v w.out (by simpa [Quotient.eq_mk_iff_out] using hw))
  invFun p := ⟨⟦p.valuation F⟧, IsRankOneDiscrete.ofIsEquiv ((Quotient.mk_out (valuation F p) : (⟦(valuation F p)⟧.out).IsEquiv _)).symm,
    by simpa using prime_not_IsEquiv Fq v p⟩
  left_inv := fun ⟨w, hD, hw⟩ ↦ by
    simp [Quotient.mk_eq_iff_out, Quotient.eq_mk_iff_out] at ⊢ hw
    exact (IsEquiv_w_val_p Fq v w.out (by simpa using hw)).symm
  right_inv p := by
    simp
    have : (valuation F p).IsRankOneDiscrete := isRankOneDiscrete_valuation F p
    have : ⟦(valuation F p)⟧.out.IsRankOneDiscrete := Valuation.IsRankOneDiscrete.ofIsEquiv
      ((Quotient.mk_out (valuation F p) : (⟦(valuation F p)⟧.out).IsEquiv _)).symm
    exact IsDedekindDomain.HeightOneSpectrum.eq_of_valuation_isEquiv_valuation (K := F)
      (p := 𝔭 Fq v ⟦(valuation F p)⟧.out  (valuation_out_equiv Fq v p)) (q := p)
      (Valuation.IsEquiv.trans (IsEquiv_w_val_p Fq v ⟦valuation F p⟧.out
        (valuation_out_equiv Fq v p)).symm (Quotient.mk_out (valuation F p)))

-- def myEquiv :
--     { w : Valuation F (WithZero (Multiplicative ℤ)) //
--       IsRankOneDiscrete w ∧ Function.Surjective w ∧ IsTrivialOnConstants Fq w ∧ ¬ w.IsEquiv v }
--     ≃ IsDedekindDomain.HeightOneSpectrum (integralClosure (R_aux Fq v) F) where
--   toFun := fun ⟨w, hD, hs, ht, hw⟩ ↦ (𝔭 Fq v w hw)
--   invFun p := ⟨p.valuation F, isRankOneDiscrete_valuation F p,
--     prime_surj Fq v p, instIsTrivialOnConstantsOfFintype Fq (valuation F p), prime_not_IsEquiv Fq v p⟩
--   left_inv := fun ⟨w, hD, hs, ht, hw⟩ ↦ by
--     simp
--     exact valuation_𝔭_eq Fq v w hs hD ht hw
--   right_inv p := by
--     simp
--     apply IsDedekindDomain.HeightOneSpectrum.eq_of_valuation_isEquiv_valuation (K := F)
--     rw [valuation_𝔭_eq Fq v]
--     exact prime_surj Fq v p

theorem coeffRing_eq_R (v : Valuation F (WithZero (Multiplicative ℤ))) [v.IsRankOneDiscrete]
    [IsCoeffRing.ExistsPole v ↥(coeffRing Fq v)] [Algebra.IsSeparable (↥(K_aux Fq v)) F] [v.IsRankOneDiscrete] :
    R Fq v = (coeffRing Fq v).toSubring := by
  have heq := IsDedekindDomain.HeightOneSpectrum.iInf_localization_eq_bot (R Fq v) F
  replace heq : (⨅ v' : IsDedekindDomain.HeightOneSpectrum (R Fq v),
      (subalgebra.ofField F v'.asIdeal.primeCompl v'.asIdeal.primeCompl_le_nonZeroDivisors).toSubring)
      = (⊥ : Subalgebra (R Fq v) F).toSubring := by
    rw [← heq]
    -- Xavier : There should be a better way than to do this. - it should be automatic
    exact SetLike.coe_injective <| by simp
  rw [← Subalgebra.bot_toSubring _ (R Fq v), ← heq, ← iInf_valuationSubring_eq_coeffRing']
  symm
  set_option maxHeartbeats 0 in
  apply Equiv.iInf_congr (valuation_equiv_primes Fq v)
  intro ⟨w, hD, hw⟩
  rw [← localization_at_𝔭_eq_valuationSubring Fq v w.out
    (by simpa [Quotient.eq_mk_iff_out] using hw)]
  rfl

theorem coeffRing_eq_integralClosure (v : Valuation F (WithZero (Multiplicative ℤ)))
    [v.IsRankOneDiscrete] [IsCoeffRing.ExistsPole v ↥(coeffRing Fq v)]
    [Algebra.IsSeparable (↥(K_aux Fq v)) F] :
    (coeffRing Fq v) = (integralClosure (R_aux Fq v) F).restrictScalars Fq :=
  (Subalgebra.toSubring_injective (coeffRing_eq_R Fq v).symm)

instance inst_isIntegralClosure (v : Valuation F (WithZero (Multiplicative ℤ)))
    [v.IsRankOneDiscrete] [IsCoeffRing.ExistsPole v ↥(coeffRing Fq v)] [Algebra.IsSeparable (↥(K_aux Fq v)) F] :
    IsIntegralClosure (coeffRing Fq v) (R_aux Fq v) F := by
  change IsIntegralClosure ((coeffRing Fq v).toSubring) ((R_aux Fq v).toSubring) F
  rw [← coeffRing_eq_R Fq v]
  apply integralClosure.isIntegralClosure

variable [IsCoeffRing.ExistsPole v (coeffRing Fq v)] [Algebra.IsSeparable (K_aux Fq v) F]
  [Fintype Fq] [v.IsRankOneDiscrete]

local instance : FiniteDimensional (K_aux Fq v) F := by
  unfold K_aux
  apply FunctionField.finiteDimensional_of_transcendental
  apply Polynomial.transcendental_algebraMap_pole

instance coeffRing_isDedekindDomain : IsDedekindDomain ↥(coeffRing Fq v) :=
  IsIntegralClosure.isDedekindDomain (R_aux Fq v) (K_aux Fq v) F (coeffRing Fq v)

set_option linter.unusedSectionVars false -- TODO: remove
include Fq in
lemma IsCoeffRing.isDedekindDomain [IsRankOneDiscrete v] (A : Type u) [CommRing A]
    [Algebra A F] [FaithfulSMul A F] [IsCoeffRing Fq v A] : IsDedekindDomain A :=
  (isCoeffRingEquivCoeffRing Fq v A).isDedekindDomain

instance : Algebra.IsIntegral ↥(R_aux Fq v) ↥(coeffRing Fq v) :=
  --exact IsIntegralClosure.isIntegral_algebra _ F -- slower?
  Algebra.isIntegral_def.mpr fun x ↦ IsIntegralClosure.isIntegral _ F x

instance inst_isAlgebraic :
    Algebra.IsAlgebraic (R_aux Fq v) (coeffRing Fq v) := Algebra.IsIntegral.isAlgebraic

def Equiv.EuclideanDomain {R S : Type*} [EuclideanDomain S] [Nontrivial R] [CommRing R]
    (f : R ≃+* S) : EuclideanDomain R :=
  EuclideanDomain.mk (fun s s' ↦ f.symm (EuclideanDomain.quotient (f s) (f s')))
    (fun _ ↦ by simp only [_root_.map_zero, EuclideanDomain.quotient_zero])
    (fun s s' ↦ f.symm (EuclideanDomain.remainder (f s) (f s')))
    (by
      intro s s'
      have hs : s = f.symm (f s) := EquivLike.inv_apply_eq.mp rfl
      have hs' : s' = f.symm (f s') := EquivLike.inv_apply_eq.mp rfl
      nth_rewrite 1 [hs']
      nth_rewrite 3 [hs]
      simp only [← _root_.map_mul, ← _root_.map_add, EuclideanDomain.quotient_mul_add_remainder_eq])
    (fun s s' ↦ EuclideanDomain.r (f s) (f s'))
    (RelEmbedding.wellFounded (RelEmbedding.mk f.toEquiv.toEmbedding (by aesop))
      (EuclideanDomain.r_wellFounded))
    (by
      intro _ _ hs'
      rw [RingEquiv.apply_symm_apply]
      exact EuclideanDomain.remainder_lt _ ((RingEquiv.map_ne_zero_iff f).mpr hs'))
    (by
      simp only [map_mul]
      exact fun _ _ h ↦ EuclideanDomain.mul_left_not_lt _ ((RingEquiv.map_ne_zero_iff f).mpr h))

open Polynomial

instance : EuclideanDomain ↥(R_aux Fq v) :=
  Equiv.EuclideanDomain (S := Fq[X]) (Polynomial.algEquiv_R_aux Fq v).symm

-- TODO: generalize to R ≃+* S

def abv : AbsoluteValue ↥(R_aux Fq v) ℤ where
  toFun r  := Polynomial.cardPowDegree ((Polynomial.algEquiv_R_aux Fq v).symm r)
  map_mul' := by simp
  nonneg'  := by simp
  eq_zero' := by simp
  add_le' r s := by
    rw [map_add]
    exact AbsoluteValue.add_le cardPowDegree ((algEquiv_R_aux Fq v).symm r)
        ((algEquiv_R_aux Fq v).symm s)

-- This should follow from Polynomial.cardPowDegreeIsAdmissible.

def habv : (abv Fq v).IsAdmissible (R := R_aux Fq v) where
  map_lt_map_iff' {r} {s} := sorry
  card x := sorry
  exists_partition' := sorry

-- Almost there, but need transcendental_pole for the right type.
instance : Infinite ↥(R_aux Fq v) := by
  apply Transcendental.infinite (R := Fq)
  swap
  · use (coeffRing.pole v (coeffRing Fq v))
    exact Algebra.self_mem_adjoin_singleton Fq (coeffRing.pole v (coeffRing Fq v))
  · by_contra!
    simp [Transcendental] at this
    apply Polynomial.transcendental_pole Fq v
    apply IsAlgebraic.algebraMap this

section ClassGroup

set_option pp.instances true in
instance fintype_classGroup' :
    Fintype (ClassGroup (coeffRing Fq v)) := by
  classical
  exact ClassGroup.fintypeOfAdmissibleOfFinite (K_aux Fq v) F (habv Fq v)

/- def AlgEquiv.classGroupEquiv  {R P P' : Type*} [CommRing R] {S : Submonoid R} [CommRing P]
    [IsDomain P] [Algebra R P] [CommRing P'] [IsDomain P'] [Algebra R P'] (g : P ≃ₐ[R] P')  :
    ClassGroup P ≃* ClassGroup P' := by
  let f : FractionalIdeal S P ≃+* FractionalIdeal S P' := FractionalIdeal.mapEquiv g
  let f : FractionalIdeal (nonZeroDivisors P) P ≃+* FractionalIdeal (nonZeroDivisors P') P' := by
    sorry
  sorry
  /- simp only [ClassGroup]
  refine
    QuotientGroup.congr (toPrincipalIdeal R (FractionRing R)).range
      (toPrincipalIdeal S (FractionRing S)).range ?e ?he
  · exact Units.mapEquiv (FractionalIdeal.equiv_of_ringEquiv f)
  · sorry
  --refine Units.mapEquiv ?e.h -/ -/

def RingEquiv.classGroupEquiv  {P P' : Type*} [CommRing P] [IsDomain P] [CommRing P'] [IsDomain P']
    (g : P ≃+* P') : ClassGroup P ≃* ClassGroup P' := by
  sorry

include Fq in
lemma finite_classGroup [IsRankOneDiscrete v] (A : Type u) [CommRing A] [IsDomain A]
    [Algebra A F] [FaithfulSMul A F] [IsCoeffRing Fq v A] :
    Finite (ClassGroup A) :=
  Finite.of_equiv _ (RingEquiv.classGroupEquiv (isCoeffRingEquivCoeffRing Fq v A)).symm.toEquiv

-- TODO: add namespaces in this file

def IsCoeffRing.classNumber [IsRankOneDiscrete v] (A : Type u) [CommRing A] [IsDomain A]
    [Algebra A F] [FaithfulSMul A F] [IsCoeffRing Fq v A] : ℕ :=
  Nat.card (ClassGroup A)

-- I am surprised we do not have this.
def IsCoeffRing.isDomain [IsRankOneDiscrete v] (A : Type u) [CommRing A] [Algebra A F]
  [FaithfulSMul A F] [IsCoeffRing Fq v A] : IsDomain A := sorry

end ClassGroup

end MultiplicativeWithZero

section IsFractionRing

open WithZero

variable (Fq : Type*) [Field Fq] {F : Type u} [Field F] (v : Valuation F ℤᵐ⁰)
variable [Fintype Fq] [Algebra Fq F] [Algebra (RatFunc Fq) F] [FunctionField Fq F]
    [IsScalarTower Fq (RatFunc Fq) F] [v.IsRankOneDiscrete] {A : Type u} [CommRing A] [Algebra A F]
    [FaithfulSMul A F] [IsCoeffRing Fq v A] [IsCoeffRing.ExistsPole v ↥(coeffRing Fq v)]
    [Algebra.IsSeparable (↥(K_aux Fq v)) F]

variable {Fq v} in
instance inst_isFractionRing : IsFractionRing (coeffRing Fq v) F :=
  letI : FiniteDimensional (↥(K_aux Fq v)) F := by exact
    instFiniteDimensionalSubtypeMemIntermediateFieldK_aux Fq v
  IsIntegralClosure.isFractionRing_of_finite_extension
    (R_aux Fq v) (K_aux Fq v) F (coeffRing Fq v)

def IsCoeffRing.isFractionRing : IsFractionRing A F := by
  rw [IsFractionRing.isFractionRing_iff_of_base_ringEquiv F (isCoeffRingEquivCoeffRing Fq v A)]
  convert inst_isFractionRing
  congr 1
  simp only [RingEquiv.toRingHom_eq_coe, Algebra.algebraMap_self, Subalgebra.toSubsemiring_subtype,
    RingHomCompTriple.comp_eq]
  ext x
  obtain ⟨y, hy⟩ := (isCoeffRingEquivCoeffRing Fq v A).surjective x
  rw [show x = isCoeffRingEquivCoeffRing Fq v A y by rw [hy]]
  simp
  rw [isCoeffRingEquivCoeffRing_apply]
  all_goals aesop

end IsFractionRing
