import Mathlib.NumberTheory.RatFunc.Ostrowski
import Mathlib.RingTheory.Valuation.RankOne
import Mathlib.RingTheory.UniqueFactorizationDomain.Finsupp
import DrinfeldModules.ForMathlib.RingTheory.RingHom
import Mathlib.RingTheory.Radical.Basic
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import DrinfeldModules.ForMathlib.RingTheory.Valuation.Discrete.Basic

/-
TODO:
- This is not used anymore but could be PRed:
```
  have : S.valuation.IsRankOneDiscrete := by
    have := IsDiscreteValuationRing.isRankOneDiscrete S F
    apply IsEquiv.isRankOneDiscrete (hv := this)
    -- This part needs to be PRed
    rw [isEquiv_iff_valuationSubring (valuation F (IsDiscreteValuationRing.maximalIdeal ↥S))
        S.valuation]
    simp only [valuationSubring_valuation]
    apply ValuationSubring.toSubring_injective
    rw [← IsDiscreteValuationRing.map_algebraMap_eq_valuationSubring]
    ext y
    simp
```
- Unify proof the `integralClosure Fq[x]` is a DedekindDomain.
- Fix names
- unify with other product formula file.
- Think about name of `comapMaximalIdeal`

Notes:
- It would be nice if `not_is_field` was a type class - so we would not have to provide
  it in thm applications and it would automatically apply for IsDVR.
- The theorem `Valuation.HasExtension.maximalIdeal_comap_algebraMap_eq_maximalIdeal` looks
  like a special case of `comapMaximalIdeal`.
-/

universe u

section ofPrime

open IsDedekindDomain

variable (R : Type*) [CommRing R] (p : HeightOneSpectrum R) [IsDedekindDomain R]

-- In 38757
@[simp]
theorem HeightOneSpectrum.ofPrime_prime : HeightOneSpectrum.ofPrime p.prime = p := rfl

end ofPrime

section comap

open IsDedekindDomain HeightOneSpectrum ValuationSubring Valuation

variable (R : Type*) {S : Type*} (K : Type*) [CommRing R] [IsDomain R]
variable [Field K] [Algebra R K] [IsFractionRing R K]
variable [CommRing S] [Algebra R S] [Algebra S K] [IsScalarTower R S K]

-- R ⊆ S ⊆ K
-- Note theorem found and suggested by claude+gemini-pro.
/-- If `S` is a local ring between a domain `R` and its fraction field `K`,
and `S` is not a field itself, then the pullback of its maximal ideal to `R` is non-zero. -/
@[grind .]
lemma comap_maximalIdeal_ne_bot [IsLocalRing S] [FaithfulSMul S K]
    (h : IsLocalRing.maximalIdeal S ≠ ⊥) :
    Ideal.comap (algebraMap R S) (IsLocalRing.maximalIdeal S) ≠ ⊥ := by
  contrapose! h
  simp_all only [Submodule.eq_bot_iff, Ideal.mem_comap]
  intro x hx
  obtain ⟨⟨a, b⟩, habK⟩ := IsLocalization.surj (nonZeroDivisors R) (algebraMap S K x)
  have habS : x * algebraMap R S b = algebraMap R S a := by
    apply FaithfulSMul.algebraMap_injective S K ?_
    simp only [map_mul, ← IsScalarTower.algebraMap_apply R S K]
    exact habK
  have ha_zero : a = 0 := by
    apply h a
    rw [← habS]
    exact Ideal.mul_mem_right _ _ hx
  rw [ha_zero, map_zero, mul_eq_zero] at habK
  aesop


variable (S) in
/-- If `S` is a local ring between a domain `R` and its fraction field `K`,
and `S` is not a field itself, then the pullback of its maximal ideal to `R` is non-zero. -/
@[grind .]
lemma comap_maximalIdeal_ne_bot_of_DVR [IsDomain S] [IsDiscreteValuationRing S]
    [FaithfulSMul S K] : Ideal.comap (algebraMap R S) (IsLocalRing.maximalIdeal S) ≠ ⊥ :=
  comap_maximalIdeal_ne_bot R K (IsDiscreteValuationRing.not_a_field S)

end comap

noncomputable section ValuationSubring

namespace IsDedekindDomain.HeightOneSpectrum

open IsDedekindDomain HeightOneSpectrum ValuationSubring Valuation IsLocalRing

section comapMaximalIdeal

variable (R S : Type*) [CommRing R] [CommRing S]
variable [IsLocalRing S] [Algebra R S]

/-- Pulls back the maximal ideal of a local `R`-algebra `S` to a height-one prime of `R`.
This is also known as the center of `S` in `R`. -/
def comapMaximalIdeal (hbot : Ideal.comap (algebraMap R S) (maximalIdeal S) ≠ ⊥) :
    IsDedekindDomain.HeightOneSpectrum R where
  asIdeal := (maximalIdeal S).comap (algebraMap R S)
  isPrime := (maximalIdeal S).comap_isPrime (algebraMap R S)
  ne_bot  := hbot

end comapMaximalIdeal

variable {R F : Type*} [CommRing R] [IsDedekindDomain R]
variable [Field F] [Algebra R F] [IsFractionRing R F]
variable (S : ValuationSubring F) [Algebra R S] [IsScalarTower R S F]

@[simp]
theorem valuationSubringAtPrime_comapMaximalIdeal_eq
    [FaithfulSMul S F] (hbot : maximalIdeal S ≠ ⊥) :
    valuationSubringAtPrime F (comapMaximalIdeal R S (by grind)) = S := by
  apply eq_of_le_of_ne_top _ (?_) (by contrapose! hbot; aesop)
  -- Note : classic aesop only works after contrapose...
  rintro x ⟨a, s, hs, rfl⟩
  simp only [← valuation_le_one_iff]
  simp_all [IsScalarTower.algebraMap_eq R S F, comapMaximalIdeal, valuation_eq_one_iff]

@[simp]
theorem valuationSubring_valuation_comapMaximalIdeal_eq (hbot : maximalIdeal S ≠ ⊥) :
    ((comapMaximalIdeal R S (by grind)).valuation F).valuationSubring = S := by
  rw [← valuationSubringAtPrime_eq_valuationSubring,
    valuationSubringAtPrime_comapMaximalIdeal_eq _ hbot]

-- TODO : Should these be global? (Probably not?)

local instance instAlgebraValuationSubring (p : HeightOneSpectrum R) :
    Algebra R (valuation F p).valuationSubring :=
  ((algebraMap R F).codRestrict (valuation F p).valuationSubring.toSubring
    (fun r ↦ by simpa only [← mem_valuationSubring_iff] using! valuation_le_one p r)).toAlgebra

local instance instIsScalarTowerValuationSubring (p : HeightOneSpectrum R) :
    IsScalarTower R (valuation F p).valuationSubring F :=
  IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

theorem isLocalization_valuationSubring (p : HeightOneSpectrum R) :
    IsLocalization.AtPrime (p.valuation F).valuationSubring p.asIdeal := by
  have h : IsLocalization.AtPrime (valuationSubringAtPrime F p) p.asIdeal :=
    Localization.subalgebra.isLocalization_ofField _ _ _
  exact (IsLocalization.isLocalization_iff_of_ringEquiv _
    (.subringCongr (by rw [valuationSubringAtPrime_eq_valuationSubring]))).mp h

-- TODO: PR
open WithZero Function in
theorem valuationSubring_valuation_injective :
    Injective (fun (v : HeightOneSpectrum R) ↦ (v.valuation F).valuationSubring) := by
  intro x y hxy
  ext r
  simp_all only [← valuation_lt_one_iff_mem (K := F), ← isEquiv_iff_valuationSubring]
  exact IsEquiv.lt_one_iff_lt_one hxy

open IsDiscreteValuationRing in
@[simp]
theorem comapMaximalIdeal_valuationSubring_valuation (p : HeightOneSpectrum R) :
    comapMaximalIdeal R (valuation F p).valuationSubring (by grind) = p := by
  apply valuationSubring_valuation_injective (F := F)
  simp [not_a_field (valuation F p).valuationSubring]

end IsDedekindDomain.HeightOneSpectrum

end ValuationSubring
