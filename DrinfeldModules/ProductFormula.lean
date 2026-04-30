import Mathlib.NumberTheory.RatFunc.Ostrowski
import Mathlib.RingTheory.Valuation.RankOne
import Mathlib.RingTheory.UniqueFactorizationDomain.Finsupp
import DrinfeldModules.ForMathlib.RingTheory.RingHom
import Mathlib.RingTheory.Radical.Basic
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import DrinfeldModules.ForMathlib.RingTheory.Valuation.Discrete.Basic
import DrinfeldModules.ForMathlib.RingTheory.DedekindDomain.ComapMaximalIdeal

universe u

/-
Note:
Given that [ht : Fact (Transcendental Fq x)] we can show `IsDedekindDomain Fq[x]` and
then `IsDedekindDomain (R Fq x)`.

When #38723 is merged I will update #37723 to also include `EuclideanDomain Fq[x]` which
will give us what we need.

-/

variable (Fq : Type*) [Field Fq] {F : Type u} [Field F]
variable [Algebra Fq F] [Algebra (RatFunc Fq) F] [FunctionField Fq F]
  [IsScalarTower Fq (RatFunc Fq) F]

open Algebra

open IntermediateField
open Ideal algebraAdjoinAdjoin
variable (x : F) [ht : Fact (Transcendental Fq x)]

instance : IsDedekindDomain Fq[x] :=
  IsDedekindDomain.of_ringEquiv (Polynomial.algEquivOfTranscendental Fq x ht.out).symm.toRingEquiv

-- X : Add this as a global instance given `[ht : Fact (Transcendental Fq x)]`?
local instance : FiniteDimensional Fq⟮x⟯ F :=
  FunctionField.finiteDimensional_of_adjoin_transcendental
    ht.out

instance : Algebra.IsAlgebraic Fq[x] F :=
  have := IsLocalization.isAlgebraic Fq⟮x⟯ (nonZeroDivisors Fq[x])
  Algebra.IsAlgebraic.trans Fq[x] Fq⟮x⟯ F

-- This might not be nec.
private abbrev R : Subring F := (integralClosure Fq[x] F).toSubring

local instance : Algebra Fq (R Fq x) := (integralClosure Fq[x] F).algebra'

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

variable [Algebra.IsSeparable Fq⟮x⟯ F]

/-! ### Prime factors of the ideal `(x)` are in correspondance with the zeros of `x`

Given `𝔭` a prime factor of the ideal `(x)` in `R` the place associated with `𝔭` is a zero of `x`.
-/

noncomputable section IsZero

open UniqueFactorizationMonoid

private def 𝔭 (p : Ideal (R Fq x)) (hp : p ∈ factors (span {(x : R Fq x)})) :
    IsDedekindDomain.HeightOneSpectrum (R Fq x) :=
  .ofPrime (prime_of_factor p hp)

open IsDedekindDomain.HeightOneSpectrum

variable (p : Ideal (R Fq x)) (hp : p ∈ factors (span {(x : R Fq x)}))

theorem adj_le_valuationSubring :
    Fq[x].toSubring ≤ ((𝔭 Fq x p hp).valuation F).valuationSubring.toSubring := by
  intro y hy
  simp_all only [Subring.mem_mk, Subalgebra.mem_toSubsemiring, ValuationSubring.mem_toSubring,
    Valuation.mem_valuationSubring_iff]
  have : y ∈ R Fq x := by
    unfold R
    simp only [Subring.mem_mk, Subalgebra.mem_toSubsemiring, mem_integralClosure_iff]
    change IsIntegral Fq[x] (algebraMap _ F (⟨y, hy⟩ : Fq[x]))
    exact isIntegral_algebraMap
  change (valuation F (𝔭 Fq x p hp)) ((⟨y, hy⟩ : Fq[x]) : F) ≤ 1
  apply IsDedekindDomain.HeightOneSpectrum.valuation_le_one (𝔭 Fq x p hp) (⟨y, this⟩ : R Fq x)

theorem 𝔭_isZero : ((𝔭 Fq x p hp).valuation F) x < 1 :=
  (valuation_lt_one_iff_dvd (𝔭 Fq x p hp) (x : R Fq x)).mpr (dvd_of_mem_factors hp)

end IsZero

/-! ### Zeros of `x` are in correspondance with the prime factors of the ideal `(x)` in R

Given a place `S` which is a zero of `x`, the associated prime `𝔮` is a factor of
the ideal`(x)` in R.
-/

noncomputable section IsFactor

open UniqueFactorizationMonoid

variable (S : ValuationSubring F) [hD : IsDiscreteValuationRing S] [hS : Fact (S.valuation x < 1)]
-- Note : `Fact` is needed for algebra instances

include hS in
theorem Fqx_le_valuationSubring: Fq[x].toSubring ≤ S.toSubring := by
  intro y hy
  simp_all only [Subring.mem_mk, Subalgebra.mem_toSubsemiring, ValuationSubring.mem_toSubring]
  let z := (⟨y, hy⟩ : Fq[x])
  change (z : F) ∈ S
  induction z using Algebra.adjoin_singleton_induction with
  | f p => sorry -- I think here it's the same proof as `val_le_one_of_not_isEquiv` in Basic3.
  -- It needs to be generalized for a general valuation trivial on Fq
  -- change (valuation F S) ((⟨y, hy⟩ : Fq[x]) : F) ≤ 1
  -- apply IsDedekindDomain.HeightOneSpectrum.valuation_le_one (𝔭 Fq x p hp) (⟨y, hy⟩ : R Fq x)
  -- apply adj_le_valuationSubring

include hS in
theorem R_le_valuationSubring : R Fq x ≤ S.toSubring := by
  have hnF : ¬IsField ↥S := IsDiscreteValuationRing.not_isField _
  obtain ⟨H1, _⟩ := (((IsDiscreteValuationRing.TFAE S hnF).out 0 3).mp hD)
  unfold R
  have : IsIntegrallyClosedIn S.toSubring F := IsIntegralClosure.of_isIntegrallyClosed S S F
  rw [Subring.integralClosure_le_iff]
  intro y
  simp only [Subalgebra.algebraMap_apply, ValuationSubring.mem_toSubring]
  apply Fqx_le_valuationSubring Fq x S
  aesop

open IsDedekindDomain HeightOneSpectrum

local instance : Algebra (R Fq x) S :=
  (Subring.inclusion (R_le_valuationSubring Fq x S)).toAlgebra

local instance : IsScalarTower (R Fq x) S F :=
  IsScalarTower.of_algebraMap_smul fun _ ↦ congrFun rfl

private def 𝔮 : IsDedekindDomain.HeightOneSpectrum (R Fq x) :=
  comapMaximalIdeal (R Fq x) S (comap_maximalIdeal_ne_bot_of_DVR _ _ F)

theorem x_mem_𝔮 : (x : R Fq x) ∈ (𝔮 Fq x S).asIdeal := by
  simp only [𝔮]
  obtain ⟨hS⟩ := hS
  change ⟨x, _⟩ ∈ IsLocalRing.maximalIdeal ↥S
  rw [ValuationSubring.valuation_lt_one_iff S
    ⟨x, by grind only [ValuationSubring.mem_of_valuation_le_one]⟩]
  apply hS

include hS in
theorem 𝔮_isFactor : (𝔮 Fq x S).asIdeal ∈ factors (span {(x : R Fq x)}) := by
  have ⟨ht⟩ := ht
  obtain ⟨q, hmem, hq⟩ :=
    exists_mem_factors_of_dvd (a := (span {(x : (R Fq x))})) (p := (𝔮 Fq x S).asIdeal)
    (by aesop (add norm [Subtype.ext_iff], safe forward isAlgebraic_zero))
    (irreducible (𝔮 Fq x S)) (by simp_all [x_mem_𝔮])
  simp_all [associated_iff_eq]

omit S hS hD in
def factors_equiv_zeros : (factors (span {(x : R Fq x)})).toFinset ≃
  {(S : ValuationSubring F) | IsDiscreteValuationRing S ∧ S.valuation x < 1 } where
    toFun := fun ⟨y, hy⟩ ↦
      let S := ((𝔭 Fq x y (by simpa using hy)).valuation F).valuationSubring
      have hlt : S.valuation x < 1 :=
        (Valuation.IsEquiv.lt_one_iff_lt_one
          (Valuation.isEquiv_valuation_valuationSubring _)).mp (𝔭_isZero Fq x y (by simpa using hy))
      ⟨S, inferInstance, hlt⟩
    invFun := fun ⟨S, hD, hS⟩ ↦
      have hS' : Fact (S.valuation x < 1) := ⟨hS⟩
      let 𝔮 := 𝔮 Fq x S
      have : 𝔮.asIdeal ∈ factors (span {(x : R Fq x)}) := 𝔮_isFactor Fq x S
      ⟨𝔮.asIdeal, by simpa using this⟩
    left_inv y := by
      obtain ⟨y, hy⟩ := y
      simp [𝔭, 𝔮]
    right_inv y := by
      ext : 1
      obtain ⟨S, hD, hS⟩ := y
      have hS' : Fact (S.valuation x < 1) := ⟨hS⟩
      simp [𝔭, 𝔮, IsDiscreteValuationRing.not_a_field]

-- This also applies to the inverse of x.

instance [Fact (Transcendental Fq x)] : Fact (Transcendental Fq x⁻¹) := by
  aesop (add norm [Transcendental, IsAlgebraic.inv_iff])

variable [Algebra.IsSeparable Fq⟮x⁻¹⟯ F]

#check factors_equiv_zeros Fq x⁻¹
