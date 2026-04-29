import Mathlib.NumberTheory.RatFunc.Ostrowski
import Mathlib.RingTheory.Valuation.RankOne
import Mathlib.RingTheory.UniqueFactorizationDomain.Finsupp
import DrinfeldModules.ForMathlib.RingTheory.RingHom
import Mathlib.RingTheory.Radical.Basic
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import DrinfeldModules.ForMathlib.RingTheory.Valuation.Discrete.Basic
import DrinfeldModules.ForMathlib.RingTheory.DedekindDomain.ComapMaximalIdeal

universe u

variable (Fq : Type*) [Field Fq] {F : Type u} [Field F]
variable [Algebra Fq F] [Algebra (RatFunc Fq) F] [FunctionField Fq F]
  [IsScalarTower Fq (RatFunc Fq) F]

open Algebra

open IntermediateField
open Ideal algebraAdjoinAdjoin
variable (x : F) [ht : Fact (Transcendental Fq x)]

instance : IsDedekindDomain Fq[x] :=
  IsDedekindDomain.of_ringEquiv (Polynomial.algEquivOfTranscendental Fq x ht.out).symm.toRingEquiv

local instance : FiniteDimensional Fq⟮x⟯ F :=
  FunctionField.finiteDimensional_of_adjoin_transcendental
    ht.out

instance : Algebra.IsAlgebraic Fq[x] F :=
  have := IsLocalization.isAlgebraic Fq⟮x⟯ (nonZeroDivisors Fq[x])
  Algebra.IsAlgebraic.trans Fq[x] Fq⟮x⟯ F

abbrev R : Subring F := (integralClosure Fq[x] F).toSubring

local instance : Algebra Fq (R Fq x) := (integralClosure Fq[x] F).algebra'

instance : IsFractionRing (R Fq x) F := integralClosure.isFractionRing_of_algebraic (by simp)

instance inst1 : FiniteDimensional Fq⟮x⟯ F :=
  FunctionField.finiteDimensional_of_adjoin_transcendental ht.out

instance [Algebra.IsSeparable Fq⟮x⟯ F] : IsDedekindDomain (R Fq x) :=
  integralClosure.isDedekindDomain Fq[x] Fq⟮x⟯ F

omit [Algebra (RatFunc Fq) F] [FunctionField Fq F] [ht : Fact (Transcendental Fq x)]
    [IsScalarTower Fq (RatFunc Fq) F] in
theorem x_mem_R : x ∈ (integralClosure Fq[x] F) := by
  simp only [mem_integralClosure_iff]
  change IsIntegral Fq[x] (algebraMap _ F (⟨x, self_mem_adjoin_singleton Fq x⟩ : Fq[x]))
  exact isIntegral_algebraMap

variable [Algebra.IsSeparable Fq⟮x⟯ F]

noncomputable section IsZero

open UniqueFactorizationMonoid

-- would be nice to have this in terms of `primeFactors` instead of `factors` but primeFactors
-- has reduced API.
abbrev factors' := factors (span {(⟨x, x_mem_R Fq x⟩ : (R Fq x))})

def 𝔭 (p : Ideal (R Fq x)) (hp : p ∈ factors' Fq x) : IsDedekindDomain.HeightOneSpectrum (R Fq x) :=
  .ofPrime (prime_of_factor p hp)

open IsDedekindDomain.HeightOneSpectrum

variable (p : Ideal (R Fq x)) (hp : p ∈ factors' Fq x)

abbrev R_𝔭 := valuationSubringAtPrime F (𝔭 Fq x p hp)

-- theorem x_isZero : (R_𝔭 Fq x p hp).valuation x < 1 := by
--   sorry

-- Note: We know that `R_𝔭.valuation` is equivalent to `𝔭.valuation`.
-- We also know that `𝔭.valuation` is directly the `ord` function comming from the
-- factorization by definition so this relation will be easy to prove.

-- We need `$$R \subset \mathcal{O}_P$$`` aka R ⊆ O_P aka R ⊆ p.valuationSubring.
-- This is where we will need to port Basic3.
-- #synth IsDiscreteValuationRing ((𝔭 Fq x p hp).valuation F).valuationSubring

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

theorem x_isZero : ((𝔭 Fq x p hp).valuation F) x < 1 := by
  change (valuation F (𝔭 Fq x p hp)) ((⟨x, x_mem_R Fq x⟩ : R Fq x) : F) < 1
  have ⟨_, h⟩ := valuation_lt_one_iff_dvd (K := F) (𝔭 Fq x p hp) (⟨x, x_mem_R Fq x⟩ : R Fq x)
  apply h --?????
  apply UniqueFactorizationMonoid.dvd_of_mem_factors
  apply hp

end IsZero

---------------------------------------------------

noncomputable section IsFactor

variable (S : ValuationSubring F) [hD : IsDiscreteValuationRing S]
    [hS : Fact (S.valuation x < 1)] -- Needed for algebra instances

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
theorem R_le_valuationSubring : (R Fq x) ≤ S.toSubring := by
  have hnF : ¬IsField ↥S := IsDiscreteValuationRing.not_isField _
  obtain ⟨H1, _⟩  := (((IsDiscreteValuationRing.TFAE S (hnF)).out 0 3).mp hD)
  unfold R
  have : IsIntegrallyClosedIn S.toSubring F := IsIntegralClosure.of_isIntegrallyClosed S S F
  rw [Subring.integralClosure_le_iff]
  intro y
  simp only [Subalgebra.algebraMap_apply, ValuationSubring.mem_toSubring]
  apply Fqx_le_valuationSubring Fq x S
  aesop

def g : R Fq x →+* S where
  toFun y := by
    use y
    apply R_le_valuationSubring Fq x S
    grind
  map_one' := rfl
  map_mul' x y := by simp
  map_zero' := rfl
  map_add' x y := by simp

open IsDedekindDomain HeightOneSpectrum

local instance : Algebra (R Fq x) S :=
  RingHom.toAlgebra (Subring.inclusion (R_le_valuationSubring Fq x S))

local instance : IsScalarTower (R Fq x) S F :=
  IsScalarTower.of_algebraMap_smul fun _ ↦ congrFun rfl

def 𝔮 : IsDedekindDomain.HeightOneSpectrum (R Fq x) :=
  comapMaximalIdeal ((comap_maximalIdeal_ne_bot (K := F) (IsDiscreteValuationRing.not_a_field S)))

theorem x_mem_𝔮 : ⟨x, x_mem_R Fq x⟩ ∈ (𝔮 Fq x S).asIdeal := by
  simp only [𝔮]
  obtain ⟨hS⟩ := hS
  change ⟨x, _⟩ ∈ IsLocalRing.maximalIdeal ↥S
  rw [ValuationSubring.valuation_lt_one_iff S
    ⟨x, by grind only [ValuationSubring.mem_of_valuation_le_one]⟩]
  apply hS

include hS in
open UniqueFactorizationMonoid in
theorem 𝔮_isFactor : (𝔮 Fq x S).asIdeal ∈ factors' Fq x := by
  have : (𝔮 Fq x S).asIdeal ∣ span {⟨x, x_mem_R Fq x⟩} := by simp_all [x_mem_𝔮]
  obtain ⟨q, hmem, hq⟩ := exists_mem_factors_of_dvd (a := (span {(⟨x, x_mem_R Fq x⟩ : (R Fq x))}))
    (p := (𝔮 Fq x S).asIdeal) (by simp; sorry)
    (IsDedekindDomain.HeightOneSpectrum.irreducible (𝔮 Fq x S))
    this
  simp_all
  rw [associated_iff_eq] at hq
  simp_all

omit S hS hD in
def factors_equiv : (factors' Fq x).toFinset ≃
  {(S : ValuationSubring F) | IsDiscreteValuationRing S ∧ S.valuation x < 1 } where
    toFun := fun ⟨y, hy⟩ ↦
      let p := 𝔭 Fq x y (by simpa using hy)
      let S := ((𝔭 Fq x y (by simpa using hy)).valuation F).valuationSubring
      have : S.valuation x < 1 := by
        have := x_isZero Fq x y (by simpa using hy)
        apply (Valuation.IsEquiv.lt_one_iff_lt_one ?_).mp this
        apply Valuation.isEquiv_valuation_valuationSubring
      ⟨S, inferInstance, this⟩
    invFun := fun ⟨S, hD, hS⟩ ↦
      have hS' : Fact (S.valuation x < 1) := ⟨hS⟩
      let 𝔮 := 𝔮 Fq x S
      have : 𝔮.asIdeal ∈ factors' Fq x := by
        apply 𝔮_isFactor Fq x S
      ⟨𝔮.asIdeal, by simpa using this⟩
    left_inv y := by
      obtain ⟨y, hy⟩ := y
      simp [𝔭, 𝔮]
    right_inv y := by
      ext : 1
      obtain ⟨S, hD, hS⟩ := y
      have hS' : Fact (S.valuation x < 1) := ⟨hS⟩
      simp [𝔭, 𝔮, IsDiscreteValuationRing.not_a_field]

-----

instance [ht : Fact (Transcendental Fq x)] : Fact (Transcendental Fq x⁻¹) := by
  constructor
  obtain ⟨ht⟩ := ht
  unfold Transcendental at *
  simpa [IsAlgebraic.inv_iff]

variable [Algebra.IsSeparable (↥Fq⟮x⁻¹⟯) F]

#check factors_equiv Fq x⁻¹
