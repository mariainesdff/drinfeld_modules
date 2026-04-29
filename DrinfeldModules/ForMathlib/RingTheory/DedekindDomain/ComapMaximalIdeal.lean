import Mathlib.NumberTheory.RatFunc.Ostrowski
import Mathlib.RingTheory.Valuation.RankOne
import Mathlib.RingTheory.UniqueFactorizationDomain.Finsupp
import DrinfeldModules.ForMathlib.RingTheory.RingHom
import Mathlib.RingTheory.Radical.Basic
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import DrinfeldModules.ForMathlib.RingTheory.Valuation.Discrete.Basic

/-
TODO:
- Generalize `valuationSubringAtPrime` to not require `DedekindDomain`.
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



-/

universe u

section ofPrime

open IsDedekindDomain

variable (R : Type*) [CommRing R] (p : HeightOneSpectrum R) [IsDedekindDomain R]

@[simp]
theorem HeightOneSpectrum.ofPrime_of_prime :
    HeightOneSpectrum.ofPrime p.prime = p := rfl

end ofPrime

section comap

open IsDedekindDomain HeightOneSpectrum ValuationSubring Valuation

variable {R S K : Type*} [CommRing R] [IsDomain R]
variable [Field K] [Algebra R K] [IsFractionRing R K]
variable [CommRing S] [Algebra R S] [Algebra S K] [IsScalarTower R S K]

-- R ⊆ S ⊆ K
-- Note theorem found and suggested by claude+gemini-pro.
/-- If `S` is a local ring between a domain `R` and its fraction field `K`,
and `S` is not a field itself, then the pullback of its maximal ideal to `R` is non-zero. -/
lemma comap_maximalIdeal_ne_bot [IsLocalRing S] [FaithfulSMul S K]
    (h_S_not_field : IsLocalRing.maximalIdeal S ≠ ⊥) :
    Ideal.comap (algebraMap R S) (IsLocalRing.maximalIdeal S) ≠ ⊥ := by
  intro h_bot
  have h_S_inj : Function.Injective (algebraMap S K) :=
    (faithfulSMul_iff_algebraMap_injective S K).mp inferInstance
  have h_units : ∀ (x : R), x ≠ 0 → IsUnit (algebraMap R S x) := by
    intro x hx
    rw [← IsLocalRing.notMem_maximalIdeal]
    intro hmem
    apply hx
    have : x ∈ Ideal.comap (algebraMap R S) (IsLocalRing.maximalIdeal S) := hmem
    rw [h_bot, Ideal.mem_bot] at this
    exact this
  let lift_map : K →+* S := IsLocalization.lift (M := nonZeroDivisors R) (g := algebraMap R S)
    (fun y => h_units y.1 (mem_nonZeroDivisors_iff_ne_zero.mp y.2))
  have h_lift_inj : Function.Injective lift_map := RingHom.injective lift_map
  have h_S_is_field : IsField S := by
    have heq : (algebraMap S K).comp lift_map = RingHom.id K := by
      apply IsLocalization.ringHom_ext (nonZeroDivisors R)
      ext r
      change algebraMap S K (lift_map (algebraMap R K r)) = algebraMap R K r
      rw [show lift_map (algebraMap R K r) = algebraMap R S r from
            IsLocalization.lift_eq _ r,
          ← IsScalarTower.algebraMap_apply]
    have h_eq : ∀ k : K, algebraMap S K (lift_map k) = k := fun k =>
      RingHom.congr_fun heq k
    refine ⟨⟨0, 1, zero_ne_one⟩, mul_comm, ?_⟩
    intro a ha
    have hak : algebraMap S K a ≠ 0 :=
      fun hh => ha (h_S_inj (hh.trans (map_zero _).symm))
    refine ⟨lift_map ((algebraMap S K a)⁻¹), ?_⟩
    apply h_S_inj
    rw [map_mul, map_one, h_eq, mul_inv_cancel₀ hak]
  exact h_S_not_field (IsLocalRing.isField_iff_maximalIdeal_eq.mp h_S_is_field)

/-- If `S` is a local ring between a domain `R` and its fraction field `K`,
and `S` is not a field itself, then the pullback of its maximal ideal to `R` is non-zero. -/
lemma IsDiscreteValuationRing.comap_maximalIdeal_ne_bot [IsDomain S] [IsDiscreteValuationRing S]
    [FaithfulSMul S K] : Ideal.comap (algebraMap R S) (IsLocalRing.maximalIdeal S) ≠ ⊥ :=
  _root_.comap_maximalIdeal_ne_bot (K := K) (not_a_field S)

end comap

noncomputable section ValuationSubring

namespace IsDedekindDomain.HeightOneSpectrum

open IsDedekindDomain HeightOneSpectrum ValuationSubring Valuation IsLocalRing

section comapMaximalIdeal

variable {R S : Type*} [CommRing R] [CommRing S]
variable [IsLocalRing S] [Algebra R S]

-- (h : R ≤ S.toSubring)
--     (hbot : RingHom.ker ((IsLocalRing.residue S).comp (Subring.inclusion h)) ≠ ⊥)
-- m_S ∩ R ≠ 0

/-- Pulls back the maximal ideal of a local `R`-algebra `S` to a height-one prime of `R`.
This is also known as the center of `S` in `R`. -/
def comapMaximalIdeal (hbot : Ideal.comap (algebraMap R S) (maximalIdeal S) ≠ ⊥) :
    IsDedekindDomain.HeightOneSpectrum R where
  asIdeal := Ideal.comap (algebraMap R S) (maximalIdeal S)
  isPrime := Ideal.comap_isPrime (algebraMap R S) (maximalIdeal S)
  ne_bot  := hbot

end comapMaximalIdeal

variable {R F : Type*} [CommRing R] [IsDedekindDomain R]
variable [Field F] [Algebra R F] [IsFractionRing R F]
variable (S : ValuationSubring F) [Algebra R S] [IsScalarTower R S F]

theorem valuationSubringAtPrime_comapMax_le (hbot : maximalIdeal S ≠ ⊥) :
    valuationSubringAtPrime F
      (comapMaximalIdeal (comap_maximalIdeal_ne_bot (R := R) (K := F) hbot)) ≤ S := by
  rintro x ⟨a, s, hs, rfl⟩
  simp only [← valuation_le_one_iff]
  simp_all [IsScalarTower.algebraMap_eq R S F, comapMaximalIdeal, valuation_eq_one_iff]

@[simp]
theorem valuationSubringAtPrime_comapMaximalIdeal_eq [FaithfulSMul S F]
    (hbot : maximalIdeal S ≠ ⊥) : valuationSubringAtPrime F
    (comapMaximalIdeal (comap_maximalIdeal_ne_bot (R := R) (K := F) hbot)) = S :=
  eq_of_le_of_ne_top _ (valuationSubringAtPrime_comapMax_le S hbot)
    (by contrapose! hbot; aesop) -- Note : classic aesop work after contrapose...

@[simp]
theorem ofLE_valuationSubring_eq (hbot : maximalIdeal S ≠ ⊥) :
    ((comapMaximalIdeal (comap_maximalIdeal_ne_bot
      (R := R) (K := F) hbot)).valuation F).valuationSubring = S := by
  rw [← valuationSubringAtPrime_eq_valuationSubring,
    valuationSubringAtPrime_comapMaximalIdeal_eq _ hbot]

variable (R : Subring F) [IsDedekindDomain R] [IsFractionRing (↥R) F]

lemma aux (p : HeightOneSpectrum R) : R ≤ (valuation F p).valuationSubring.toSubring := by
  intro x hx
  simp only [mem_toSubring, mem_valuationSubring_iff]
  apply IsDedekindDomain.HeightOneSpectrum.valuation_le_one (v := p) (⟨x, hx⟩ : R)

local instance (p : HeightOneSpectrum R) : Algebra R (valuation F p).valuationSubring :=
  RingHom.toAlgebra (Subring.inclusion (aux R p))

local instance (p : HeightOneSpectrum R) : IsScalarTower R (valuation F p).valuationSubring F :=
  IsScalarTower.of_algebraMap_smul fun _ ↦ congrFun rfl

open WithZero in
theorem my_inj : Function.Injective (fun (v : HeightOneSpectrum R) ↦
    (v.valuation F).valuationSubring) := by
  intro x y hxy
  ext r
  simp_all only [← IsDedekindDomain.HeightOneSpectrum.valuation_lt_one_iff_mem (K := F)]
  rw [← isEquiv_iff_valuationSubring (valuation F x) (valuation F y)] at hxy
  exact IsEquiv.lt_one_iff_lt_one hxy

@[simp]
theorem ofLE_valuation_valuationSubring (p : HeightOneSpectrum R) :
    comapMaximalIdeal (S := (p.valuation F).valuationSubring)
      ((comap_maximalIdeal_ne_bot (K := F)
        (IsDiscreteValuationRing.not_a_field ↥(valuation F p).valuationSubring))) = p := by
  apply my_inj
  simp [IsDiscreteValuationRing.not_a_field ↥(valuation F p).valuationSubring]

end IsDedekindDomain.HeightOneSpectrum

end ValuationSubring
