import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.DiscreteValuationRing.Basic

-- #33489
section PrimeSpectrum

variable {A : Type*} [CommRing A]

-- @[simp]
-- theorem PrimeSpectrum.asIdeal_bot [IsDomain A] : (⊥ : PrimeSpectrum A).asIdeal = ⊥ := rfl

@[simp]
theorem PrimeSpectrum.asIdeal_top [IsLocalRing A] :
    (⊤ : PrimeSpectrum A).asIdeal = IsLocalRing.maximalIdeal A := rfl

end PrimeSpectrum

-- #33488
namespace Valuation

variable (Γ₀ : Type*) [LinearOrderedCommGroupWithZero Γ₀]
variable {K : Type*} [Field K] (v : Valuation K Γ₀)

attribute [simp] ValuationSubring.mem_top

-- lemma IsNontrivial.exists_one_lt' {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
--     {v : Valuation K Γ₀} [hv : v.IsNontrivial] :
--     ∃ x : K, 1 < v x := by
--   obtain ⟨x, h0, h1⟩ := hv.exists_lt_one
--   use x⁻¹
--   simp [one_lt_inv₀ (zero_lt_iff.mpr h0), h1]

-- lemma IsNontrivial_iff_exists_one_lt {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
--     {v : Valuation K Γ₀} :
--     v.IsNontrivial ↔ ∃ x : K, 1 < v x :=
--   ⟨fun h ↦ by simpa using h.exists_one_lt' (v := v), fun ⟨x, hx1⟩ ↦ ⟨x, by aesop⟩⟩

-- #33604
-- @[simp]
-- theorem valuationSubring_eq_top_iff : v.valuationSubring = ⊤ ↔ ¬ v.IsNontrivial := by
--   simp only [SetLike.ext_iff, mem_valuationSubring_iff, ValuationSubring.mem_top, iff_true,
--     IsNontrivial_iff_exists_one_lt, not_exists, not_lt]

end Valuation

section Ring.DimensionLEOne

variable {A B : Type*} [CommRing A] [IsLocalRing A]

-- #33607
-- Note: I use `Ring.KrullDimLE` so that I don't have to import `Ring.DimensionLEOne` in #33607.
theorem Ring.DimensionLEOne.primeSpectrum_eq_of_isLocalRing [IsDomain A] [hd : Ring.KrullDimLE 1 A]
    (x : PrimeSpectrum A) : x = ⊥ ∨ x = ⊤ := by
  rw [or_iff_not_imp_left]
  intro hne
  have := Ideal.isPrime_bot (α := A)
  rw [Ring.krullDimLE_one_iff_of_isPrime_bot] at hd
  simp [PrimeSpectrum.ext_iff, IsLocalRing.eq_maximalIdeal
    (hd _ (by simpa [PrimeSpectrum.ext_iff] using hne) x.isPrime)]

end Ring.DimensionLEOne

-- Testing that `Ring.DimensionLEOne.primeSpectrum_eq_of_isLocalRing` applies to the desired case.
section IsDiscreteValuationRing

variable {A : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]

example (x : PrimeSpectrum A) : x = ⊥ ∨ x = ⊤ :=
  have := Ideal.isPrime_bot (α := A)
  have : Ring.KrullDimLE 1 A := by
    rw [Ring.krullDimLE_one_iff_of_isPrime_bot]
    exact fun _ hbot hP ↦ Ring.DimensionLEOne.maximalOfPrime hbot hP
  Ring.DimensionLEOne.primeSpectrum_eq_of_isLocalRing x

end IsDiscreteValuationRing


-- #33609
-- change `Ideal.bot_prime` to an instance. (Is this a good idea?)
-- instance {α : Type*} [Semiring α] [Nontrivial α] [NoZeroDivisors α] : (⊥ : Ideal α).IsPrime :=
--   Ideal.isPrime_bot

namespace ValuationSubring

variable {K : Type*} [Field K]

-- #33610
-- @[simp]
-- theorem toSubring_top : (⊤ : ValuationSubring K).toSubring = ⊤ := rfl

variable {A B : ValuationSubring K}

-- #33612
-- variable (K) in
-- noncomputable abbrev fieldTop : Field (⊤ : ValuationSubring K) := by
--   apply Field.ofIsUnitOrEqZero
--   intro ⟨a, ha⟩
--   by_cases h0 : a = 0
--   · aesop
--   · left
--     rw [isUnit_iff_exists_inv']
--     use ⟨a⁻¹, ValuationSubring.mem_top _⟩
--     aesop

-- This needs #33612, #33609

-- @[simp]
-- theorem idealOfLE_self : A.idealOfLE A (refl _) = IsLocalRing.maximalIdeal A := rfl

-- @[simp]
-- theorem idealOfLE_top : A.idealOfLE ⊤ (fun _ _ => trivial) = ⊥ := by
--   rw [Submodule.eq_bot_iff, ValuationSubring.idealOfLE]
--   intro x hx
--   let := instFieldSubtypeMemTop (K := K)
--   simp only [IsLocalRing.maximalIdeal_eq_bot, Ideal.mem_comap, Submodule.mem_bot,
--     Subtype.ext_iff, ZeroMemClass.coe_zero] at hx ⊢
--   rw [← hx]
--   rfl

-- @[simp]
-- theorem ofPrime_bot : A.ofPrime (⊥ : Ideal A) = ⊤ := by
--   simp [← idealOfLE_top, ValuationSubring.ofPrime_idealOfLE]

-- @[simp]
-- theorem ofPrime_top : A.ofPrime (IsLocalRing.maximalIdeal A) = A := by simp [← idealOfLE_self]

variable [Ring.DimensionLEOne A]

theorem eq_self_or_eq_top_of_le (hle : A ≤ B) : A = B ∨ B = ⊤ := by
  have : Ring.KrullDimLE 1 A := by
    rw [Ring.krullDimLE_one_iff_of_isPrime_bot]
    exact fun _ hbot hP ↦ Ring.DimensionLEOne.maximalOfPrime hbot hP
  obtain h | h := Ring.DimensionLEOne.primeSpectrum_eq_of_isLocalRing
    ((primeSpectrumEquiv A).symm ⟨B, hle⟩) <;>
    (replace h := congr((primeSpectrumEquiv A) $h); simp_all)

theorem eq_of_le_of_ne_top (hle : A ≤ B) (hTop : B ≠ ⊤) : A = B := by
  obtain h | h := eq_self_or_eq_top_of_le hle <;> simp_all

theorem eq_of_le_of_ne_self (hle : A ≤ B) (hne : A ≠ B) : B = ⊤ := by
  obtain h | h := eq_self_or_eq_top_of_le hle <;> simp_all

theorem eq_of_lt (hlt : A < B) : B = ⊤ := by
  obtain h | h := eq_self_or_eq_top_of_le hlt.le <;> simp_all

end ValuationSubring
