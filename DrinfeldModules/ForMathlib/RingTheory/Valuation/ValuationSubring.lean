import DrinfeldModules.ForMathlib.RingTheory.DedekindDomain.HeightOneSpectrum
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import DrinfeldModules.ForMathlib.RingTheory.Valuation.Discrete.Basic

section ValuationSubring

variable {K : Type*} [Field K] (R : Subring K)

-- TODO : PR
@[simp]
theorem ValuationSubring.ofSubring_toSubring (hR : ∀ x : K, x ∈ R ∨ x⁻¹ ∈ R) :
  (ValuationSubring.ofSubring R hR).toSubring = R := rfl

end ValuationSubring

-- This section is in #33010
noncomputable section

open IsDedekindDomain

open Localization IsDedekindDomain.HeightOneSpectrum

variable {R : Type*} (K : Type*) [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] (v : HeightOneSpectrum R)

open ValuationSubring

open scoped algebraMap in
theorem ofPrimeOfIsDedekindDomain_le_valuationValuationSubring :
    ofPrimeOfIsDedekindDomain K v ≤ (valuation K v).valuationSubring := by
  rintro x ⟨a, s, hs, rfl⟩
  suffices (valuation K v) (a / (s : K)) ≤ 1 by rwa [division_def (a : K) s] at this
  rwa [valuation_div_le_one_iff (K := K) v a (by aesop) (fun _ ↦ by contradiction)]

instance : Algebra R (ofPrimeOfIsDedekindDomain K v) :=
  (subalgebra.ofField K _ v.asIdeal.primeCompl_le_nonZeroDivisors).algebra'

instance : IsScalarTower R (ofPrimeOfIsDedekindDomain K v) K :=
  IsScalarTower.of_algebraMap_eq (fun _ ↦ rfl)

instance : Module.IsTorsionFree R (ofPrimeOfIsDedekindDomain K v) := Subalgebra.instIsTorsionFree ..

instance : IsDedekindDomain (ofPrimeOfIsDedekindDomain K v) :=
  IsLocalization.AtPrime.isDedekindDomain R v.asIdeal
    (subalgebra.ofField K _ v.asIdeal.primeCompl_le_nonZeroDivisors)

-- We shouldn't need this if we have `IsDedekindDomain`.
instance : Ring.KrullDimLE 1 (ofPrimeOfIsDedekindDomain K v) :=
  Ring.KrullDimLE.mk₁' (fun _ hbot _ ↦ IsPrime.to_maximal_ideal hbot)

theorem ofPrimeOfIsDedekindDomain_eq_valuationSubring :
    ofPrimeOfIsDedekindDomain K v = (valuation K v).valuationSubring := by
  apply ValuationSubring.eq_of_le_of_ne_top _
    (ofPrimeOfIsDedekindDomain_le_valuationValuationSubring ..)
  simp [Valuation.IsRankOneDiscrete.instIsNontrivial (HeightOneSpectrum.valuation K v)]
