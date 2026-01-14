import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.DedekindDomain.AdicValuation

noncomputable section

open IsDedekindDomain

open Localization IsDedekindDomain.HeightOneSpectrum

variable {R : Type*} (K : Type*) [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] (v : HeightOneSpectrum R)

-- This is in Mathlib
open scoped algebraMap in
theorem IsDedekindDomain.HeightOneSpectrum.valuation_div_le_one_iff
    (a : R) {b : R} (hb : b ≠ 0) (h : b ∈ v.asIdeal → a ∉ v.asIdeal) :
    (valuation K v) (a / b) ≤ 1 ↔ b ∉ v.asIdeal := sorry

instance : IsDedekindDomain (subalgebra.ofField K _ v.asIdeal.primeCompl_le_nonZeroDivisors) :=
  IsLocalization.AtPrime.isDedekindDomain R v.asIdeal
    (subalgebra.ofField K _ v.asIdeal.primeCompl_le_nonZeroDivisors)

instance : IsLocalRing (subalgebra.ofField K _ v.asIdeal.primeCompl_le_nonZeroDivisors) :=
  IsLocalization.AtPrime.isLocalRing
    (subalgebra.ofField K _ v.asIdeal.primeCompl_le_nonZeroDivisors) v.asIdeal

/-- Given a Dedekind domain `R` in `K`, its field of fractions, the localization of `R` at
a prime is a valuation subring of `K`. -/
def ValuationSubring.ofPrimeOfIsDedekindDomain : ValuationSubring K := ValuationSubring.ofSubring
    (subalgebra.ofField K _ v.asIdeal.primeCompl_le_nonZeroDivisors).toSubring (fun x ↦
      by simpa [IsLocalization.IsInteger] using ValuationRing.isInteger_or_isInteger
          (subalgebra.ofField K _ v.asIdeal.primeCompl_le_nonZeroDivisors) x)
