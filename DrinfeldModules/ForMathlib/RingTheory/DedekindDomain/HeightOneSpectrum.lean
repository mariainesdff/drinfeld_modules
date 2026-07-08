import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import DrinfeldModules.ForMathlib.RingTheory.Valuation.Discrete.Normalized

noncomputable section

-- section ofPrimeOfIsDedekindDomain
-- -- This is in #33010

-- open IsDedekindDomain

-- open Localization IsDedekindDomain.HeightOneSpectrum

-- variable {R : Type*} (K : Type*) [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
--   [IsFractionRing R K] (v : HeightOneSpectrum R)

-- set_option backward.isDefEq.respectTransparency false in
-- instance : IsDedekindDomain (subalgebra.ofField K _ v.asIdeal.primeCompl_le_nonZeroDivisors) :=
--   IsLocalization.AtPrime.isDedekindDomain R v.asIdeal
--     (subalgebra.ofField K _ v.asIdeal.primeCompl_le_nonZeroDivisors)

-- instance : IsLocalRing (subalgebra.ofField K _ v.asIdeal.primeCompl_le_nonZeroDivisors) :=
--   IsLocalization.AtPrime.isLocalRing
--     (subalgebra.ofField K _ v.asIdeal.primeCompl_le_nonZeroDivisors) v.asIdeal

-- set_option backward.isDefEq.respectTransparency false in
-- /-- Given a Dedekind domain `R` in `K`, its field of fractions, the localization of `R` at
-- a prime is a valuation subring of `K`. -/
-- def ValuationSubring.ofPrimeOfIsDedekindDomain : ValuationSubring K :=
--   ValuationSubring.ofSubring
--     (subalgebra.ofField K _ v.asIdeal.primeCompl_le_nonZeroDivisors).toSubring (fun x ↦
--       by simpa [IsLocalization.IsInteger] using ValuationRing.isInteger_or_isInteger
--           (subalgebra.ofField K _ v.asIdeal.primeCompl_le_nonZeroDivisors) x)

-- -- Mathlib.RingTheory.DedekindDomain.AdicValuation
-- --#find_home! ValuationSubring.ofPrimeOfIsDedekindDomain

-- end ofPrimeOfIsDedekindDomain

-- /-
-- Note: Ideally, we would refactor `ValuationSubring.ofPrime`, to unify it with
--   `ValuationSubring.ofPrimeOfIsDedekindDomain`. This would be the proposed refactor:
-- -/

-- variable {R : Type*} (K : Type*) [Field K] [CommRing R] [NoZeroDivisors R]
--   (P : Ideal R) [hp : P.IsPrime] [Algebra R K] [IsFractionRing R K]

-- -- I think this is the right name?
-- abbrev Localization.Subalgebra.atPrime := subalgebra.ofField K _ P.primeCompl_le_nonZeroDivisors

-- open Localization Subalgebra

-- set_option backward.isDefEq.respectTransparency false in
-- def ValuationSubring.ofPrime' [ValuationRing (atPrime K P)] : ValuationSubring K :=
--   ValuationSubring.ofSubring (atPrime K P).toSubring (fun x ↦
--     by simpa [IsLocalization.IsInteger] using ValuationRing.isInteger_or_isInteger
--         (subalgebra.ofField K _ P.primeCompl_le_nonZeroDivisors) x)

-- set_option backward.isDefEq.respectTransparency false in
-- instance (A : ValuationSubring K) (P : Ideal A) [P.IsPrime] : ValuationRing (atPrime K P) :=
--   -- this would need to change of course.
--   inferInstanceAs (ValuationRing (ValuationSubring.ofPrime A P))

section IsDedekindDomain.HeightOneSpectrum

open IsDedekindDomain HeightOneSpectrum

variable (k : Type*) [Field k] {F : Type*} [Field F] [Algebra k F]
variable {R : Type*} [CommRing R] [IsDedekindDomain R] [Algebra R F] [IsFractionRing R F]
variable [Algebra k R] [IsScalarTower k R F]

instance (p : HeightOneSpectrum R) : (p.valuation F).IsTrivialOn k :=
  .of_le_one _ fun a ↦ by
    rw [IsScalarTower.algebraMap_apply k R F]
    exact valuation_le_one p _

/-- The adic valuation attached to a height-one prime is its own normalization. -/
@[simp]
theorem IsDedekindDomain.HeightOneSpectrum.normalized_valuation (p : HeightOneSpectrum R) :
    (p.valuation F).normalized = p.valuation F :=
  Valuation.normalized_eq_self (p.valuation_exists_uniformizer F)

end IsDedekindDomain.HeightOneSpectrum
