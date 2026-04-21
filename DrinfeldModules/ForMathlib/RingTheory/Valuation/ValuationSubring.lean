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
