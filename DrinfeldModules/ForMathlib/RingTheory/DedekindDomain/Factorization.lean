/-
Copyright (c) 2026 María Inés de Frutos-Fernández, Xavier Généreux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: María Inés de Frutos-Fernández, Xavier Généreux
-/
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas

/-!
### Some lemmas on `maxPowDividing` and a version of CRT using it.
-/

open IsDedekindDomain HeightOneSpectrum

noncomputable section

variable {R : Type*} [CommRing R] [IsDedekindDomain R]

namespace Ideal

/-- `P.maxPowDividing I` is trivial exactly at the height-one primes not dividing `I`. -/
theorem mulSupport_maxPowDividing {I : Ideal R} (hI : I ≠ 0) :
    Function.mulSupport (fun P : HeightOneSpectrum R => P.maxPowDividing I) =
      {P : HeightOneSpectrum R | P.asIdeal ∣ I} := by
  ext P
  simp [maxPowDividing, ← Associates.count_ne_zero_iff_dvd hI P.irreducible,
    Ideal.one_eq_top, Ideal.pow_eq_top_iff, P.isPrime.ne_top]
  sorry

theorem finsetProd_heightOneSpectrum_factorization {I : Ideal R} (hI : I ≠ 0) :
    ∏ P : (Ideal.finite_factors hI).toFinset, P.val.maxPowDividing I = I := by
  rw [Finset.prod_coe_sort (Ideal.finite_factors hI).toFinset fun P => P.maxPowDividing I,
    ← finprod_eq_finsetProd_of_mulSupport_subset _
      (le_of_eq (by rw [mulSupport_maxPowDividing hI, Set.Finite.coe_toFinset]))]
  exact finprod_heightOneSpectrum_factorization hI

end Ideal

namespace IsDedekindDomain.HeightOneSpectrum

/-- Similar to `quotientEquivPiFactors` but for `HeightOneSpectrum` and with `maxPowDividing`. -/
def quotientEquivPiMaxPowDividing {I : Ideal R} (hI : I ≠ 0) :
    R ⧸ I ≃+* ∀ P : (Ideal.finite_factors hI).toFinset,
      R ⧸ (P : HeightOneSpectrum R).maxPowDividing I :=
  quotientEquivPiOfProdEq I (fun P : (Ideal.finite_factors hI).toFinset => P)
    _ (by simp [Function.Injective])
    (Ideal.finsetProd_heightOneSpectrum_factorization hI)

end IsDedekindDomain.HeightOneSpectrum
