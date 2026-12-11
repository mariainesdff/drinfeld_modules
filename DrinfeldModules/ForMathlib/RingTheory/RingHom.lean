/-
Copyright (c) 2026 María Inés de Frutos-Fernández, Xavier Généreux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: María Inés de Frutos-Fernández, Xavier Généreux
-/
import Mathlib.RingTheory.DedekindDomain.Dvr

/-! # RingEquiv lemmas -/
section Ring

theorem IsDedekindDomain.of_ringEquiv {R S : Type*} [CommRing S] [IsDedekindDomain S]
    [CommRing R] (e : R ≃+* S) : IsDedekindDomain R := by
  have : IsIntegrallyClosed R := IsIntegrallyClosed.of_equiv e.symm
  rw [isDedekindDomain_iff R (FractionRing R)]
  exact ⟨MulEquiv.isDomain _ (e : R ≃* S), isNoetherianRing_of_ringEquiv _ e.symm,
    Ring.DimensionLEOne.of_ringEquiv e, fun hx ↦ IsIntegrallyClosed.isIntegral_iff.mp hx⟩

end Ring
