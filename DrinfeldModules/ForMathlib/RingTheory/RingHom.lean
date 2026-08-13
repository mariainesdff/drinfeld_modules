/-
Copyright (c) 2026 María Inés de Frutos-Fernández, Xavier Généreux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: María Inés de Frutos-Fernández, Xavier Généreux
-/
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas

/-! # RingEquiv lemmas -/
section Ring

-- TODO: delete?
-- theorem RingEquiv.mem_range_algebraMap_of_isIntegral {R S : Type*} [CommRing R] [CommRing S]
--     (hS : ∀ {x : FractionRing S}, IsIntegral S x → ∃ y, (algebraMap S (FractionRing S)) y = x)
--     (e : R ≃+* S) {x : FractionRing R} (hx : IsIntegral R x) :
--     x ∈ Set.range (algebraMap R (FractionRing R)) := by
--   set e' : FractionRing R ≃+* FractionRing S := IsFractionRing.ringEquivOfRingEquiv e with he'
--   have hx' : IsIntegral S (e' x) := by
--     let : Algebra R S := e.toRingHom.toAlgebra
--     have heq (r : R) : (algebraMap R S) r = e r := rfl
--     have (r : R) : (algebraMap R (FractionRing S)) r =
--         (algebraMap S (FractionRing S)) (algebraMap R S r) := rfl
--     rw [he', RingEquiv.isIntegral_iff e.symm]
--     · let f : FractionRing R ≃ₐ[R] FractionRing S :=
--       { e' with
--         commutes' r := by  simp [he', this, heq] }
--       exact (isIntegral_algEquiv f).mpr hx
--     · ext s
--       simp [this, heq, apply_symm_apply]
--   obtain ⟨y', hy'⟩ := hS hx'
--   use e.symm y'
--   rw [← IsFractionRing.ringEquivOfRingEquiv_algebraMap (K := FractionRing S) e.symm, hy', he',
--     ← IsFractionRing.ringEquivOfRingEquiv_symm, symm_apply_apply]

-- Note: We don't need above if we use `IsIntegrallyClosed.isIntegral_iff`.

-- [Mathlib.RingTheory.DedekindDomain.Dvr]
theorem IsDedekindDomain.of_ringEquiv {R S : Type*} [CommRing S] [IsDedekindDomain S]
    [CommRing R] (e : R ≃+* S) : IsDedekindDomain R := by
  have : IsIntegrallyClosed R := IsIntegrallyClosed.of_equiv e.symm
  rw [isDedekindDomain_iff R (FractionRing R)]
  exact ⟨MulEquiv.isDomain _ (e : R ≃* S), isNoetherianRing_of_ringEquiv _ e.symm,
    Ring.DimensionLEOne.of_ringEquiv e, fun hx ↦ IsIntegrallyClosed.isIntegral_iff.mp hx⟩

end Ring
