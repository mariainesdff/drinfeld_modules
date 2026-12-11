/-
Copyright (c) 2026 María Inés de Frutos-Fernández, Xavier Généreux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: María Inés de Frutos-Fernández, Xavier Généreux
-/
import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation

/-!
# Adic valuations on Dedekind domains
-/

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum

noncomputable instance IsLocalRing.instUniqueHeightOneSpectrum {R : Type*} [CommRing R]
    [IsDomain R] [IsDiscreteValuationRing R] :
    Unique (HeightOneSpectrum R) := by
  set m := (IsLocalRing.maximal_ideal_unique R).choose with hm_def -- TODO: fix name in Mathlib
  have hm : m.IsMaximal := (IsLocalRing.maximal_ideal_unique R).choose_spec.1
  have h : Inhabited (HeightOneSpectrum R) :=
    ⟨ofPrime (m.prime_of_isPrime (eq_maximalIdeal hm ▸ IsDiscreteValuationRing.not_a_field R)
      (hm.isPrime' m))⟩
  apply Unique.mk h
  intro p
  rw [HeightOneSpectrum.ext_iff, eq_maximalIdeal p.isMaximal, ← eq_maximalIdeal (isMaximal _)]
