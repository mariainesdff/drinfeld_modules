/-
Copyright (c) 2026 María Inés de Frutos-Fernández, Xavier Généreux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: María Inés de Frutos-Fernández, Xavier Généreux
-/
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
import Mathlib.RingTheory.Valuation.IsTrivialOn
import DrinfeldModules.ForMathlib.RingTheory.Valuation.Discrete.Normalized

/-! # HeightOneSpectrum -/
noncomputable section

section IsDedekindDomain.HeightOneSpectrum

open IsDedekindDomain HeightOneSpectrum

theorem IsDedekindDomain.HeightOneSpectrum.exists_asIdeal_ne {R : Type*} [CommRing R]
    [Nontrivial (HeightOneSpectrum R)] (J : Ideal R) :
    ∃ P : HeightOneSpectrum R, P.asIdeal ≠ J := by
  obtain ⟨P, Q, hPQ⟩ := exists_pair_ne (HeightOneSpectrum R)
  by_cases h : P.asIdeal = J
  · exact ⟨Q, by grind [HeightOneSpectrum]⟩
  · exact ⟨P, h⟩

variable (k : Type*) [Field k] {F : Type*} [Field F] [Algebra k F]
variable {R : Type*} [CommRing R] [IsDedekindDomain R] [Algebra R F] [IsFractionRing R F]
variable [Algebra k R] [IsScalarTower k R F]

-- in #42771
instance (p : HeightOneSpectrum R) : (p.valuation F).IsTrivialOn k :=
  .of_le_one _ fun a ↦ by
    rw [IsScalarTower.algebraMap_apply k R F]
    exact valuation_le_one p _

-- in #42771
theorem IsDedekindDomain.HeightOneSpectrum.transcendental_algebraMap_of_mem
    (p : HeightOneSpectrum R) {a : R} (ha0 : a ≠ 0) (ha : a ∈ p.asIdeal) :
    Transcendental k (algebraMap R F a) := by
  refine Valuation.transcendental_of_ne_one (v := p.valuation F) k _ ?_ (ne_of_lt ?_)
  · simpa using ha0
  · rwa [valuation_lt_one_iff_dvd, Ideal.dvd_span_singleton]

/-- The adic valuation attached to a height-one prime is its own normalization. -/
@[simp]
theorem IsDedekindDomain.HeightOneSpectrum.normalized_valuation (p : HeightOneSpectrum R) :
    (p.valuation F).normalized = p.valuation F :=
  Valuation.normalized_eq_self (p.valuation_exists_uniformizer F)

theorem IsDedekindDomain.HeightOneSpectrum.intValuation_eq_one_of_ne {P Q : HeightOneSpectrum R}
    {f : R} (hf : Ideal.span {f} = P.asIdeal) (hQ : Q ≠ P) : Q.intValuation f = 1 := by
  rw [intValuation_eq_one_iff, ← Ideal.span_singleton_le_iff_mem, hf]
  exact fun h ↦ hQ (HeightOneSpectrum.ext (P.isMaximal.eq_of_le Q.isPrime.ne_top h).symm)

end IsDedekindDomain.HeightOneSpectrum
