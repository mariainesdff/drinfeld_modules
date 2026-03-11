import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas

open IsDedekindDomain

universe u
-- In #35533
lemma Algebra.IsIntegral.nontrivial_heightOneSpectrum (R S : Type*) [CommRing R]
    [IsDedekindDomain R] [CommRing S] [Algebra R S] [Module.IsTorsionFree R S]
    [Algebra.IsIntegral R S] [FaithfulSMul R S] [h : Nontrivial (HeightOneSpectrum R)] :
    Nontrivial (HeightOneSpectrum S) := by
  have : Nontrivial S := Function.Injective.nontrivial (FaithfulSMul.algebraMap_injective R S)
  obtain ⟨P, Q, h⟩ := h
  have hP : P.asIdeal.IsMaximal := P.isMaximal
  have hQ : Q.asIdeal.IsMaximal := Q.isMaximal
  have ⟨P', hP'_max, hPP'⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral P.asIdeal (S := S)
  have ⟨Q', hQ'_max, hQQ'⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral Q.asIdeal (S := S)
  have hne : P' ≠ Q' := by
    intro heq
    rw [← heq] at hQQ'
    simp only [Ideal.liesOver_iff] at hPP' hQQ'
    simp only [← hQQ', ← HeightOneSpectrum.ext_iff, h] at hPP'
  have hP' : P' ≠ ⊥ := by
    intro h
    simp only [h, Ideal.liesOver_iff, Ideal.under_bot (A := R)] at hPP'
    exact P.ne_bot hPP'
  have hQ' : Q' ≠ ⊥ := by
    intro h
    simp only [h, Ideal.liesOver_iff, Ideal.under_bot (A := R)] at hQQ'
    exact Q.ne_bot hQQ'
  exact ⟨ ⟨P', hP'_max.isPrime, hP'⟩, ⟨Q', hQ'_max.isPrime, hQ'⟩, by simp [hne]⟩

/- -- From here, in #35532

-- Fix theorem in mathlib
-- Mathlib.RingTheory.Ideal.GoingUp
theorem Ideal.eq_bot_of_comap_eq_bot' {R S F : Type*} [Ring R] [Semiring S] [FunLike F R S]
    [RingHomClass F R S] (f : F) (hf : Function.Surjective f) (I : Ideal S) (h : I.comap f = ⊥) :
    I = ⊥ := by
  ext x
  obtain ⟨y, hy⟩ := hf x
  aesop (add norm [Submodule.eq_bot_iff])

open IsDedekindDomain in
-- Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
theorem RingEquiv.nontrivial_heightOneSpectrum {R S : Type*} [CommRing R] [CommRing S]
    [hS : Nontrivial (HeightOneSpectrum S)] (e : R ≃+* S) : Nontrivial (HeightOneSpectrum R) := by
  obtain ⟨P, Q, hpq⟩ := hS
  have : P.asIdeal.comap e ≠ ⊥ := (Ideal.eq_bot_of_comap_eq_bot' e e.surjective _).mt P.ne_bot
  use ⟨P.asIdeal.comap e, P.asIdeal.comap_isPrime e,
      (Ideal.eq_bot_of_comap_eq_bot' e e.surjective _).mt P.ne_bot⟩,
    ⟨Q.asIdeal.comap e, Q.asIdeal.comap_isPrime e,
      (Ideal.eq_bot_of_comap_eq_bot' e e.surjective _).mt Q.ne_bot⟩
  contrapose! hpq
  simp only [HeightOneSpectrum.mk.injEq] at hpq
  replace hpq := congr(Ideal.map e $hpq)
  simpa [Ideal.map_comap_of_surjective _ (e.surjective), HeightOneSpectrum.ext_iff] using hpq

-- Mathlib.RingTheory.DedekindDomain.Basic
theorem Ring.DimensionLEOne.of_ringEquiv {R S : Type*} [CommRing R] [CommRing S]
    [hS : Ring.DimensionLEOne S] (e : R ≃+* S) :
    Ring.DimensionLEOne R where
  maximalOfPrime {P} hP_ne hP_prime := by
    rw [← Ideal.map_comap_eq_self_of_equiv e.symm P,
      Ideal.isMaximal_map_iff_of_bijective _ e.symm.bijective]
    apply Ring.DimensionLEOne.maximalOfPrime ?_ (P.comap_isPrime e.symm)
    simp [Ideal.map_eq_bot_iff_of_injective e.injective, hP_ne] -/
