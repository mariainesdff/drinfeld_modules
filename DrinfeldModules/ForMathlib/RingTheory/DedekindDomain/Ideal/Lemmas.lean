import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas

set_option autoImplicit false -- DO NOT DELETE BEFORE PRing

open IsDedekindDomain

universe u

lemma Algebra.IsIntegral.nontrivial_heightOneSpectrum (R S : Type*) [CommRing R]
    [IsDedekindDomain R] [CommRing S] [Nontrivial S] [Algebra R S] [Module.IsTorsionFree R S]
    [Algebra.IsIntegral R S] [FaithfulSMul R S] [h : Nontrivial (HeightOneSpectrum R)] :
    Nontrivial (HeightOneSpectrum S) := by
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
