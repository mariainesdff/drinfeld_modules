/-
Copyright (c) 2026 María Inés de Frutos-Fernández, Xavier Généreux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: María Inés de Frutos-Fernández, Xavier Généreux
-/
import DrinfeldModules.CoeffRing.DefsP
import DrinfeldModules.ForMathlib.RingTheory.Valuation.ValuativeRel.Basic
import DrinfeldModules.ForMathlib.RingTheory.Valuation.ValuationSubring.IsDiscreteValuationRing

open Place Valuation WithZero

variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
  (k : Type*) [Field k] {F : Type*} [Field F] [Algebra k F] (S : ValuationSubring F) (x : F)

lemma mem_coeffRing_iff_valuation : x ∈ coeffRing k S ↔
    ∀ (w : Valuation F ℤᵐ⁰) [IsTrivialOn k w] [w.IsRankOneDiscrete]
      (_ : ¬ w.IsEquiv S.valuation), w x ≤ 1 := by
  rw [mem_coeffRing_iff]
  refine ⟨fun hP v ht hr hne ↦ ?_, fun hv Q hQ ↦ ?_⟩
  · rw [isEquiv_iff_valuationSubring, ValuationSubring.valuationSubring_valuation,
      ← ofValuationSubring_valuationSubring k v.valuationSubring] at hne
    simpa using hP (Place.ofValuationSubring k v.valuationSubring) hne
  · have : IsTrivialOn k Q.valuation.normalized := by
      rw [← Q.valuation.normalized_isEquiv.isTrivialOn_iff]
      infer_instance
    have hPQ : ¬Q.valuation.normalized.IsEquiv S.valuation := by
      simpa [Valuation.isEquiv_iff_valuationSubring,
        (isEquiv_iff_valuationSubring _ _).mp Q.valuation.normalized_isEquiv.symm] using hQ
    specialize hv Q.valuation.normalized hPQ
    simpa [← Q.valuation.normalized_isEquiv.le_one_iff_le_one] using hv

lemma mem_coeffRing_iff_valuativeRel : x ∈ coeffRing k S ↔
    ∀ (w : ValuativeRel F) [IsTrivialOn k w.valuation] [w.IsRankLeOne]
    [w.IsDiscrete] [w.IsNontrivial] (_ : ¬ S.valuation.Compatible), w.valuation F x ≤ 1 := by
  rw [mem_coeffRing_iff_valuation]
  refine ⟨fun hx vr ht hr hd hnt hvvr ↦ ?_, fun hx w ht hr hvw ↦ ?_⟩
  · have : IsTrivialOn k vr.valuation.normalized := by
      rwa [← (Valuation.normalized_isEquiv _).isTrivialOn_iff]
    have hvr : ¬ vr.valuation.normalized.IsEquiv S.valuation := by
      rw [compatible_iff_isEquiv] at hvvr
      intro h
      apply hvvr (h.symm.trans (ValuativeRel.valuation F).normalized_isEquiv.symm)
    specialize hx vr.valuation.normalized hvr
    rwa [(Valuation.normalized_isEquiv _).le_one_iff_le_one]
  · let := (ValuativeRel.ofValuation w)
    have hcomp : w.Compatible := Compatible.ofValuation w
    have : (ValuativeRel.ofValuation w).IsNontrivial := by
      rw [ValuativeRel.isNontrivial_iff_isNontrivial w]
      infer_instance
    have hw : ¬ @S.valuation.Compatible _ _ _ _ (ValuativeRel.ofValuation w) := by
      rw [compatible_iff_isEquiv]
      intro h
      exact hvw ((ValuativeRel.isEquiv_ofValuation w).trans h.symm)
    specialize hx (ValuativeRel.ofValuation w) hw
    rwa [(w.compatible_iff_isEquiv.mp hcomp).le_one_iff_le_one]

-- These are not used here anymore, but I still think are nice to have:

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum

-- TODO: move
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

-- TODO: move
lemma Valuation.isTrivialOn_iff_mem_valuationSubring {Γ₀ B : Type*}
    [LinearOrderedCommGroupWithZero Γ₀] (A : Type*) [Field A] [Field B] [Algebra A B]
    (v : Valuation B Γ₀) :
    IsTrivialOn A v ↔ ∀ a : A, algebraMap A B a ∈ v.valuationSubring := by
  refine ⟨fun hA ↦ ?_, fun hA ↦ ?_⟩
  · intro a
    rw [← ValuationSubring.valuation_le_one_iff]
    simp
  · constructor
    intro a ha
    simp_rw [mem_valuationSubring_iff] at hA
    apply le_antisymm (hA a)
    simpa [map_inv₀, ha, inv_le_one_iff₀] using hA a⁻¹
