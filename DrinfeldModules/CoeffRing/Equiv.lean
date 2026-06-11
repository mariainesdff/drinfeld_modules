/-
Copyright (c) 2026 María Inés de Frutos-Fernández, Xavier Généreux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: María Inés de Frutos-Fernández, Xavier Généreux
-/
import DrinfeldModules.CoeffRing.Defs
import DrinfeldModules.ForMathlib.RingTheory.Valuation.ValuativeRel.Basic

open Valuation WithZero

variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
  (k : Type*) [Field k] {F : Type*} [Field F] [Algebra k F] (v : Valuation F Γ) (x : F)

lemma mem_coeffRing_iff : x ∈ coeffRing k v ↔
    ∀ (w : ValuativeRel F) [IsTrivialOn k w.valuation] [w.IsRankLeOne]
    [w.IsDiscrete] [w.IsNontrivial] (_ : ¬ v.Compatible), w.valuation F x ≤ 1 := by
  simp [coeffRing]

lemma mem_coeffRing_iff_valuation : x ∈ coeffRing k v ↔
    ∀ (w : Valuation F ℤᵐ⁰) [IsTrivialOn k w] [w.IsRankOneDiscrete]
      (_ : ¬ w.IsEquiv v), w x ≤ 1 := by
  rw [mem_coeffRing_iff]
  refine ⟨fun hx w ht hr hvw ↦ ?_, fun hx vr ht hr hd hnt hvvr ↦ ?_⟩
  · let := (ValuativeRel.ofValuation w)
    have hcomp : w.Compatible := Compatible.ofValuation w
    have : (ValuativeRel.ofValuation w).IsNontrivial := by
      rw [ValuativeRel.isNontrivial_iff_isNontrivial w]
      infer_instance
    have hw : ¬ @v.Compatible _ _ _ _ (ValuativeRel.ofValuation w) := by
      rw [compatible_iff_isEquiv]
      intro h
      exact hvw ((ValuativeRel.isEquiv_ofValuation w).trans h.symm)
    specialize hx (ValuativeRel.ofValuation w) hw
    rwa [(w.compatible_iff_isEquiv.mp hcomp).le_one_iff_le_one]
  · have : IsTrivialOn k vr.valuation.normalized := by
      rwa [← (Valuation.normalized_isEquiv _).isTrivialOn_iff]
    have hvr : ¬ vr.valuation.normalized.IsEquiv v := by
      rw [compatible_iff_isEquiv] at hvvr
      intro h
      apply hvvr (h.symm.trans (ValuativeRel.valuation F).normalized_isEquiv.symm)
    specialize hx vr.valuation.normalized hvr
    rwa [(Valuation.normalized_isEquiv _).le_one_iff_le_one]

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
instance ValuationSubring.valuation_isRankOneDiscrete {F : Type*} [Field F] (A : ValuationSubring F)
    [IsDiscreteValuationRing A] : A.valuation.IsRankOneDiscrete := by
  have heq : A.valuation.IsEquiv (IsDedekindDomain.HeightOneSpectrum.valuation F
    (IsDiscreteValuationRing.maximalIdeal ↥A)) := by
    rw [isEquiv_iff_val_le_one]
    intro x
    simp only [ValuationSubring.valuation_le_one_iff]
    refine ⟨fun hx ↦ (IsDiscreteValuationRing.maximalIdeal ↥A).valuation_le_one ⟨x, hx⟩,
      fun hx ↦ ?_⟩
    · rw [show (x ∈ A ↔ x ∈ (algebraMap A F).range) by simp]
      apply mem_integers_of_valuation_le_one F
      intro v
      rwa [Subsingleton.elim v]
  exact heq.isRankOneDiscrete_iff.mpr (IsDiscreteValuationRing.isRankOneDiscrete A F)

lemma mem_coeffRing_iff_valuationSubring : x ∈ coeffRing k v ↔
    ∀ (A : ValuationSubring F) [A.valuation.IsTrivialOn k] [IsDiscreteValuationRing A]
      (_ : A ≠ v.valuationSubring), x ∈ A := by
  rw [mem_coeffRing_iff_valuation]
  refine ⟨fun hw A ht hdvr hne ↦ ?_, fun hA w ht hr hne ↦ ?_⟩
  · have : IsTrivialOn k A.valuation.normalized := by
      rwa [← A.valuation.normalized_isEquiv.isTrivialOn_iff]
    have hAv : ¬A.valuation.normalized.IsEquiv v := by
      have : A.valuation.normalized.valuationSubring = A := by
        rw [(isEquiv_iff_valuationSubring _ _).mp A.valuation.normalized_isEquiv.symm,
          ValuationSubring.valuationSubring_valuation]
      rwa [Valuation.isEquiv_iff_valuationSubring, this]
    specialize hw A.valuation.normalized hAv
    have hA : A.valuation x ≤ 1 := by
      rwa [A.valuation.normalized_isEquiv.le_one_iff_le_one]
    simpa using hA
  · have : IsTrivialOn k w.valuationSubring.valuation := by
      rwa [(isEquiv_valuation_valuationSubring w).symm.isTrivialOn_iff]
    have hvw : w.valuationSubring ≠ v.valuationSubring := by
      rwa [ne_eq, ← isEquiv_iff_valuationSubring]
    specialize hA w.valuationSubring hvw
    simpa using hA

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

lemma mem_coeffRing_iff_valuationSubring' : x ∈ coeffRing k v ↔
    ∀ (A : ValuationSubring F) (_ : ∀ c : k, algebraMap k F c ∈ A) [IsDiscreteValuationRing A]
      (_ : A ≠ v.valuationSubring), x ∈ A := by
  rw [mem_coeffRing_iff_valuationSubring]
  have (A : ValuationSubring F) : IsTrivialOn k A.valuation ↔ ∀ c : k, algebraMap k F c ∈ A := by
     rw [Valuation.isTrivialOn_iff_mem_valuationSubring]
     simp
  simp_rw [this]
