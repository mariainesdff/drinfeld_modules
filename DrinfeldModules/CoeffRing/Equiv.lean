/-
Copyright (c) 2026 María Inés de Frutos-Fernández, Xavier Généreux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: María Inés de Frutos-Fernández, Xavier Généreux
-/
import DrinfeldModules.CoeffRing.Defs
import DrinfeldModules.ForMathlib.RingTheory.Valuation.ValuativeRel.Normalized

/-! # Equivalent characterizations of `coeffRing`

In this file we prove provide two equivalent characterizations of `coeffRing k v`:
* `mem_coeffRing_iff_valuation` shows that a term `x` belongs to `coeffRing k v` if and only if
for every `ℤᵐ⁰`-valued discrete valuation `w` on `F` which is trivial on `k` and not equivalent
to `v`, `w x` is less than or equal to one.
* `mem_coeffRing_iff_valuativeRel` shows that a term `x` belongs to `coeffRing k v` if and only if
for every `w : ValuativeRel F` which has rank at most one, is discrete and nontrivial, and whose
associated valuation is trivial on `k` and not equivalent to `v` (expressed as `v` not being
compatible with `w`), `w.valuation F x` is less than or equal to one.
 -/

open Place Valuation WithZero

variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
  (k : Type*) [Field k] {F : Type*} [Field F] [Algebra k F] (v : Valuation F Γ) (x : F)

lemma mem_coeffRing_iff_valuation :
    x ∈ coeffRing k v ↔ ∀ (w : Valuation F ℤᵐ⁰) [IsTrivialOn k w] [w.IsRankOneDiscrete]
      (_ : ¬ w.IsEquiv v), w x ≤ 1 := by
  rw [mem_coeffRing_iff]
  refine ⟨fun hP w ht hr hne ↦ ?_, fun hv Q hQ ↦ ?_⟩
  · simpa using hP (Place.ofValuation k w)
      (fun h ↦ hne ((Valuation.isEquiv_valuation_valuationSubring w).trans h))
  · have : IsTrivialOn k Q.valuation.normalized := by
      rw [← Q.valuation.normalized_isEquiv.isTrivialOn_iff]
      infer_instance
    simpa [← Q.valuation.normalized_isEquiv.le_one_iff_le_one] using hv Q.valuation.normalized
      (fun h ↦ hQ (Q.valuation.normalized_isEquiv.trans h))

lemma mem_coeffRing_iff_valuativeRel :
    x ∈ coeffRing k v ↔ ∀ (w : ValuativeRel F) [IsTrivialOn k w.valuation] [w.IsRankLeOne]
      [w.IsDiscrete] [w.IsNontrivial] (_ : ¬ v.Compatible), w.valuation F x ≤ 1 := by
  rw [mem_coeffRing_iff_valuation]
  refine ⟨fun hx vr ht hr hd hnt hvvr ↦ ?_, fun hx w ht hr hvw ↦ ?_⟩
  · have : IsTrivialOn k vr.valuation.normalized := by
      rwa [← (Valuation.normalized_isEquiv _).isTrivialOn_iff]
    have hvr : ¬ vr.valuation.normalized.IsEquiv v := by
      rw [compatible_iff_isEquiv] at hvvr
      exact fun h ↦ hvvr (h.symm.trans (ValuativeRel.valuation F).normalized_isEquiv.symm)
    specialize hx vr.valuation.normalized hvr
    rwa [(Valuation.normalized_isEquiv _).le_one_iff_le_one]
  · let := (ValuativeRel.ofValuation w)
    have hcomp : w.Compatible := Compatible.ofValuation w
    have : (ValuativeRel.ofValuation w).IsNontrivial := by
      rw [ValuativeRel.isNontrivial_iff_isNontrivial w]
      infer_instance
    have hw : ¬ @v.Compatible _ _ _ _ (ValuativeRel.ofValuation w) := by
      rw [compatible_iff_isEquiv]
      exact fun h ↦ hvw ((ValuativeRel.isEquiv_ofValuation w).trans h.symm)
    specialize hx (ValuativeRel.ofValuation w) hw
    rwa [(w.compatible_iff_isEquiv.mp hcomp).le_one_iff_le_one]

-- These are not used here anymore, but I still think are nice to have:

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum

-- TODO: move
--Mathlib.RingTheory.DedekindDomain.AdicValuation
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
-- DrinfeldModules.ForMathlib.RingTheory.Valuation.ValuationSubring.IsTrivialOn
lemma Valuation.isTrivialOn_iff_mem_valuationSubring {Γ₀ B : Type*}
    [LinearOrderedCommGroupWithZero Γ₀] (A : Type*) [Field A] [Field B] [Algebra A B]
    (v : Valuation B Γ₀) :
    IsTrivialOn A v ↔ ∀ a : A, algebraMap A B a ∈ v.valuationSubring :=
  ⟨fun h a ↦ by simp [← ValuationSubring.valuation_le_one_iff],
    fun h ↦ ⟨fun a ha ↦ le_antisymm (h a) (by simpa [ha, inv_le_one_iff₀] using h a⁻¹)⟩⟩
