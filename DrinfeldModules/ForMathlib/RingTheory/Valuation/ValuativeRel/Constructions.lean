/-
Copyright (c) 2026 María Inés de Frutos-Fernández, Xavier Généreux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: María Inés de Frutos-Fernández, Xavier Généreux
-/
import DrinfeldModules.ForMathlib.RingTheory.Valuation.Discrete.Basic
import DrinfeldModules.ForMathlib.RingTheory.Valuation.ValuativeRel.Basic
import Mathlib.RingTheory.Valuation.ExtendToLocalization
import Mathlib.RingTheory.Valuation.Quotient

/-! # Equivalent discrete valuations. -/

-- PR to import Mathlib.Algebra.GroupWithZero.Range
lemma MonoidWithZeroHom.valueGroup.mk_eq_div {A B : Type*} [MonoidWithZero A]
    [CommGroupWithZero B] (f : A →*₀ B) {r s : A} (hr : f r ≠ 0) (hs : f s ≠ 0) :
    (valueGroup.mk f r s hr hs : Bˣ) = f s / f r := by
  simp [valueGroup.mk, inv_mul_eq_div]

namespace Valuation

open IsRankOneDiscrete MonoidWithZeroHom

section Ring

variable {R Γ Γ' : Type*} [CommRing R] [LinearOrderedCommGroupWithZero Γ]
  [LinearOrderedCommGroupWithZero Γ'] {v : Valuation R Γ} {w : Valuation R Γ'}
  (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]

-- PR to Mathlib.RingTheory.Valuation.Basic
lemma IsEquiv.supp (h : v.IsEquiv w) : v.supp = w.supp := by
  ext; simp [h.eq_zero]

variable [vr : ValuativeRel R] [hv : v.Compatible]

variable (v) in
noncomputable def vQ : Valuation (R ⧸ vr.supp) Γ := v.onQuot (by
  intro x
  simp only [ValuativeRel.supp_eq_valuation_supp]
  simp only [mem_supp_iff]
  have : vr.valuation.IsEquiv v := by
    apply IsEquiv.symm
    rwa [← compatible_iff_isEquiv]
  simp [this.eq_zero])

lemma onQuot_mk (r : R) : vQ v ((Ideal.Quotient.mk vr.supp) r) = v r := rfl

lemma vQ_isRankOneDiscrete [hv : IsRankOneDiscrete v] : v.vQ.IsRankOneDiscrete where
  exists_generator_lt_one' := by
    let hv' := hv
    obtain ⟨γ, hγ, hg1⟩ := hv'
    refine ⟨γ, ?_, hg1⟩
    rw [hγ]
    ext g
    simp only [mem_valueGroup_iff_exists_mk_of_comm, MonoidWithZeroHom.coe_ofClass]
    refine ⟨fun ⟨x, y, hx0, hy0, h⟩ ↦ by
      use Ideal.Quotient.mk _ x, Ideal.Quotient.mk _ y
      simp only [h, onQuot_mk, ne_eq, hy0, not_false_eq_true, exists_true_left, hx0]
      ext
      simp [valueGroup.mk_eq_div, onQuot_mk],
    fun ⟨x, y, hx0, hy0, h⟩ ↦ ?_⟩
    obtain ⟨r, hr⟩ :=  Ideal.Quotient.mk_surjective x
    obtain ⟨s, hs⟩ :=  Ideal.Quotient.mk_surjective y
    use r, s
    refine ⟨?_, ?_, ?_⟩
    · simpa only [← hr, ne_eq, onQuot_mk] using hx0
    · simpa only [← hs, ne_eq, onQuot_mk] using hy0
    · ext
      rw [valueGroup.mk_eq_div]
      rw [MonoidWithZeroHom.coe_ofClass]
      simp [h, valueGroup.mk_eq_div, ← hr, ← hs, vQ]
      rfl

variable (v w) in
lemma vQ_isEquiv [w.Compatible] : (vQ v).IsEquiv (vQ w) := by
  have h : v.IsEquiv w := v.isEquiv_of_compatible_of_compatible w
  rw [IsEquiv] at h
  rw [IsEquiv]
  intro x y
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective y
  simp [onQuot_mk, h]

variable (L : Type*) [Field L] [Algebra (R ⧸ vr.supp) L] [IsFractionRing (R ⧸ vr.supp) L]

variable (R v) in
noncomputable def vL : Valuation L Γ := by
  refine (vQ v).extendToLocalization (S := nonZeroDivisors (R ⧸ vr.supp)) ?_ L
  intro r hr
  simp only [vQ, Ideal.mem_primeCompl_iff, mem_supp_iff]
  simp only [mem_nonZeroDivisors_iff_ne_zero, ne_eq] at hr
  rw [← mem_supp_iff]
  rw [v.supp_quot]
  have : v.supp = vr.valuation.supp := by
    apply IsEquiv.supp
    rwa [← compatible_iff_isEquiv]
  rw [this]
  simp_rw [← ValuativeRel.supp_eq_valuation_supp]
  simp [Ideal.map_quotient_self (ValuativeRel.supp R), hr]

@[simp]
lemma vL_algebraMap [Algebra R L] [IsScalarTower R (R ⧸ vr.supp) L] (r : R) :
    vL R v L (algebraMap R L r) = v r := by
  have : (algebraMap R L) r = (algebraMap (R ⧸ vr.supp) L) (algebraMap R (R ⧸ vr.supp) r) :=
    IsScalarTower.algebraMap_apply R (R ⧸ vr.supp) L r
  simp only [vL, this, Ideal.Quotient.algebraMap_eq, extendToLocalization_apply_map_apply]
  rw [onQuot_mk]

@[simp]
lemma vL_algebraMap' (r : R ⧸ vr.supp) :
    vL R v L (algebraMap (R ⧸ vr.supp) L r) = vQ v r := by
  simp only [vL,extendToLocalization_apply_map_apply]

lemma vL_isRankOneDiscrete [hv : IsRankOneDiscrete v] : (vL R v L).IsRankOneDiscrete where
  exists_generator_lt_one' := by
    let hv' := v.vQ_isRankOneDiscrete
    obtain ⟨γ, hγ, hg1⟩ := hv'
    refine ⟨γ, ?_, hg1⟩
    rw [hγ]
    ext g
    simp only [mem_valueGroup_iff_exists_mk_of_comm, MonoidWithZeroHom.coe_ofClass]
    refine ⟨fun ⟨x, y, hx0, hy0, h⟩ ↦ ?_, fun ⟨x, y, hx0, hy0, h⟩ ↦ ?_⟩
    · use algebraMap _ L x, algebraMap _ L y
      refine ⟨by simp [hx0], by simp [hy0], ?_⟩
      rw [h]
      ext
      simp [valueGroup.mk_eq_div]
    obtain ⟨nx, dx, hdx0, hx⟩ := IsFractionRing.div_surjective (R ⧸ vr.supp) x
    obtain ⟨ny, dy, hdy0, hy⟩ := IsFractionRing.div_surjective (R ⧸ vr.supp) y
    simp only [mem_nonZeroDivisors_iff_ne_zero, ne_eq] at hdx0 hdy0
    simp only [← hx, map_div₀, vL_algebraMap', ne_eq, div_eq_zero_iff, not_or, ← hy] at hx0 hy0
    refine ⟨nx * dy, dx * ny,by simp [hx0, hy0], by simp [hx0, hy0], ?_⟩
    · ext
      rw [valueGroup.mk_eq_div]
      rw [MonoidWithZeroHom.coe_ofClass]
      simp [h, valueGroup.mk_eq_div, ← hx, ← hy]
      field_simp -- This is slow

lemma vL_isEquiv [w.Compatible] : (vL R v L).IsEquiv (vL R w L) := by
  have h' : v.IsEquiv w := v.isEquiv_of_compatible_of_compatible w
  have h : v.vQ.IsEquiv w.vQ := vQ_isEquiv v w
  rw [IsEquiv] at h
  rw [isEquiv_iff_val_le_one]
  intro x
  obtain ⟨nx, dx, hx0, rfl⟩ := IsFractionRing.div_surjective (R ⧸ vr.supp) x
  simp only [map_div₀]
  rw [div_le_one₀, div_le_one₀]
  · simp only [vL, extendToLocalization_apply_map_apply, h]
  all_goals
    rw [pos_iff_ne_zero, ne_zero_iff]
    exact IsLocalization.to_map_ne_zero_of_mem_nonZeroDivisors L (fun ⦃x⦄ a ↦ a) hx0

open WithZero in
lemma vL_mem_range {v : Valuation R ℤᵐ⁰} [IsRankOneDiscrete v] [v.Compatible]
    (hv : WithZero.exp (-1) ∈ Set.range v) :
    WithZero.exp (-1) ∈ Set.range (vL R v L) := by
  obtain ⟨r, hr⟩ := hv
  exact ⟨algebraMap (R ⧸ ValuativeRel.supp R) L r, by  simp [vL, onQuot_mk, hr]⟩

end Ring

end Valuation
