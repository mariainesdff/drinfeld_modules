/-
Copyright (c) 2026 María Inés de Frutos-Fernández, Xavier Généreux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: María Inés de Frutos-Fernández, Xavier Généreux
-/
import DrinfeldModules.ForMathlib.Algebra.GroupWithZero.Range
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Valuation.Discrete.Basic

/-! # valueGroupComapHom -/

namespace Valuation

open MonoidWithZeroHom

variable (k : Type*) {F Γ : Type*} [Field k] [Field F] [Algebra k F]
  [LinearOrderedCommGroupWithZero Γ]

/-- The canonical multiplicative map from the value group of the comap of a valuation
  `v : Valuation F Γ` under `algebraMap k F` to the value group of `v`. -/
def valueGroupComapHom (v : Valuation F Γ) :
    (ofClass (comap (algebraMap k F) v)).valueGroup →* (ofClass v).valueGroup := by
  apply MonoidHom.codRestrict (Subgroup.subtype _)
  intro γ
  obtain ⟨r, s, hr, hs, rfl⟩ := (MonoidWithZeroHom.exists_mk _ γ)
  simp only [mem_valueGroup_iff_exists_mk_of_comm,
    MonoidWithZeroHom.coe_ofClass, ne_eq, map_eq_zero]
  exact ⟨algebraMap _ _ r, algebraMap _ _ s, by simpa using hr, by simpa using hs, rfl⟩

lemma valueGroupComapHom_injective {v : Valuation F Γ} :
    Function.Injective (v.valueGroupComapHom k) := by
  intro g g' h
  ext
  simp only [valueGroupComapHom, MonoidHom.codRestrict_apply, Subtype.ext_iff,
    Subgroup.subtype_apply] at h
  rw [h]

lemma comap_isRankOneDiscrete [IsGalois k F] [FiniteDimensional k F]
    {v : Valuation F Γ} [v.IsRankOneDiscrete] (hv : ∀ (σ : Gal(F/k)) (x : F), v (σ x) = v x) :
    (v.comap (algebraMap k F)).IsRankOneDiscrete := by
  obtain ⟨⟨u, hu_mem⟩, hu⟩ := v.exists_isUniformizer_of_isCyclic_of_nontrivial
  set vu := v.comap (algebraMap k F) (Algebra.norm k u)
  have hvu : IsUnit vu := by simp [vu, hu.ne_zero]
  have hvu_mem : hvu.unit ∈ (ofClass (comap (algebraMap k F) v)).valueGroup := by
    simp only [mem_valueGroup_iff_of_comm, MonoidWithZeroHom.coe_ofClass, comap_apply, ne_eq,
      map_eq_zero, IsUnit.unit_spec]
    exact ⟨1, one_ne_zero, ((Algebra.norm k) u), by simp [vu]⟩
  have : Nontrivial (ofClass (comap (algebraMap k F) v)).valueGroup := {
    exists_pair_ne := by
      use 1, ⟨hvu.unit, hvu_mem⟩
      rw [ne_eq, Subtype.ext_iff, ← Units.val_inj]
      simp only [OneMemClass.coe_one, Units.val_one, IsUnit.unit_spec, comap_apply, vu]
      rw [Algebra.norm_eq_prod_automorphisms]
      simp only [map_prod]
      let n := Fintype.card Gal(F/k)
      have : ∏ σ : Gal(F/k), v (σ u) = (v u) ^ Fintype.card Gal(F/k) :=
        calc
        _ = ∏ σ : Gal(F/k), v u := Finset.prod_congr rfl (by simp [hv])
        _ = (v u) ^ Fintype.card Gal(F/k) := by simp
      rw [this, ← pow_zero (v u), pow_right_inj₀ hu.val_pos hu.val_lt_one.ne]
      exact NeZero.ne' (Fintype.card Gal(F/k))
  }
  have : IsCyclic (ofClass (comap (algebraMap k F) v)).valueGroup :=
    isCyclic_of_injective _ (v.valueGroupComapHom_injective k)
  exact IsRankOneDiscrete.mk' _

end Valuation
