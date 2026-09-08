/-
Copyright (c) 2026 María Inés de Frutos-Fernández, Xavier Généreux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: María Inés de Frutos-Fernández, Xavier Généreux
-/
import DrinfeldModules.ForMathlib.Algebra.GroupWithZero.Range
import DrinfeldModules.ForMathlib.Algebra.Order.Group.Cyclic
import Mathlib.Algebra.Group.Subgroup.Order
import Mathlib.RingTheory.Valuation.Discrete.Basic

/-! # Discrete valuations -/

noncomputable section

open MonoidWithZeroHom Valuation WithZero

section Ring

variable {R Γ Γ' : Type*} [Ring R] [LinearOrderedCommGroupWithZero Γ]
  [LinearOrderedCommGroupWithZero Γ'] {v : Valuation R Γ} {w : Valuation R Γ'}
namespace Valuation.IsEquiv

/-- An equivalence of valuations `v.IsEquiv w` induces the following map from `ValueGroup₀ v` to
`ValueGroup₀ w`: given `x : ValueGroup₀ v` and nonzero `a b : R` such that `(v a) * x = (v b)`,
`valueGroup₀Fun x` is defined as `(w b) * (w a)⁻¹`. -/
noncomputable def valueGroupFun (h : v.IsEquiv w) (x : valueGroup (.ofClass v)) :
    valueGroup (.ofClass w) :=
  haveI c := ((mem_valueGroup_iff_exists_mk_of_comm (ofClass v)).mp x.2)
  valueGroup.mk (.ofClass w) c.choose c.choose_spec.choose
    (h.eq_zero.ne.mp c.choose_spec.choose_spec.1) (h.eq_zero.ne.mp c.choose_spec.choose_spec.2.1)

theorem valueGroupFun_spec (h : v.IsEquiv w) {r s : R} (hr : v r ≠ 0) (hs : v s ≠ 0) :
    valueGroupFun h (valueGroup.mk (.ofClass v) r s hr hs) =
      valueGroup.mk (.ofClass w) r s (h.eq_zero.ne.mp hr) (h.eq_zero.ne.mp hs) := by
  rw [valueGroupFun]
  generalize_proofs _ _ _ H _
  have c_spec := H.choose_spec.2.2
  simp only [valueGroup.mk_inj (ofClass v) (hr₁ := hr) (hs₁ := hs),
    SetLike.coe_eq_coe, MonoidWithZeroHom.coe_ofClass, ne_eq, valueGroup.mk_inj] at c_spec ⊢
  rwa [← h.eq_iff, eq_comm]

lemma valueGroupFun_eq (h : v.IsEquiv w) (x : valueGroup (.ofClass v)) :
    h.valueGroupFun x = h.valueGroup₀Fun x := by
  obtain ⟨r, s, hr, hs, hx⟩ := ((mem_valueGroup_iff_exists_mk_of_comm (ofClass v)).mp x.2)
  simp only [SetLike.coe_eq_coe] at hx
  rw [hx, valueGroupFun_spec _ hr hs, valueGroup₀Fun_spec]

/-- The order preserving isomorphism between the `valueGroup`s of two equivalent valuations. -/
def orderMonoidIso' (h : v.IsEquiv w) : valueGroup (ofClass v) ≃*o valueGroup (ofClass w) where
  toFun := valueGroupFun h
  invFun := valueGroupFun h.symm
  left_inv x := by
    rw [← WithZero.coe_inj, valueGroupFun_eq, valueGroupFun_eq]
    exact h.orderMonoidIso.left_inv x
  right_inv x := by
    rw [← WithZero.coe_inj, valueGroupFun_eq, valueGroupFun_eq]
    exact h.orderMonoidIso.right_inv x
  map_mul' x y := by
    rw [← WithZero.coe_inj]
    simp only [valueGroupFun_eq, coe_mul]
    change h.orderMonoidIso (x * y) = (h.orderMonoidIso x) * (h.orderMonoidIso y)
    rw [map_mul]
  map_le_map_iff' {x y} := by
    rw [← WithZero.coe_le_coe, valueGroupFun_eq, valueGroupFun_eq]
    change h.orderMonoidIso ↑x ≤ h.orderMonoidIso ↑y ↔ x ≤ y
    simp

lemma orderMonoidIso'_eq (h : v.IsEquiv w) (x : valueGroup (.ofClass v)) :
    h.orderMonoidIso' x = h.orderMonoidIso x := valueGroupFun_eq h x

end Valuation.IsEquiv

theorem Valuation.isRankOneDiscrete_of_isEquiv (h : v.IsEquiv w) [hv : IsRankOneDiscrete v] :
    IsRankOneDiscrete w := by
  have : w.IsNontrivial := (IsEquiv.isNontrivial_iff h).mp (by infer_instance)
  have : IsCyclic (valueGroup (ofClass w)) := by
    rw [← MulEquiv.isCyclic h.orderMonoidIso'.toMulEquiv]
    infer_instance
  exact Valuation.IsRankOneDiscrete.mk' w

theorem Valuation.IsEquiv.isRankOneDiscrete_iff (h : v.IsEquiv w) :
    v.IsRankOneDiscrete ↔ w.IsRankOneDiscrete :=
  ⟨fun _ ↦ isRankOneDiscrete_of_isEquiv h, fun _ ↦ isRankOneDiscrete_of_isEquiv h.symm⟩

theorem Valuation.IsRankOneDiscrete.valueGroup_genLTOne_eq_generator' [v.IsRankOneDiscrete] :
    LinearOrderedCommGroup.genLTOne (ofClass v).valueGroup = generator' v := by
  simp only [LinearOrderedCommGroup.genLTOne_eq_of_top]
  let f := Subgroup.topOrderMonoidIso (G := (ofClass v).valueGroup)
  rw [← f.symm.injective.eq_iff]
  simp only [OrderMonoidIso.toMulEquiv_eq_coe,
     OrderMonoidIso.coe_mulEquiv ]
  rw [f.symm.map_genLTOne, eq_comm]
  apply LinearOrderedCommGroup.Subgroup.genLTOne_unique
  · rw [← map_one f.symm, OrderMonoidIso.lt_symm_apply]
    simp [generator'_lt_one v]
  · simp only [Subgroup.eq_top_iff', Subtype.forall, Subgroup.mem_top, forall_true_left]
    intro γ hγ
    rw [← generator_zpowers_eq_valueGroup, Subgroup.mem_zpowers_iff] at hγ
    obtain ⟨k, hk⟩ := hγ
    exact ⟨k, by simp only [← hk]; rfl⟩

end Ring

section Field

variable {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ)
  [IsRankOneDiscrete v]

instance : IsRankOneDiscrete v.valuationSubring.valuation :=
  Valuation.isRankOneDiscrete_of_isEquiv v.isEquiv_valuation_valuationSubring

variable {v}

theorem exists_zpow_Uniformizer {r : K} (hr : r ≠ 0) (x : Uniformizer v) :
    ∃ n : ℤ, ∃ u : (v.valuationSubring)ˣ, r = (x.1 ^ n) * u.1 := by
  obtain ⟨num, den, hd, rfl⟩ := IsFractionRing.div_surjective (A := v.valuationSubring) r
  have hnum : num ≠ 0 := fun h ↦ by simp [h] at hr
  have hden : den ≠ 0 := fun h ↦ by simp [h] at hr
  obtain ⟨n1, u1, h1⟩ := exists_pow_Uniformizer hnum x
  obtain ⟨n2, u2, h2⟩ := exists_pow_Uniformizer hden x
  have hu2 : ((u2 : v.valuationSubring) : K)⁻¹ = u2⁻¹ :=
    inv_eq_of_mul_eq_one_left (by norm_cast; simp)
  use ((n1 : ℤ) - n2), u1 * u2⁻¹
  simp only [ValuationSubring.algebraMap_apply, h1, SubmonoidClass.coe_pow, h2, div_eq_mul_inv,
    mul_inv_rev, hu2, zpow_sub₀ (Uniformizer.ne_zero x), zpow_natCast, Units.val_mul,
    MulMemClass.coe_mul]
  ring

end Field
