/-
Copyright (c) 2026 María Inés de Frutos-Fernández, Xavier Généreux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: María Inés de Frutos-Fernández, Xavier Généreux
-/
import Mathlib.Algebra.GroupWithZero.Range
import Mathlib.Algebra.Order.Group.Cyclic
import Mathlib.Algebra.Group.Subgroup.Order
import Mathlib.RingTheory.Valuation.Discrete.Basic

/-! # Discrete valuations -/

noncomputable section

open MonoidWithZeroHom Valuation IsRankOneDiscrete WithZero

section Ring

variable {R Γ Γ' : Type*} [Ring R] [LinearOrderedCommGroupWithZero Γ]
  [LinearOrderedCommGroupWithZero Γ'] {v : Valuation R Γ} {w : Valuation R Γ'}
-- From here, in #44162

theorem Valuation.IsRankOneDiscrete.valueGroup_genLTOne_eq_generator' [v.IsRankOneDiscrete] :
    LinearOrderedCommGroup.genLTOne v.valueGroup = generator' v := by
  simp only [LinearOrderedCommGroup.genLTOne_eq_of_top]
  let f := Subgroup.topOrderMonoidIso (G := v.valueGroup)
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
  of_isEquiv v.isEquiv_valuation_valuationSubring

variable {v}

theorem exists_zpow_Uniformizer {r : K} (hr : r ≠ 0) (x : Uniformizer v) :
    ∃ n : ℤ, ∃ u : (v.valuationSubring)ˣ, r = (x.val ^ n) * u.val := by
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
