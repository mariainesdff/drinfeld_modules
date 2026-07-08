/-
Copyright (c) 2026 María Inés de Frutos-Fernández, Xavier Généreux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: María Inés de Frutos-Fernández, Xavier Généreux
-/
import DrinfeldModules.ForMathlib.RingTheory.Valuation.Discrete.Equiv
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.RingTheory.Valuation.Discrete.RankOne

/-! # Normalized discrete valuations. -/

namespace Valuation

section map

variable {R Γ₀ Γ'₀ : Type*} [Ring R] [LinearOrderedCommMonoidWithZero Γ₀]
  [LinearOrderedCommMonoidWithZero Γ'₀] {f : Γ₀ →*₀ Γ'₀} (hf : StrictMono ⇑f) (v : Valuation R Γ₀)

lemma IsEquiv.map_self : v.IsEquiv (v.map f hf.monotone) :=
  fun a b ↦ by aesop (add norm StrictMono.le_iff_le)

end map

open Valuation Valuation.IsRankOneDiscrete MonoidWithZeroHom WithZero Function

variable {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]

section Ring

variable {R : Type*} [Ring R] (v : Valuation R Γ₀) [hv : v.IsRankOneDiscrete]

/-- The surjective valuation onto `ℤᵐ⁰` which is equivalent to a given discrete valuation. -/
noncomputable def normalized : Valuation R ℤᵐ⁰ :=
  v.restrict.map (ofClass (hv.valueGroup₀_equiv_withZeroMulInt v))
    (valueGroup₀_equiv_withZeroMulInt_strictMono v).monotone

protected theorem normalized_isEquiv : v.IsEquiv v.normalized :=
  IsEquiv.trans v.isEquiv_restrict (IsEquiv.map_self
    (valueGroup₀_equiv_withZeroMulInt_strictMono v) v.restrict)

instance : v.normalized.IsNontrivial := by
  rw [← v.normalized_isEquiv.isNontrivial_iff]
  infer_instance

instance normalized_isRankOneDiscrete : v.normalized.IsRankOneDiscrete := inferInstance

@[simp]
lemma normalized_inj {x y : R} : v.normalized x = v.normalized y ↔ v x = v y := by
  simp only [normalized, map_apply, MonoidWithZeroHom.coe_ofClass,
    valueGroup₀_equiv_withZeroMulInt_apply]
  rw [(map'_injective (EquivLike.injective _)).eq_iff, v.restrict_inj]

@[simp, grind =]
lemma normalized_eq_zero_iff {x : R} : v.normalized x = 0 ↔ v x = 0 :=
  Valuation.IsEquiv.eq_zero v.normalized_isEquiv.symm

@[simp, grind =]
lemma normalized_eq_one_iff {x : R} : v.normalized x = 1 ↔ v x = 1 :=
  Valuation.IsEquiv.eq_one_iff_eq_one v.normalized_isEquiv.symm

@[simp, grind =]
lemma normalized_le_one_iff {x : R} : v.normalized x ≤ 1 ↔ v x ≤ 1 :=
  Valuation.IsEquiv.le_one_iff_le_one v.normalized_isEquiv.symm

@[simp, grind =]
lemma normalized_lt_one_iff {x : R} : v.normalized x < 1 ↔ v x < 1 :=
  Valuation.IsEquiv.lt_one_iff_lt_one v.normalized_isEquiv.symm

@[simp, grind =]
lemma normalized_one_le_iff {x : R} : 1 ≤ v.normalized x ↔ 1 ≤ v x :=
  Valuation.IsEquiv.one_le_iff_one_le v.normalized_isEquiv.symm

@[simp, grind =]
lemma normalized_one_lt_iff {x : R} : 1 < v.normalized x ↔ 1 < v x :=
  Valuation.IsEquiv.one_lt_iff_one_lt v.normalized_isEquiv.symm

lemma normalized_normalized : v.normalized.normalized = v.normalized := by
  ext r
  simp only [normalized, map_apply]
  simp only [MonoidWithZeroHom.coe_ofClass, valueGroup₀_equiv_withZeroMulInt_apply]
  rw [restrict_def, ValueGroup₀.restrict₀_apply]
  -- simp only [map_apply, MulEquiv.toMonoidWithZeroHom_apply,
  --valueGroup₀_equiv_withZeroMulInt_apply,
  --   map_eq_zero]
  split_ifs with h
  · simp; sorry
  · --simp  [map'_coe, MonoidHom.coe_coe]
    sorry

open  MonoidWithZeroHom.ValueGroup₀

lemma normalized_normalized' : v.normalized.normalized = v.normalized := by
  have : v.restrict.IsRankOneDiscrete := sorry
  ext r
  by_cases hr : r = 0
  · simp [hr]
  · obtain ⟨k, hk⟩ : ∃ k : ℤ, (IsRankOneDiscrete.generator v.restrict) ^ k = v.restrict r := sorry
    simp only [normalized, map_apply]
    erw [← hk]
    sorry
    -- simp only [OrderMonoidIso.toMulEquiv_eq_coe, map_zpow₀, MulEquiv.toMonoidWithZeroHom_apply,
    --   OrderMonoidIso.coe_mulEquiv, valueGroup₀_equiv_withZeroMulInt_apply]
    -- erw [valueGroup₀_equiv_withZeroMulInt_apply]
    -- erw [restrict_def, ValueGroup₀.restrict₀_of_ne_zero]
    -- · simp only [map_apply, MulEquiv.toMonoidWithZeroHom_apply,
    --     valueGroup₀_equiv_withZeroMulInt_apply]
    --   simp only [map'_coe, MonoidHom.coe_coe/- , ← Units.val_zpow_eq_zpow_val -/]
    --   rw [← IsRankOneDiscrete.embedding_generator' v.restrict]
    --   simp only [embedding_apply, map'_coe, Subgroup.subtype_apply, recZeroCoe_coe,
    --     /- ← Units.val_zpow_eq_zpow_val -/]
    -- · sorry
    -- · sorry

set_option pp.instances true in
lemma normalized_normalized'' : v.normalized.normalized = v.normalized := by
  sorry
  -- ext r
  -- simp only [normalized, map_apply]
  -- simp only [MulEquiv.toMonoidWithZeroHom_apply, valueGroup₀_equiv_withZeroMulInt_apply]
  -- erw [valueGroup₀_equiv_withZeroMulInt_apply]
  -- erw [restrict_def, ValueGroup₀.restrict₀_apply]
  -- simp only [map_apply, MulEquiv.toMonoidWithZeroHom_apply,
  --valueGroup₀_equiv_withZeroMulInt_apply,
  --   map_eq_zero]
  -- split_ifs with h
  -- · simp [h]
  -- /- have :
  -- valueGroup (map (valueGroup₀_equiv_withZeroMulInt v).toMonoidWithZeroHom _ v.restrict) =
  --   valueGroup v.restrict := sorry -/

  -- · conv_rhs => erw [restrict_def, ValueGroup₀.restrict₀_apply]
  --   have h' : v r ≠ 0 := sorry
  --   simp only [map'_coe, MonoidHom.coe_coe, h', ↓reduceDIte, coe_inj]
  --   --rw [intEquivOfZPowersEqTop_symm_self]
  --   --have : valueGroup v := ⟨Units.mk0 (v r) h', mem_valueGroup _ ⟨r, rfl⟩⟩
  --   obtain ⟨k, hk⟩ : ∃ k : ℤ, (IsRankOneDiscrete.generator v) ^ k = v r := sorry

  --   sorry

end Ring
section Field

variable {K : Type*} [Field K] (v : Valuation K Γ₀) [hv : v.IsRankOneDiscrete]

@[simp]
theorem valuationSubring_normalized_eq_valuationSubring :
    v.normalized.valuationSubring = v.valuationSubring :=
  (isEquiv_iff_valuationSubring v.normalized v).mp v.normalized_isEquiv.symm

/-- For any `IsRankOneDiscrete` valuation `v` on a field, its normalized form
`v.normalized : K → ℤᵐ⁰` is surjective. -/
lemma normalized_surjective :
    Function.Surjective v.normalized := by
  intro z
  obtain ⟨y, hy⟩ := (Valuation.IsRankOneDiscrete.valueGroup₀_equiv_withZeroMulInt v).surjective z
  obtain ⟨r, hr⟩ := MonoidWithZeroHom.ValueGroup₀.restrict₀_surjective (f := ofClass v) y
  refine ⟨r, ?_⟩
  rw [← hy, ← hr]
  rfl

--TODO: this should not assume `Field K`, right?
/-- `exp(-1) ∈ Set.range v.normalized` for any `IsRankOneDiscrete` valuation `v` on a field. -/
lemma normalized_exp_neg_one_mem_range :
    WithZero.exp (-1 : ℤ) ∈ Set.range v.normalized :=
  v.normalized_surjective _

/-- A rank-one discrete valuation into `ℤᵐ⁰` attaining `exp (-1)` is its own normalization. -/
theorem normalized_eq_self {v : Valuation K ℤᵐ⁰} [v.IsRankOneDiscrete]
    (h : WithZero.exp (-1 : ℤ) ∈ Set.range v) : v.normalized = v :=
  IsRankOneDiscrete.eq_of_valuationSubring_eq_of_mem_range _ _ v.normalized_isEquiv.symm
    v.normalized_exp_neg_one_mem_range h

/-- The normalization of a rank-one discrete valuation is an invariant of its equivalence
class. -/
theorem IsEquiv.normalized_eq {Γ'₀ : Type*} [LinearOrderedCommGroupWithZero Γ'₀]
    {v : Valuation K Γ₀} {w : Valuation K Γ'₀} [v.IsRankOneDiscrete] [w.IsRankOneDiscrete]
    (h : v.IsEquiv w) : v.normalized = w.normalized :=
  IsRankOneDiscrete.eq_of_valuationSubring_eq_of_mem_range _ _
    (v.normalized_isEquiv.symm.trans (h.trans w.normalized_isEquiv))
    v.normalized_exp_neg_one_mem_range w.normalized_exp_neg_one_mem_range

@[simp]
theorem normalized_valuation_valuationSubring_eq_normalized :
    v.valuationSubring.valuation.normalized = v.normalized :=
  v.isEquiv_valuation_valuationSubring.symm.normalized_eq

open MonoidWithZeroHom.ValueGroup₀

--TODO: move to Algebra.GroupWithZero.Range
@[simp]
theorem _root_.MonoidWithZeroHom.ValueGroup₀.restrict₀_inj {A B : Type*} [MonoidWithZero A]
    [GroupWithZero B] {f : A →*₀ B} {a b : A} :
    restrict₀ f a = restrict₀ f b ↔ f a = f b := by
  simp only [restrict₀_apply]
  aesop

-- NOTE: this is in fact a bijection
noncomputable def normalizedValueGroupHom :
    ValueGroup₀ (ofClass v) →*₀ ValueGroup₀ (ofClass v.normalized) where
  toFun x   := v.normalized.restrict (restrict₀_surjective (ofClass v) x).choose
  map_zero' := by simp
  map_one'  := by
    rw [restrict_eq_one_iff, normalized_eq_one_iff, ← restrict_eq_one_iff, restrict_def]
    exact ((restrict₀_surjective (ofClass v)) 1).choose_spec
  map_mul' x y := by
    rw [← map_mul (f := v.normalized.restrict), v.normalized.restrict_inj, normalized_inj,
      ← restrict_inj]
    simp [restrict_def, (restrict₀_surjective _ x).choose_spec,
      (restrict₀_surjective _ y).choose_spec, (restrict₀_surjective _ (x * y)).choose_spec]

@[simp]
lemma normalizedValueGroupHom_restrict (x : K) :
    v.normalizedValueGroupHom (v.restrict x) = v.normalized.restrict x := by
  simp only [normalizedValueGroupHom, MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk]
  erw [← (embedding_strictMono (f := ofClass v.normalized)).injective.eq_iff]
  rw [restrict_def]
  erw [embedding_restrict₀, toMonoidWithZeroHom_coe_eq_coe]
  rw [restrict_def]
  erw [embedding_restrict₀]
  erw [toMonoidWithZeroHom_coe_eq_coe, normalized_inj, ← restrict₀_inj]
  erw [(restrict₀_surjective (ofClass v) (v.restrict x)).choose_spec]
  rw [restrict_def]
  sorry

-- TODO: reprove using normalizedValueGroupHom_restrict (should be easier)
@[simp]
lemma normalizedValueGroupHom_generator' :
    v.normalizedValueGroupHom hv.generator' = v.normalized_isRankOneDiscrete.generator' := by
  set g := (restrict₀_surjective (ofClass v) hv.generator').choose with hg_def
  have hg : (restrict₀ (ofClass v)) g = ↑(generator' v) :=
    (restrict₀_surjective (ofClass v) hv.generator').choose_spec
  simp only [normalizedValueGroupHom, MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk, ← hg_def]
  erw [← (embedding_strictMono (f := ofClass v.normalized)).injective.eq_iff]
  erw [← (embedding_strictMono (f := ofClass v)).injective.eq_iff,
    embedding_restrict₀, toMonoidWithZeroHom_coe_eq_coe] at hg
  erw [embedding_generator']
  rw [restrict_def]
  erw [embedding_restrict₀, toMonoidWithZeroHom_coe_eq_coe]
  obtain ⟨π, hπ⟩ := v.normalized.exists_isUniformizer_of_isCyclic_of_nontrivial
  rw [← hπ.val, normalized_inj, hg, v.normalized_isEquiv.isUniformizer_iff.mpr hπ]
  erw [embedding_generator']

end Field

section IsEquiv

variable {K Γ : Type*} [LinearOrderedCommGroupWithZero Γ] [Field K] {v w : Valuation K Γ}
  [hv : IsRankOneDiscrete v] [hw : IsRankOneDiscrete w] {e : NNReal} (he : 1 < e)

lemma IsRankOneDiscrete.rankOne_hom_eq_normalized :
   (hv.rankOne v he).hom =
      (IsRankOneDiscrete.rankOne v.normalized he).hom.comp v.normalizedValueGroupHom := by
  ext x
  obtain ⟨k, hk⟩ : ∃ k : ℤ, x = hv.generator' ^ k := sorry
  -- simp only [rankOne_hom_eq, hk, MonoidHom.coe_comp, MonoidHom.coe_mk, ZeroHom.toFun_eq_coe,
  --   toZeroHom_coe, coe_comp,  OneHom.coe_mk, Function.comp_apply,
  --   coeMonoidHom_apply, coe_zpow, map_zpow₀, valueGroup₀_equiv_withZeroMulInt_apply, map'_coe,
  --   NNReal.coe_zpow, normalizedValueGroupHom_generator']
  congr
  sorry
  -- nth_rw 2 [← inv_inv (generator' v), ← inv_inv (generator' v.normalized),
  --   ← zpow_neg_one]
  -- conv_rhs => rw [← zpow_neg_one (generator' v.normalized)⁻¹]
  -- rw [mulintEquivOfZPowersEqTop_symm_apply_zpow, mulintEquivOfZPowersEqTop_symm_apply_zpow]
  --TODO: fix name in Mathlib

lemma foo (x : K) : (IsRankOneDiscrete.valueGroup₀_equiv_withZeroMulInt v.normalized)
      (v.normalized.restrict x) = v.normalized x := sorry



/- lemma IsRankOneDiscrete.rankOne_hom_normalized_eq :
    (IsRankOneDiscrete.rankOne v.normalized he).hom =
      (hv.rankOne v he).hom.comp sorry := by
  ext x

  sorry
 -/
lemma isEquiv_iff :
    v.IsEquiv w ↔
      ∃ (n : ℤ) (d : ℤ), 0 < n ∧ 0 < d ∧ ∀ (r : K), v.normalized r ^ d = w.normalized r ^ n := by
  rw [← isEquiv_iff_of_withZeroMulInt]
  exact ⟨fun h ↦(v.normalized_isEquiv).symm.trans (h.trans w.normalized_isEquiv),
    fun h ↦ (v.normalized_isEquiv).trans (h.trans (w.normalized_isEquiv).symm)⟩

end IsEquiv

/- noncomputable def IsRankOneDiscrete.valueGroup₀_orderMonoidIso_withZeroMulInt :
    (ValueGroup₀ v) ≃*o ℤᵐ⁰ :=
  ⟨valueGroup₀_equiv_withZeroMulInt v, (valueGroup₀_equiv_withZeroMulInt_strictMono v).le_iff_le⟩ -/

end Valuation
