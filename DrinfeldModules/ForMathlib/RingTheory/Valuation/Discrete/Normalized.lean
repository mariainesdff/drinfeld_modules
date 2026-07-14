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

open  MonoidWithZeroHom.ValueGroup₀

-- TODO: move.
lemma ofClass_apply {F α β : Type*} [MulZeroOneClass α] [MulZeroOneClass β] [FunLike F α β]
    [MonoidWithZeroHomClass F α β] (f : F) (a : α) :
    (MonoidWithZeroHom.ofClass f : α → β) a = f a := rfl

/-- `exp(-1) ∈ Set.range v.normalized` for any `IsRankOneDiscrete` valuation `v` on a field. -/
lemma normalized_exp_neg_one_mem_range (π : v.Uniformizer) :
    WithZero.exp (-1 : ℤ) ∈ Set.range v.normalized := by
  obtain ⟨u, hu⟩ := IsRankOneDiscrete.exists_generator_lt_one v
  simp only [Int.reduceNeg, exp_neg, Set.mem_range]
  use π.val
  have hπ := π.2
  rw [IsUniformizer, ← embedding_generator', ← embedding_restrict,
    embedding_strictMono.injective.eq_iff] at hπ
  simp only [normalized, map_apply, hπ, ofClass_apply, valueGroup₀_equiv_withZeroMulInt_apply,
    map'_coe, MonoidHom.coe_coe]
  rw [exp, ← intEquivOfZPowersEqTop_symm_self (g := (generator' v)⁻¹ )
    (by simp [Subgroup.zpowers_inv, generator'_zpowers_eq_top v])]
  simp [_root_.map_inv]

end Ring

section CommRing

variable {R : Type*} [CommRing R] (v : Valuation R Γ₀) [hv : v.IsRankOneDiscrete]

/-- A rank-one discrete valuation into `ℤᵐ⁰` attaining `exp (-1)` is its own normalization. -/
theorem normalized_eq_self {v : Valuation R ℤᵐ⁰} [IsDomain R] [v.IsRankOneDiscrete]
    (h : WithZero.exp (-1 : ℤ) ∈ Set.range v) : v.normalized = v := by
  have := generator_eq_exp_neg_one_of_mem_range h
  obtain ⟨x, hx⟩ := h
  let π : v.Uniformizer := {
    val := by
      refine ⟨x, ?_⟩
      simp only [mem_integer_iff, hx, ← exp_zero]
      exact right_eq_inf.mp rfl
    valuation_gt_one := by
      simp [IsUniformizer, hx, this]}
  exact IsRankOneDiscrete.eq_of_isEquiv_of_mem_range
    v.normalized_isEquiv.symm (v.normalized_exp_neg_one_mem_range π) ⟨x, hx⟩

lemma normalized_normalized [IsDomain R] (π : v.Uniformizer) :
    v.normalized.normalized = v.normalized :=
  normalized_eq_self (v.normalized_exp_neg_one_mem_range π)

end CommRing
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

/-- The normalization of a rank-one discrete valuation is an invariant of its equivalence
class. -/
theorem IsEquiv.normalized_eq {Γ'₀ : Type*} [LinearOrderedCommGroupWithZero Γ'₀]
    {v : Valuation K Γ₀} {w : Valuation K Γ'₀} [v.IsRankOneDiscrete] [w.IsRankOneDiscrete]
    (h : v.IsEquiv w) : v.normalized = w.normalized := by
  obtain ⟨x, hx⟩ := exists_isUniformizer_of_isCyclic_of_nontrivial v
  obtain ⟨y, hy⟩ := exists_isUniformizer_of_isCyclic_of_nontrivial w
  exact IsRankOneDiscrete.eq_of_isEquiv_of_mem_range
    (v.normalized_isEquiv.symm.trans (h.trans w.normalized_isEquiv))
    (v.normalized_exp_neg_one_mem_range ⟨x, hx⟩) (w.normalized_exp_neg_one_mem_range ⟨y, hy⟩)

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
  simp only [normalizedValueGroupHom, MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk,
    restrict_inj, normalized_inj]
  rw [← ofClass_apply, ← embedding_restrict₀ (f := ofClass v),
    (restrict₀_surjective (ofClass v) _).choose_spec, embedding_restrict]

@[simp]
lemma normalizedValueGroupHom_generator :
    v.normalizedValueGroupHom hv.generator' = v.normalized_isRankOneDiscrete.generator' := by
  set g := (restrict₀_surjective (ofClass v) hv.generator').choose with hg_def
  have hg : (restrict₀ (ofClass v)) g = ↑(generator' v) :=
    (restrict₀_surjective (ofClass v) hv.generator').choose_spec
  rw [← hg, ← restrict_def, normalizedValueGroupHom_restrict,
    ← (embedding_strictMono (f := ofClass v.normalized)).injective.eq_iff,
    embedding_generator', embedding_restrict]
  obtain ⟨π, hπ⟩ := v.normalized.exists_isUniformizer_of_isCyclic_of_nontrivial
  rw [← (embedding_strictMono (f := ofClass v)).injective.eq_iff,
    embedding_restrict₀, ofClass_apply] at hg
  rw [← hπ.val, normalized_inj, v.normalized_isEquiv.isUniformizer_iff.mpr hπ, hg,
    embedding_generator']

end Field

section IsEquiv

variable {K Γ : Type*} [LinearOrderedCommGroupWithZero Γ] [Field K] {v w : Valuation K Γ}
  [hv : IsRankOneDiscrete v] [hw : IsRankOneDiscrete w] {e : NNReal} (he : 1 < e)

lemma IsRankOneDiscrete.rankOne_hom_eq_normalized :
   (hv.rankOne v he).hom =
      (IsRankOneDiscrete.rankOne v.normalized he).hom.comp v.normalizedValueGroupHom := by
  ext x
  obtain ⟨k, rfl⟩ : ∃ k : ℤ, x = hv.generator' ^ k := by
    have hx := Subgroup.mem_top x
    rw [← hv.generator'_zpowers_eq_top, Subgroup.mem_zpowers_iff] at hx
    obtain ⟨k, hk⟩ := hx
    exact ⟨k, by rw [hk]⟩
  simp only [rankOne_hom_eq, MonoidHom.coe_comp, MonoidHom.coe_mk, ZeroHom.toFun_eq_coe,
    toZeroHom_coe, coe_comp, MonoidWithZeroHom.coe_ofClass, OneHom.coe_mk, Function.comp_apply,
    coeMonoidHom_apply, coe_zpow, map_zpow₀, valueGroup₀_equiv_withZeroMulInt_apply, map'_coe,
    MonoidHom.coe_coe, NNReal.coe_zpow, normalizedValueGroupHom_generator]
  congr
  nth_rw 2 [← inv_inv (generator' v), ← inv_inv (generator' v.normalized),
     ← zpow_neg_one]
  conv_rhs => rw [← zpow_neg_one (generator' v.normalized)⁻¹]
  rw [mulintEquivOfZPowersEqTop_symm_apply_zpow, mulintEquivOfZPowersEqTop_symm_apply_zpow]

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
