import Mathlib.RingTheory.Valuation.Discrete.Basic

open WithZero

variable {F Γ Γ' : Type*} [Ring F] [LinearOrderedCommGroupWithZero Γ]
  [LinearOrderedCommGroupWithZero Γ']

noncomputable section

open MonoidWithZeroHom Valuation

variable {v : Valuation F Γ} {w : Valuation F Γ'}

theorem MonoidWithZeroHom.exists_mk {A B : Type*} [MonoidWithZero A] [CommGroupWithZero B]
    (f : A →*₀ B) (x : valueGroup f) : ∃ r s hr hs, x = valueGroup.mk f r s hr hs := by
  have hx := x.2
  rw [mem_valueGroup_iff_of_comm'] at hx
  obtain ⟨r, hr, s, hs, hrs⟩ := hx
  refine ⟨r, s, hr, hs,  by
    simp only [valueGroup.mk]
    ext
    simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0]
    simp [← hrs, mul_comm, mul_assoc, CommGroupWithZero.mul_inv_cancel (f r) hr]⟩

theorem MonoidWithZeroHom.mem_valueGroup_iff_exists_mk_of_comm {A B : Type*}
    [MonoidWithZero A] [CommGroupWithZero B] (f : A →*₀ B) {y : Bˣ} :
    y ∈ valueGroup f ↔ ∃ r s hr hs, y = valueGroup.mk f r s hr hs := by
  refine ⟨fun hy ↦ ?_, fun ⟨r, s, hr, hs, hy⟩ ↦ by aesop⟩
  obtain ⟨r, s, hr, hs, h⟩ := exists_mk f ⟨y, hy⟩
  exact ⟨r, s, hr, hs, Subtype.ext_iff.mp h⟩
namespace Valuation.IsEquiv

theorem orderMonoidIso_restrict (h : v.IsEquiv w) {x : F} :
    h.orderMonoidIso (v.restrict x) = w.restrict x := by simp

/-- An equivalence of valuations `v.IsEquiv w` induces the following map from `ValueGroup₀ v` to
`ValueGroup₀ w`: given `x : ValueGroup₀ v` and nonzero `a b : R` such that `(v a) * x = (v b)`,
`valueGroup₀Fun x` is defined as `(w b) * (w a)⁻¹`. -/
noncomputable def valueGroupFun (h : v.IsEquiv w) (x : valueGroup (.ofClass v)) :
    valueGroup (.ofClass w) :=
  haveI c := ((mem_valueGroup_iff_exists_mk_of_comm (ofClass v)).mp x.2)
  valueGroup.mk (.ofClass w) c.choose c.choose_spec.choose
    (h.eq_zero.ne.mp c.choose_spec.choose_spec.1) (h.eq_zero.ne.mp c.choose_spec.choose_spec.2.1)

theorem valueGroupFun_spec (h : v.IsEquiv w) {r s : F} (hr : v r ≠ 0) (hs : v s ≠ 0) :
    valueGroupFun h (valueGroup.mk (.ofClass v) r s hr hs) =
      valueGroup.mk (.ofClass w) r s (h.eq_zero.ne.mp hr) (h.eq_zero.ne.mp hs) := by
  rw [valueGroupFun]
  generalize_proofs _ _ _ H _
  have c_spec := H.choose_spec.2.2
  simp only [SetLike.coe_eq_coe, valueGroup.mk_inj, MonoidWithZeroHom.coe_ofClass, ne_eq,
    exists_prop, exists_and_left] at c_spec ⊢
  rwa [← h.eq_iff, eq_comm]

lemma valueGroupFun_eq (h : v.IsEquiv w) (x : valueGroup (.ofClass v)) :
    h.valueGroupFun x = h.valueGroup₀Fun x := by
  obtain ⟨r, hr, s, hs, hx⟩ := ((mem_valueGroup_iff_exists_mk_of_comm (ofClass v)).mp x.2)
  simp only [SetLike.coe_eq_coe] at hx
  rw [hx, valueGroupFun_spec, valueGroup₀Fun_spec]

/-- The order preserving isomorphism between the `valueGroup`s of two equivalent valuations. -/
def orderMonoidIso' {v : Valuation F Γ} {w : Valuation F Γ'}
    (h : v.IsEquiv w) : valueGroup (ofClass v) ≃*o valueGroup (ofClass w) where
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

open Valuation.IsEquiv

theorem Valuation.isRankOneDiscrete_of_isEquiv {v : Valuation F Γ} {w : Valuation F Γ'}
    (h : v.IsEquiv w) (hv : IsRankOneDiscrete v) : IsRankOneDiscrete w := by
  have : w.IsNontrivial := (IsEquiv.isNontrivial_iff h).mp (by infer_instance)
  have : IsCyclic (valueGroup (ofClass w)) := by
    rw [← MulEquiv.isCyclic h.orderMonoidIso'.toMulEquiv]
    infer_instance
  exact Valuation.IsRankOneDiscrete.mk' w

instance {K Γ₀ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀)
    [IsRankOneDiscrete v] : IsRankOneDiscrete v.valuationSubring.valuation :=
  Valuation.isRankOneDiscrete_of_isEquiv v.isEquiv_valuation_valuationSubring ‹_›

theorem Valuation.IsEquiv.isRankOneDiscrete_iff {R Γ₀ Γ'₀ : Type*} [Ring R]
    [LinearOrderedCommGroupWithZero Γ₀] [LinearOrderedCommGroupWithZero Γ'₀] {v : Valuation R Γ₀}
    {v' : Valuation R Γ'₀} (h : v.IsEquiv v') :
    v.IsRankOneDiscrete ↔ v'.IsRankOneDiscrete :=
  ⟨fun hv ↦ isRankOneDiscrete_of_isEquiv h hv, fun hv ↦ isRankOneDiscrete_of_isEquiv h.symm hv⟩

theorem exists_zpow_Uniformizer {K Γ₀ : Type*} [Field K]
    [LinearOrderedCommGroupWithZero Γ₀] {v : Valuation K Γ₀} [IsRankOneDiscrete v]
    {r : K} (hr : r ≠ 0) (x : Uniformizer v) :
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
