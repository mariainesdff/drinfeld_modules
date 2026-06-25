import Mathlib.RingTheory.Valuation.Discrete.Basic

open WithZero

variable {F Γ Γ' : Type*} [Ring F] [LinearOrderedCommGroupWithZero Γ]
  [LinearOrderedCommGroupWithZero Γ']

noncomputable section

open MonoidWithZeroHom Valuation

variable {v : Valuation F Γ} {v' : Valuation F Γ'}

-- X : Are we supposed to use `(ofClass w)` or `w.toMonoidWithZeroHom`?

-- Wait for #26872 API
def Valuation.IsEquiv.valueGroup_monoidHom {v : Valuation F Γ} {w : Valuation F Γ'}
    (h : v.IsEquiv w) : valueGroup v.toMonoidWithZeroHom →* valueGroup w.toMonoidWithZeroHom where
  toFun x := by
    sorry
  map_one' := sorry
  map_mul' := sorry

/-- The order preserving isomorphism between the `valueGroup`s of two equivalent valuations. -/
def Valuation.IsEquiv.valueGroup_mulEquiv {v : Valuation F Γ} {w : Valuation F Γ'}
    (h : v.IsEquiv w) : valueGroup v.toMonoidWithZeroHom ≃* valueGroup w.toMonoidWithZeroHom := by
  refine MulEquiv.ofBijective h.valueGroup_monoidHom ?_
  sorry

theorem Valuation.isRankOneDiscrete_of_isEquiv {v : Valuation F Γ} {w : Valuation F Γ'}
    (h : v.IsEquiv w) (hv : IsRankOneDiscrete v) : IsRankOneDiscrete w := by
  have : w.IsNontrivial := (IsEquiv.isNontrivial_iff h).mp (by infer_instance)
  have : IsCyclic (valueGroup (ofClass w)) := by
    sorry
    -- rw [← MulEquiv.isCyclic h.valueGroup_mulEquiv]
    -- exact IsRankOneDiscrete.instIsCyclicSubtypeUnitsMemSubgroupValueGroup v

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
