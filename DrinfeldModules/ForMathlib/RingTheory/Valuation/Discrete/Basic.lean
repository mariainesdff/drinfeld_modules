import Mathlib.RingTheory.Valuation.Discrete.Basic

open WithZero

variable {F Γ Γ' : Type*} [Ring F] [LinearOrderedCommGroupWithZero Γ]
  [LinearOrderedCommGroupWithZero Γ']

noncomputable section

open MonoidWithZeroHom Valuation

variable {v : Valuation F Γ} {v' : Valuation F Γ'}

-- Wait for #26872 API
def Valuation.IsEquiv.valueGroup_monoidHom {v : Valuation F Γ} {w : Valuation F Γ'}
    (h : v.IsEquiv w) : valueGroup v →* valueGroup w where
  toFun x := by
    sorry
  map_one' := sorry
  map_mul' := sorry

/-- The order preserving isomorphism between the `valueGroup`s of two equivalent valuations. -/
def Valuation.IsEquiv.valueGroup_mulEquiv {v : Valuation F Γ} {w : Valuation F Γ'}
    (h : v.IsEquiv w) : valueGroup v ≃* valueGroup w := by
  refine MulEquiv.ofBijective h.valueGroup_monoidHom ?_
  sorry

theorem Valuation.isRankOneDiscrete_of_isEquiv {v : Valuation F Γ} {w : Valuation F Γ'}
    (h : v.IsEquiv w) (hv : IsRankOneDiscrete v) : IsRankOneDiscrete w := by
  have : w.IsNontrivial := (IsEquiv.isNontrivial_iff h).mp (by infer_instance)
  have : IsCyclic (valueGroup w) := by
    rw [← MulEquiv.isCyclic h.valueGroup_mulEquiv]
    exact IsRankOneDiscrete.instIsCyclicSubtypeUnitsMemSubgroupValueGroup v
  exact Valuation.IsRankOneDiscrete.mk' w

theorem Valuation.IsEquiv.isRankOneDiscrete_iff {R Γ₀ Γ'₀ : Type*} [Ring R]
    [LinearOrderedCommGroupWithZero Γ₀] [LinearOrderedCommGroupWithZero Γ'₀] {v : Valuation R Γ₀}
    {v' : Valuation R Γ'₀} (h : v.IsEquiv v') :
    v.IsRankOneDiscrete ↔ v'.IsRankOneDiscrete :=
  ⟨fun hv ↦ isRankOneDiscrete_of_isEquiv h hv, fun hv ↦ isRankOneDiscrete_of_isEquiv h.symm hv⟩
