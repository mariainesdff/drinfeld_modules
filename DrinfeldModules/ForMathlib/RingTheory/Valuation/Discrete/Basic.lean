import DrinfeldModules.ForMathlib.RingTheory.Valuation.Basic
import Mathlib.RingTheory.Valuation.Discrete.Basic

open WithZero

variable {F Γ Γ' : Type*} [Ring F] [LinearOrderedCommGroupWithZero Γ]
  [LinearOrderedCommGroupWithZero Γ']

noncomputable section

open MonoidWithZeroHom Valuation

variable {v : Valuation F Γ} {v' : Valuation F Γ'}

-- TODO: generalize these two lemmas in Mathlib (DivisionRing is not needed)
-- NOTE: renamed here only to avoid namespace clash.
theorem Ring.isNontrivial_of_isEquiv (h : v.IsEquiv v') (hv : v.IsNontrivial) :
    v'.IsNontrivial := by
  obtain ⟨x, hx⟩ := hv
  use x
  simpa [← Valuation.IsEquiv.eq_one_iff_eq_one h, ← Valuation.IsEquiv.eq_zero h]

theorem Ring.isNontrivial_iff (h : v.IsEquiv v') :
    v.IsNontrivial ↔ v'.IsNontrivial :=
  ⟨fun hv ↦ isNontrivial_of_isEquiv h hv, fun hv ↦ Ring.isNontrivial_of_isEquiv h.symm hv⟩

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

theorem Valuation.IsEquiv.isRankOneDiscrete {v : Valuation F Γ} {w : Valuation F Γ'}
    (h : v.IsEquiv w) (hv : IsRankOneDiscrete v) : IsRankOneDiscrete w := by
  have : w.IsNontrivial := (Ring.isNontrivial_iff h).mp (by infer_instance)
  have : IsCyclic (valueGroup w) := by
    rw [← MulEquiv.isCyclic h.valueGroup_mulEquiv]
    exact IsRankOneDiscrete.instIsCyclicSubtypeUnitsMemSubgroupValueGroup v
  exact Valuation.IsRankOneDiscrete.mk' w
