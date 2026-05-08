import Mathlib.RingTheory.Valuation.Discrete.RankOne

namespace Valuation

section map

variable {R Γ₀ Γ'₀ : Type*} [Ring R] [LinearOrderedCommMonoidWithZero Γ₀]
  [LinearOrderedCommMonoidWithZero Γ'₀] {f : Γ₀ →*₀ Γ'₀} (hf : StrictMono ⇑f) (v : Valuation R Γ₀)

lemma IsEquiv.map_self : v.IsEquiv (v.map f hf.monotone) :=
  fun a b ↦ by aesop (add norm StrictMono.le_iff_le)

end map

open WithZero Function

variable {R Γ₀ : Type*} [Ring R] [LinearOrderedCommGroupWithZero Γ₀]
  (v : Valuation R Γ₀) [hv : v.IsRankOneDiscrete]

open Valuation Valuation.IsRankOneDiscrete MonoidWithZeroHom
/-- The surjective valuation onto `ℤᵐ⁰` which is equivalent to a given discrete valuation. -/
noncomputable def normalized : Valuation R ℤᵐ⁰ :=
  v.restrict.map (hv.valueGroup₀_equiv_withZeroMulInt v).toMonoidWithZeroHom
    (valueGroup₀_equiv_withZeroMulInt_strictMono v).monotone

protected theorem IsEquiv.normalized : v.IsEquiv v.normalized :=
  IsEquiv.trans v.isEquiv_restrict (IsEquiv.map_self
    (valueGroup₀_equiv_withZeroMulInt_strictMono v) v.restrict)

instance : v.normalized.IsNontrivial := by
  rw [← (IsEquiv.normalized _).isNontrivial_iff]
  infer_instance



/- noncomputable def IsRankOneDiscrete.valueGroup₀_orderMonoidIso_withZeroMulInt :
    (ValueGroup₀ v) ≃*o ℤᵐ⁰ :=
  ⟨valueGroup₀_equiv_withZeroMulInt v, (valueGroup₀_equiv_withZeroMulInt_strictMono v).le_iff_le⟩ -/
