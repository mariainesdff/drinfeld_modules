import Mathlib.NumberTheory.FunctionField
import Mathlib.RingTheory.Valuation.Discrete.Basic
import DrinfeldModules.ForMathlib.RingTheory.Valuation.Basic

set_option autoImplicit false -- DO NOT DELETE BEFORE PRing

universe u

noncomputable section

namespace FunctionField

open WithZero

variable {K : Type*} [Field K] {x y : RatFunc K} [DecidableEq (RatFunc K)]

open IsDedekindDomain.HeightOneSpectrum Multiplicative Polynomial Valuation

-- I have PRed this instead: (See : #33060)

instance : IsNontrivial (inftyValuation K) := ⟨RatFunc.X, by simp⟩

-- #synth IsRankOneDiscrete (FunctionField.inftyValuation K)

instance : IsRankOneDiscrete (FunctionField.inftyValuation K) where
  exists_generator_lt_one' := by
    have h : IsUnit (exp (-1 : ℤ)) := normalize_eq_one.mp rfl
    refine ⟨h.unit, ?_, compareOfLessAndEq_eq_lt.mp rfl⟩
    ext x
    rw [Subgroup.mem_zpowers_iff, ← SetLike.mem_coe, ← Units.val_injective.mem_set_image,
      MonoidWithZeroHom.valueGroup_eq_range]
    simp only [Set.mem_diff, Set.mem_range, Set.mem_singleton_iff, Units.ne_zero,
      not_false_eq_true, and_true]
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨RatFunc.X^(-k), by simp [← hk]⟩, fun ⟨y, hy⟩ ↦
      ⟨- (log ((FunctionField.inftyValuation K) y)),
        by ext; simp [← hy, exp_log (hy ▸ Units.ne_zero x)]⟩⟩

end FunctionField
