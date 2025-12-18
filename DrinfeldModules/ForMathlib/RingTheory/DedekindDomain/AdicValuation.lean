import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.Valuation.Discrete.Basic

set_option autoImplicit false -- DO NOT DELETE BEFORE PRing

universe u

namespace IsDedekindDomain.HeightOneSpectrum

open WithZero

variable {R : Type*} [CommRing R]
    [IsDedekindDomain R] (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    (v : HeightOneSpectrum R)

-- TODO: use exp in valuation_exists_uniformizer

-- TODO: PR (I PRed nontrivial instead (See : #33060))
instance isRankOneDiscrete_valuation : (valuation K v).IsRankOneDiscrete where
  exists_generator_lt_one' := by
    have h : IsUnit (exp (-1 : ℤ)) := by exact normalize_eq_one.mp rfl
    refine ⟨h.unit, ?_, compareOfLessAndEq_eq_lt.mp rfl⟩
    ext x
    rw [Subgroup.mem_zpowers_iff, ← SetLike.mem_coe, ← Units.val_injective.mem_set_image,
      MonoidWithZeroHom.valueGroup_eq_range]
    simp only [Set.mem_diff, Set.mem_range, Set.mem_singleton_iff, Units.ne_zero,
      not_false_eq_true, and_true]
    obtain ⟨π, hpi⟩ := IsDedekindDomain.HeightOneSpectrum.valuation_exists_uniformizer K v
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨π^k, by
      simp [← hk, hpi, ← coe_zpow, exp, ← ofAdd_zsmul]⟩, fun ⟨y, hy⟩ ↦
        ⟨- log (valuation K v y), by ext; simp [← hy, exp_log (hy ▸ Units.ne_zero x)]⟩⟩

end IsDedekindDomain.HeightOneSpectrum
