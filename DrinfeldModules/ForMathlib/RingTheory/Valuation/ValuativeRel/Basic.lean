/-
Copyright (c) 2026 María Inés de Frutos-Fernández, Xavier Généreux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: María Inés de Frutos-Fernández, Xavier Généreux
-/
import DrinfeldModules.ForMathlib.RingTheory.Valuation.Discrete.Basic
import DrinfeldModules.ForMathlib.RingTheory.Valuation.Discrete.Normalized
import Mathlib.RingTheory.Valuation.DiscreteValuativeRel

/-! # Discrete `ValuativeRel`s. -/

variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]

namespace Valuation

theorem Compatible.ofIsEquiv {S : Type*} [CommRing S] (v : Valuation S Γ)
    [ValuativeRel S] (h : v.IsEquiv (ValuativeRel.valuation S)) :
    Compatible v  := by
  constructor
  intro x y
  specialize h x y
  rw [← h.symm]
  simp [ValuativeRel.valuation]

theorem compatible_iff_isEquiv {S : Type*} [CommRing S] (v : Valuation S Γ)
    [wr : ValuativeRel S] :
    Compatible v ↔ v.IsEquiv wr.valuation := by
  constructor
  · intro h x y
    simp_rw [← Valuation.Compatible.vle_iff_le]
  · intro h
    exact Valuation.Compatible.ofIsEquiv v h

end Valuation


namespace ValuativeRel

open Valuation

variable {F Γ : Type*} [CommRing F] [LinearOrderedCommGroupWithZero Γ]
  (w : Valuation F Γ)

lemma isEquiv_ofValuation :
    w.IsEquiv (ValuativeRel.ofValuation w).valuation := by
  let := ValuativeRel.ofValuation w
  have : w.Compatible := Compatible.ofValuation w
  exact ValuativeRel.isEquiv w (ValuativeRel.ofValuation w).valuation

instance [hw : w.IsRankOneDiscrete] : (ValuativeRel.ofValuation w).valuation.IsRankOneDiscrete :=
  isRankOneDiscrete_of_isEquiv (ValuativeRel.isEquiv_ofValuation w) hw

instance instIsRankLeOneOfIsRankOneDiscrete [w.IsRankOneDiscrete] :
    (ValuativeRel.ofValuation w).IsRankLeOne F := by
  let h : (ofValuation w).valuation.RankOne:= Valuation.IsRankOneDiscrete.rankOne _ one_lt_two
  exact @ValuativeRel.isRankLeOne_of_rankOne (h := h)

instance instIsDiscreteOfIsRankOneDiscrete [w.IsRankOneDiscrete] :
    (ValuativeRel.ofValuation w).IsDiscrete F := by
  let wr := ofValuation w
  let hw : wr.valuation.normalized.IsEquiv wr.valuation := (Valuation.normalized_isEquiv _).symm
  rw [← compatible_iff_isEquiv] at hw
  exact ValuativeRel.IsDiscrete.of_compatible_withZeroMulInt wr.valuation.normalized

instance (Fq : Type*) [Field Fq] [Algebra Fq F] [IsTrivialOn Fq w] :
    IsTrivialOn Fq (ValuativeRel.ofValuation w).valuation :=
  (ValuativeRel.isEquiv_ofValuation w).isTrivialOn inferInstance

open WithZero MonoidWithZeroHom ValueGroup₀

lemma _root_.Valuation.nonempty_valueGroup₀_orderIso_withZeroMulInt_iff {Γ R : Type*}
    [LinearOrderedCommGroupWithZero Γ] [Ring R] (v : Valuation R Γ) :
    Nonempty (ValueGroup₀ (ofClass v) ≃*o ℤᵐ⁰) ↔ IsRankOneDiscrete v := by
  refine ⟨fun ⟨f⟩ ↦ ?_, fun hv ↦ ⟨(hv.valueGroup₀_equiv_withZeroMulInt v).toMulEquiv,
      (hv.valueGroup₀_equiv_withZeroMulInt_strictMono v).le_iff_le⟩⟩
  have hf : IsUnit (f.symm (WithZero.exp (-1))) := by simp
  constructor
  -- use Units.map ValueGroup₀.embedding.toMonoidHom hf.unit
  refine ⟨Units.map ValueGroup₀.embedding.toMonoidHom hf.unit, ?_, ?_⟩
  · ext γ
    refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun h ↦ ?_⟩
    · wlog hk0 : 0 ≤ k
      · rw [← Subgroup.inv_mem_iff]
        exact this _ ⟨f⟩ f hf γ⁻¹ ⟨-k, (by simp [← hk])⟩ (-k) (by simp [← hk]) (by linarith)
      have h0 : f.symm (WithZero.exp (-1)) ≠ 0 := by simp
      obtain ⟨r, s, hr0, hs0, hrs⟩ :=
        Or.resolve_left (ValueGroup₀.zero_or_exists_mk (ofClass v) (f.symm (WithZero.exp (-1)))) h0
      rw [mem_valueGroup_iff_of_comm]
      refine ⟨r ^ k.natAbs, by simp [hr0, map_pow, -Valuation.coe_ofClass,
        -MonoidWithZeroHom.coe_ofClass], s ^ k.natAbs, ?_⟩
      simp only [← hk, Units.val_zpow_eq_zpow_val, Units.coe_map, IsUnit.unit_spec,
        ← Int.reduceNeg, hrs, map_pow, ← zpow_natCast, Nat.cast_natAbs,
        abs_eq_self.mpr hk0, Int.cast_eq, MonoidHom.coe_mk, ZeroHom.toFun_eq_coe, toZeroHom_coe,
        OneHom.coe_mk, ← mul_zpow]
      rw [← ValueGroup₀.embedding_restrict₀ r, ← ValueGroup₀.embedding_restrict₀ s,
        valueGroup.mk, ← map_mul]
      simp [restrict₀, MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk, hr0, ↓reduceDIte, hs0,
         ← WithZero.coe_mul, -Valuation.coe_ofClass,
        -MonoidWithZeroHom.coe_ofClass]
    · obtain ⟨a, ha, b, hb, hab⟩ := (mem_valueGroup_iff_of_comm' (ofClass v)).mp h
      set g := f ((restrict₀ (ofClass v) b)⁻¹ * (restrict₀ (ofClass v) a))
      use Multiplicative.toAdd (g.unzero (by
        simp [g, ha, hb, -Valuation.coe_ofClass, -MonoidWithZeroHom.coe_ofClass])) --use log
      ext
      simp only [Units.val_zpow_eq_zpow_val, Units.coe_map,
        IsUnit.unit_spec, MonoidHom.coe_mk, ZeroHom.toFun_eq_coe, toZeroHom_coe, OneHom.coe_mk]
      rw [← mul_right_inj' ha, hab]
      nth_rw 1 [← embedding_restrict₀ a]
      conv_rhs => rw [← embedding_restrict₀ b]
      simp only [← map_zpow₀, ← map_mul ValueGroup₀.embedding]
      rw [← WithZero.exp_zsmul, WithZero.exp]
      simp [← mul_assoc, g, mul_inv_cancel₀ (a := restrict₀ (ofClass v) a)
        (by simp [ha,-Valuation.coe_ofClass, -MonoidWithZeroHom.coe_ofClass])]
  · simp only [ ← Units.val_lt_val, Units.coe_map,IsUnit.unit_spec, MonoidHom.coe_mk,
      ZeroHom.toFun_eq_coe, toZeroHom_coe, OneHom.coe_mk, Units.val_one]
    rw [← map_one (ValueGroup₀.embedding (f := ofClass v)),
      ValueGroup₀.embedding_strictMono.lt_iff_lt]
    refine (OrderMonoidIso.symm_apply_lt f).mpr ?_
    rw [map_one, ← WithZero.exp_zero]
    exact compareOfLessAndEq_eq_lt.mp rfl

instance valuation_isRankOneDiscrete (wr : ValuativeRel F) [hd : wr.IsDiscrete]
    [ht : wr.IsNontrivial] [hr : wr.IsRankLeOne] :
    IsRankOneDiscrete wr.valuation := by
  rw [← Valuation.nonempty_valueGroup₀_orderIso_withZeroMulInt_iff]
  have : Nonempty (ValueGroupWithZero F ≃*o WithZero (Multiplicative ℤ)) := by
    rw [ValuativeRel.nonempty_orderIso_withZeroMul_int_iff] --TODO: fix name in Mathlib
    exact ⟨hd, ht, inferInstance⟩
  exact ⟨(ValueGroupWithZero.orderMonoidIso (valuation F)).symm.trans this.some⟩

lemma valuation_isRankOneDiscrete_iff (wr : ValuativeRel F) :
    wr.IsDiscrete ∧ wr.IsNontrivial ∧ wr.IsRankLeOne ↔ IsRankOneDiscrete wr.valuation := by
  refine ⟨fun ⟨hd, ht, hr⟩ ↦ valuation_isRankOneDiscrete wr, fun h ↦ ⟨?_, ?_, ?_⟩⟩
  · let hw : wr.valuation.normalized.IsEquiv wr.valuation := (Valuation.normalized_isEquiv _).symm
    rw [← compatible_iff_isEquiv] at hw
    exact ValuativeRel.IsDiscrete.of_compatible_withZeroMulInt wr.valuation.normalized
  · rw [ValuativeRel.isNontrivial_iff_isNontrivial wr.valuation]
    exact IsRankOneDiscrete.instIsNontrivial (valuation F)
  · /- convert instIsRankLeOneOfIsRankOneDiscrete wr.valuation
    rw [ofValuation]
    sorry -/
    let h : wr.valuation.RankOne:= Valuation.IsRankOneDiscrete.rankOne _ one_lt_two
    exact @ValuativeRel.isRankLeOne_of_rankOne (h := h)

end ValuativeRel
