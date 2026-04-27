/-
Copyright (c) 2026 María Inés de Frutos-Fernández, Xavier Généreux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: María Inés de Frutos-Fernández, Xavier Généreux
-/
import DrinfeldModules.CoeffRing.Defs3
import DrinfeldModules.ForMathlib.FieldTheory.RatFunc.AsPolynomial
import DrinfeldModules.ForMathlib.FieldTheory.RatFunc.Basic
import DrinfeldModules.ForMathlib.NumberTheory.FunctionField.Rosen.PrimeDegreeFinite
--import DrinfeldModules.ForMathlib.NumberTheory.FunctionField.Ostrowski
import DrinfeldModules.ForMathlib.RingTheory.ClassGroup
import DrinfeldModules.ForMathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import DrinfeldModules.ForMathlib.RingTheory.RingHom
import DrinfeldModules.ForMathlib.RingTheory.Valuation.Discrete.Normalized
import DrinfeldModules.ForMathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.NumberTheory.ClassNumber.AdmissibleCardPowDegree
import Mathlib.NumberTheory.ClassNumber.Finite
import Mathlib.NumberTheory.RatFunc.Ostrowski
import Mathlib.RingTheory.Valuation.DiscreteValuativeRel
import Mathlib.RingTheory.Valuation.Discrete.RankOne

universe u

section names

variable {F : Type u} {Γ : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ]

-- Adding this abbrev for now to be able to access `wr`.
abbrev Valuation.IsCompatible {R Γ : Type*} [CommRing R] [LinearOrderedCommMonoidWithZero Γ]
  (v : Valuation R Γ) [wr : ValuativeRel R] := @Valuation.Compatible _ _ _ _ v wr

theorem Valuation.Compatible.ofIsEquiv {S : Type*} [CommRing S] (v : Valuation S Γ)
    [wr : ValuativeRel S] (h : v.IsEquiv (ValuativeRel.valuation S)) :
    IsCompatible v  := by
  constructor
  intro x y
  specialize h x y
  rw [← h.symm]
  simp [ValuativeRel.valuation]

theorem Valuation.isCompatible_iff_isEquiv {S : Type*} [CommRing S] (v : Valuation S Γ)
    [wr : ValuativeRel S] :
    IsCompatible v ↔ v.IsEquiv wr.valuation := by
  constructor
  · intro h x y
    simp_rw [← Valuation.Compatible.vle_iff_le]
  · intro h
    exact Valuation.Compatible.ofIsEquiv v h

end names

namespace ValuativeRel

open Valuation

variable {F : Type u} {Γ : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ]
  (w : Valuation F Γ)

lemma isEquiv_ofValuation :
    w.IsEquiv (ValuativeRel.ofValuation w).valuation := by
  let := ValuativeRel.ofValuation w
  have : w.Compatible := Compatible.ofValuation w
  exact ValuativeRel.isEquiv w (ValuativeRel.ofValuation w).valuation

instance [hw : w.IsRankOneDiscrete] : (ValuativeRel.ofValuation w).valuation.IsRankOneDiscrete :=
  (ValuativeRel.isEquiv_ofValuation w).isRankOneDiscrete hw

instance instIsRankLeOneOfIsRankOneDiscrete [w.IsRankOneDiscrete] :
    (ValuativeRel.ofValuation w).IsRankLeOne F := by
  let h : (ofValuation w).valuation.RankOne:= Valuation.IsRankOneDiscrete.rankOne _ one_lt_two
  exact @ValuativeRel.isRankLeOne_of_rankOne (h := h)

instance instIsDiscreteOfIsRankOneDiscrete [w.IsRankOneDiscrete] :
    (ValuativeRel.ofValuation w).IsDiscrete F := by
  let wr := ofValuation w
  let hw : wr.valuation.normalized.IsEquiv wr.valuation := (IsEquiv.normalized _).symm
  rw [← isCompatible_iff_isEquiv] at hw
  exact ValuativeRel.IsDiscrete.of_compatible_withZeroMulInt wr.valuation.normalized

instance (Fq : Type*) [Field Fq] [Algebra Fq F] [IsTrivialOn Fq w] :
    IsTrivialOn Fq (ValuativeRel.ofValuation w).valuation :=
  (ValuativeRel.isEquiv_ofValuation w).isTrivialOn inferInstance

open WithZero MonoidWithZeroHom ValueGroup₀

lemma _root_.Valuation.nonempty_valueGroup₀_orderIso_withZeroMulInt_iff {Γ R : Type*}
    [LinearOrderedCommGroupWithZero Γ] [Ring R] (v : Valuation R Γ) :
    Nonempty (ValueGroup₀ v ≃*o ℤᵐ⁰) ↔ IsRankOneDiscrete v := by
  refine ⟨fun ⟨f⟩ ↦ ?_, fun hv ↦ ⟨hv.valueGroup₀_equiv_withZeroMulInt v,
      (hv.valueGroup₀_equiv_withZeroMulInt_strictMono v).le_iff_le⟩⟩
  have hf : IsUnit (f.symm (WithZero.exp (-1))) := by simp
  constructor
  use Units.map ValueGroup₀.embedding.toMonoidHom hf.unit
  refine ⟨?_, ?_⟩
  · ext γ
    refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun h ↦ ?_⟩
    · wlog hk0 : 0 ≤ k
      · rw [← Subgroup.inv_mem_iff]
        exact this _ ⟨f⟩ f hf γ⁻¹ ⟨-k, (by simp [← hk])⟩ (-k) (by simp [← hk]) (by linarith)
      have h0 : f.symm (WithZero.exp (-1)) ≠ 0 := by simp
      obtain ⟨r, s, hr0, hs0, hrs⟩ :=
        Or.resolve_left (ValueGroup₀.zero_or_exists_mk v (f.symm (WithZero.exp (-1)))) h0
      rw [mem_valueGroup_iff_of_comm]
      refine ⟨r ^ k.natAbs, by simp [hr0], s ^ k.natAbs, ?_⟩
      simp only [← hk, Units.val_zpow_eq_zpow_val, Units.coe_map, IsUnit.unit_spec,
        ← Int.reduceNeg, hrs, map_pow, ← zpow_natCast, Nat.cast_natAbs,
        abs_eq_self.mpr hk0, Int.cast_eq, MonoidHom.coe_mk, ZeroHom.toFun_eq_coe, toZeroHom_coe,
        OneHom.coe_mk, ← mul_zpow]
      rw [← ValueGroup₀.embedding_restrict₀ r, ← ValueGroup₀.embedding_restrict₀ s,
        valueGroup.mk, ← map_mul]
      simp [restrict₀, MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk, hr0, ↓reduceDIte, hs0,
         ← WithZero.coe_mul]
    · obtain ⟨a, ha, b, hb, hab⟩ := (mem_valueGroup_iff_of_comm' v).mp h
      set g := f ((restrict₀ v b)⁻¹ * (restrict₀ v a))
      use Multiplicative.toAdd (g.unzero (by simp [g, ha, hb])) --use log
      ext
      simp only [Units.val_zpow_eq_zpow_val, Units.coe_map,
        IsUnit.unit_spec, MonoidHom.coe_mk, ZeroHom.toFun_eq_coe, toZeroHom_coe, OneHom.coe_mk]
      rw [← mul_right_inj' ha, hab]
      nth_rw 1 [← embedding_restrict₀ a]
      conv_rhs => rw [← embedding_restrict₀ b]
      simp only [← map_zpow₀, ← map_mul ValueGroup₀.embedding]
      rw [← WithZero.exp_zsmul, WithZero.exp]
      simp [← mul_assoc, g, mul_inv_cancel₀ (a := restrict₀ v a) (by simp [ha])]
  · simp only [ ← Units.val_lt_val, Units.coe_map,IsUnit.unit_spec, MonoidHom.coe_mk,
      ZeroHom.toFun_eq_coe, toZeroHom_coe, OneHom.coe_mk, Units.val_one]
    rw [← map_one (ValueGroup₀.embedding (f := v)), ValueGroup₀.embedding_strictMono.lt_iff_lt]
    refine (OrderMonoidIso.symm_apply_lt f).mpr ?_
    rw [map_one, ← WithZero.exp_zero]
    exact compareOfLessAndEq_eq_lt.mp rfl

lemma valuation_isRankOneDiscrete (wr : ValuativeRel F) [hd : wr.IsDiscrete] [ht : wr.IsNontrivial]
    [hr : wr.IsRankLeOne] :
    IsRankOneDiscrete wr.valuation := by
  rw [← Valuation.nonempty_valueGroup₀_orderIso_withZeroMulInt_iff]
  have : Nonempty (ValueGroupWithZero F ≃*o WithZero (Multiplicative ℤ)) := by
    rw [ValuativeRel.nonempty_orderIso_withZeroMul_int_iff] --TODO: fix name in Mathlib
    exact ⟨hd, ht, inferInstance⟩
  exact ⟨(ValueGroupWithZero.orderMonoidIso (valuation F)).symm.trans this.some⟩

lemma valuation_isRankOneDiscrete_iff (wr : ValuativeRel F) :
    wr.IsDiscrete ∧ wr.IsNontrivial ∧ wr.IsRankLeOne ↔ IsRankOneDiscrete wr.valuation := by
  refine ⟨fun ⟨hd, ht, hr⟩ ↦ valuation_isRankOneDiscrete wr, fun h ↦ ⟨?_, ?_, ?_⟩⟩
  · let hw : wr.valuation.normalized.IsEquiv wr.valuation := (IsEquiv.normalized _).symm
    rw [← isCompatible_iff_isEquiv] at hw
    exact ValuativeRel.IsDiscrete.of_compatible_withZeroMulInt wr.valuation.normalized
  · rw [ValuativeRel.isNontrivial_iff_isNontrivial wr.valuation]
    exact IsRankOneDiscrete.instIsNontrivial (valuation F)
  · /- convert instIsRankLeOneOfIsRankOneDiscrete wr.valuation
    rw [ofValuation]
    sorry -/
    let h : wr.valuation.RankOne:= Valuation.IsRankOneDiscrete.rankOne _ one_lt_two
    exact @ValuativeRel.isRankLeOne_of_rankOne (h := h)

end ValuativeRel

#exit


section Polynomial

open IsDedekindDomain.HeightOneSpectrum Polynomial WithZero RatFunc

variable (Fq : Type*) [Field Fq] (F : Type u) [Field F] [Finite Fq] [DecidableEq (RatFunc Fq)]

lemma RatFunc.denom_eq_one_of_mem_coeffRing (B : Type*) [CommRing B] [Algebra B (RatFunc Fq)]
    (hB : ∀ (x : B), algebraMap _ _ x ∈ coeffRing Fq (inftyValuation Fq)) :
    ∀ (x : B), (algebraMap B (RatFunc Fq) x).denom = 1 := by
  have : Fintype Fq := Fintype.ofFinite Fq
  simp only [coeffRing, Subalgebra.mem_mk, Subsemiring.mem_mk, Submonoid.mem_mk,
    Subsemigroup.mem_mk, Set.mem_setOf_eq] at hB
  revert hB
  contrapose!
  rintro ⟨b, hb1⟩
  have hb0 : ((algebraMap B (RatFunc Fq)) b).denom ≠ 0 :=
    RatFunc.denom_ne_zero ((algebraMap B (RatFunc Fq)) b)
  obtain ⟨p, hp_irred, hp_dvd⟩ :
      ∃ p, Irreducible p ∧ p ∣ ((algebraMap B (RatFunc Fq)) b).denom := by
    apply WfDvdMonoid.exists_irreducible_factor _ hb0
    rwa [(RatFunc.monic_denom _).isUnit_iff]
  set mp : IsDedekindDomain.HeightOneSpectrum Fq[X] :=
    ofPrime (Ideal.prime_span_singleton_iff.mpr hp_irred.prime)
  have hmp : mp.asIdeal = Ideal.span {p} := rfl
  use b, ValuativeRel.ofValuation (mp.valuation _)
  rw [← RatFunc.num_div_denom ((algebraMap B (RatFunc Fq)) b), div_eq_mul_inv]
  have : 1 ≤ mp.valuation _ ((algebraMap _ (RatFunc Fq)) ((algebraMap B (RatFunc Fq)) b).num) := by
    rw [← not_lt, valuation_lt_one_iff_dvd, hmp, span_singleton_dvd_span_singleton_iff_dvd]
    exact fun this ↦ Irreducible.not_isUnit hp_irred
      (IsCoprime.isUnit_of_dvd' (RatFunc.isCoprime_num_denom _) this hp_dvd)
  refine ⟨inferInstance, inferInstance, inferInstance, ?_, ?_⟩
  · let := (ValuativeRel.ofValuation (valuation (RatFunc Fq) mp))
    intro hc
    exact RatFunc.adicValuation_not_isEquiv_infty_valuation mp
     (Valuation.IsEquiv.trans (ValuativeRel.isEquiv_ofValuation _) (ValuativeRel.isEquiv _ _))
  · let hrel := (ValuativeRel.ofValuation (valuation (RatFunc Fq) mp))
    rw [← Valuation.IsEquiv.one_lt_iff_one_lt (v₁ := (valuation Fq⟮X⟯ mp))
      (v₂ := (ValuativeRel.valuation (RatFunc Fq)))
      (ValuativeRel.isEquiv_ofValuation (valuation (RatFunc Fq) mp))]
    simp only [map_mul, map_inv₀]
    rw [eq_of_le_of_ge (valuation_le_one mp _) this, one_mul,
    one_lt_inv₀ (by simp [Valuation.pos_iff, hb0]), valuation_lt_one_iff_dvd, hmp,
    span_singleton_dvd_span_singleton_iff_dvd]
    exact hp_dvd

open RatFunc in
theorem polynomial_isCoeffRing : IsCoeffRing Fq (inftyValuation Fq) Fq[X] where
  reg p w hwt hwrk hwd hwv := by
    have : Fintype Fq := Fintype.ofFinite Fq
    have : (w.valuation (RatFunc Fq)).IsRankOneDiscrete :=
      ValuativeRel.valuation_isRankOneDiscrete w
    have : ¬ w.valuation.IsEquiv (inftyValuation Fq) := by
      contrapose! hwv
      apply Valuation.Compatible.ofIsEquiv _ hwv.symm
    obtain ⟨u, hu, _⟩ := RatFunc.valuation_isEquiv_adic_of_not_isEquiv_infty this
    rw [Valuation.IsEquiv.le_one_iff_le_one hu]
    exact valuation_le_one u p
  univ B _ _ hB := by
    have hdenom : ∀ (x : B), (algebraMap B (RatFunc Fq) x).denom = 1 := by
      apply RatFunc.denom_eq_one_of_mem_coeffRing _
      convert hB
    have hnum (x : B) : (algebraMap B (RatFunc Fq) x).num = (algebraMap B (RatFunc Fq) x) := by
      conv_rhs => rw [← RatFunc.num_div_denom (algebraMap B (RatFunc Fq) x)]
      simp only [hdenom, _root_.map_one, div_one, RatFunc.coePolynomial]
    set f : B →+* Fq[X] := {
      toFun x       := (algebraMap B (RatFunc Fq) x).num
      map_one'      := by simp only [_root_.map_one, RatFunc.num_one]
      map_mul' x y  :=  by simpa using RatFunc.mul_num_of_denom_eq_one (hdenom x) (hdenom y)
      map_zero'     := by simp only [_root_.map_zero, RatFunc.num_zero]
      map_add' x y  := by simpa using RatFunc.add_num_of_denom_eq_one (hdenom x) (hdenom y)
    } with hf
    use f
    ext x
    simp only [hf, RingHom.coe_comp, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
      Function.comp_apply]
    rw [← RatFunc.coePolynomial, hnum x]

end Polynomial

noncomputable section

section LinearOrderedCommGroupWithZero

open IsDedekindDomain.HeightOneSpectrum Polynomial WithZero

-- `Type u` is needed.
variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] (Fq : Type*) [Field Fq] {F : Type u}
  [Field F] (v : Valuation F Γ) [Algebra Fq F]

open Function Multiplicative Set Valuation IntermediateField

section Polynomial

variable [IsTrivialOn Fq v] [p : v.ExistsPole (coeffRing Fq v)]

open coeffRing

lemma Polynomial.aeval_pole_injective :
    Injective (aeval (R := Fq) (pole Fq v)) := by
  set x := (pole Fq v) with hx_def
  rw [RingHom.injective_iff_ker_eq_bot, RingHom.ker_eq_bot_iff_eq_zero]
  intro p hp
  by_cases hd : p.natDegree = 0
  · rw [eq_C_of_natDegree_eq_zero hd] at hp ⊢
    simpa [aeval_C, _root_.map_eq_zero, C_eq_zero] using hp
  · by_contra hp0
    have hp_val : v ((aeval x.val).toRingHom p) = 0 := by simp_all
    have hpv0 : v x ≠ 0 := ne_of_gt (lt_trans zero_lt_one (pole_spec Fq v))
    have hvd : ∀ {d : ℕ} (hd : d ∈ p.support),
        v ((algebraMap Fq F) (p.coeff d) * x ^ d) = v x ^ d := by
      intro d hd
      rw [map_mul, map_pow, IsTrivialOn.eq_one _ (mem_support_iff.mp hd), one_mul]
    have hlc : v ((algebraMap Fq F) (p.coeff p.natDegree) * x ^ p.natDegree) =
        (v x) ^ p.natDegree := hvd (natDegree_mem_support_of_nonzero hp0)
    have hp_val' : v ((aeval x.val).toRingHom p) =
        v ((algebraMap Fq F) p.leadingCoeff * x ^ p.natDegree) := by
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_def, eval₂_def]
      apply map_sum_eq_of_lt _ (natDegree_mem_support_of_nonzero hp0)
      intro d hd
      have hd' : d ∈ p.support := by
        rw [← Finset.mem_coe] at hd ⊢
        exact mem_of_subset_of_mem (by simp only [Finset.coe_sdiff, diff_subset]) hd
      rw [hvd hd', hlc, pow_lt_pow_iff_right₀ (by exact pole_spec Fq v)]
      · simp only [Finset.mem_sdiff, mem_support_iff, ne_eq, Finset.mem_singleton] at hd
        exact lt_of_le_of_ne (le_natDegree_of_mem_supp d hd') hd.2
    rw [Eq.comm] at hp_val'
    simp_all [pow_eq_zero_iff hd]

lemma Polynomial.aeval_algebraMap_pole_injective :
    Injective (aeval (R := Fq) (algebraMap _ F (pole Fq v))).toRingHom:= by
  intro a₁ a₂ h
  apply Polynomial.aeval_pole_injective Fq v (FaithfulSMul.algebraMap_injective _ F _)
  simpa [Polynomial.aeval_algebraMap_apply] using h

-- TODO: rename
lemma Polynomial.transcendental_pole : Transcendental Fq (pole Fq v) :=
    transcendental_iff_injective.mpr (Polynomial.aeval_pole_injective ..)

-- TODO: rename
lemma Polynomial.transcendental_algebraMap_pole : Transcendental Fq (algebraMap _ F (pole Fq v)) :=
    transcendental_iff_injective.mpr (Polynomial.aeval_algebraMap_pole_injective _ _)

-- TODO: rename
abbrev R_aux : Subalgebra Fq (coeffRing Fq v) := Algebra.adjoin Fq {(pole Fq v)}

abbrev K_aux : IntermediateField Fq F :=
  IntermediateField.adjoin Fq {algebraMap (coeffRing Fq v) F (pole Fq v)}

def Polynomial.algEquiv_R_aux : Fq[X] ≃ₐ[Fq] (R_aux Fq v) :=
  Polynomial.algEquivOfTranscendental Fq _ (transcendental_pole _ _)

instance : Algebra (R_aux Fq v) (RatFunc Fq) :=
  ((algebraMap _ _).comp (Polynomial.algEquiv_R_aux Fq v).symm.toRingHom).toAlgebra

instance : Algebra (R_aux Fq v) (K_aux Fq v) :=
  (RingHom.adjoinAlgebraMapOfAlgebra (pole Fq v)).toAlgebra

instance : Algebra (Algebra.adjoin Fq {algebraMap _ F (pole Fq v)}) (K_aux Fq v) :=
  (Subalgebra.inclusion <| algebra_adjoin_le_adjoin _ {((algebraMap _ _) _)}).toRingHom.toAlgebra

set_option backward.isDefEq.respectTransparency false in
instance : IsFractionRing (R_aux Fq v) (K_aux Fq v) := by
  rw [IsFractionRing.isFractionRing_iff_of_base_ringEquiv (K_aux Fq v)
    (Algebra.RingHom.adjoinAlgebraMapEquiv (A := Fq) (C := F) (pole Fq v))]
  convert algebraAdjoinAdjoin.instIsFractionRingSubtypeMemSubalgebraAdjoinAdjoin Fq
      {(algebraMap (coeffRing Fq v) F) (pole Fq v)}
  rw [Algebra.compHom_algebraMap_eq _ (Algebra.RingHom.adjoinAlgebraMapEquiv (A := Fq)
    (C := F) (pole Fq v)).toRingHom]
  simp [RingHom.comp_assoc]
  rfl

instance : IsScalarTower (R_aux Fq v) (K_aux Fq v) F := inferInstance

def RatFunc.ringEquiv_K_aux : RatFunc Fq ≃+* (K_aux Fq v) :=
  IsFractionRing.ringEquivOfRingEquiv (Polynomial.algEquiv_R_aux Fq v).toRingEquiv

end Polynomial

section integralClosure

open coeffRing

variable {Γ' : Type*} [LinearOrderedCommGroupWithZero Γ'] [v.ExistsPole (coeffRing Fq v)]
  (w : ValuativeRel F) [IsTrivialOn Fq w.valuation] [w.IsRankLeOne] [w.IsDiscrete]

lemma val_le_one_of_not_isEquiv (hwv : ¬ Compatible v)
    (x : Algebra.adjoin Fq {(pole Fq v).val}) :
    w.valuation _ ((Algebra.adjoin Fq {(pole Fq v).val}).val.toRingHom x) ≤ 1 := by
  obtain ⟨p, hp⟩ := by simpa only
    [Algebra.adjoin_singleton_eq_range_aeval, AlgHom.mem_range] using x.2
  change w.valuation _ (x : F) ≤ 1
  simp only [← hp, Polynomial.aeval_def, Polynomial.eval₂_def]
  apply Valuation.map_sum_le _ (fun n hn ↦ ?_)
  rw [Valuation.map_mul, Valuation.map_pow]
  simp only [IsTrivialOn.eq_one _ (Polynomial.mem_support_iff.mp hn), one_mul]
  refine pow_le_one₀ zero_le' ?_ --((pole Fq v).prop w hw)
  exact (pole Fq v).prop w hwv

theorem integralClosure_R_aux_le_valuationSubring (hwv : ¬ Compatible v) :
    (integralClosure (R_aux Fq v) F).toSubring ≤ w.valuation.valuationSubring.toSubring := by
  intro x hx
  simp only [ValuationSubring.mem_toSubring, mem_valuationSubring_iff]
  obtain ⟨p, hpm, heq⟩ := hx
  have hdeg : 1 ≤ p.natDegree := by
    by_contra!
    simp only [Nat.lt_one_iff, Polynomial.natDegree_eq_zero] at this
    obtain ⟨a, rfl⟩ := this
    aesop
  by_contra! h
  rw [← Polynomial.eraseLead_add_C_mul_X_pow p, eval₂_add, eval₂_mul, eval₂_C, eval₂_X_pow] at heq
  replace heq : eval₂ (algebraMap (↥(R_aux Fq v)) F) x p.eraseLead =
    - (algebraMap (↥(R_aux Fq v)) F) p.leadingCoeff * x ^ p.natDegree := by grind
  replace heq := congr(w.valuation _ $heq)
  simp [Monic.leadingCoeff hpm] at heq
  obtain hle := valuation_aeval_le_valuation_X_pow_natDegree_of_one_lt_valuation_X (R_aux Fq v)
    F x h (by aesop) (p := p.eraseLead)
  -- TODO golf?
  simp only [aeval, aevalEquiv, Equiv.coe_fn_mk, eval₂AlgHom_apply, Algebra.toRingHom_ofId, heq,
    pow_le_pow_iff_right₀ h] at hle
  replace hle := le_trans hle (p.eraseLead_natDegree_le)
  grind

variable (hwv : ¬ Compatible v)

open Set

attribute [-instance] IsIntegralClosure.of_isIntegrallyClosed

instance : Algebra Fq (valuationSubring w.valuation) :=
    RingHom.toAlgebra <| (algebraMap Fq F).codRestrict (valuationSubring w.valuation) (by simp)

instance : IsScalarTower Fq w.valuation.valuationSubring F :=
  IsScalarTower.of_algebraMap_eq (congrFun rfl)

theorem pole_mem_R : (pole Fq v).val ∈ (integralClosure (R_aux Fq v) F) := by
  simp only [R_aux, mem_integralClosure_iff]
  change IsIntegral (Algebra.adjoin Fq {(pole Fq v)})
    (algebraMap _ F (algebraMap _ (coeffRing Fq v) (⟨(pole Fq v),
    Algebra.self_mem_adjoin_singleton Fq (pole Fq v)⟩
    : (Algebra.adjoin Fq {(pole Fq v)}))))
  exact isIntegral_algebraMap

-- When using `(integralClosure (R_aux Fq v) F)`, everything breaks - almost all associated
-- instances fail to synthesize.
def R : Subring F := (integralClosure (R_aux Fq v) F).toSubring

local instance : Algebra Fq (R Fq v) := (integralClosure (R_aux Fq v) F).algebra'

-- TODO: change hypotheses
def g (w : ValuativeRel F) [IsTrivialOn Fq w.valuation]
    [w.IsRankLeOne] [w.IsDiscrete] (hwv : ¬ Compatible v) :
    R Fq v →+* w.valuation.valuationSubring where
  toFun x := ⟨x, integralClosure_R_aux_le_valuationSubring Fq v w hwv (SetLike.coe_mem x)⟩
  map_one' := rfl
  map_mul' x y := by simp
  map_zero' := rfl
  map_add' x y := by simp

instance : IsScalarTower Fq (R Fq v) F := IsScalarTower.of_algebraMap_eq (congrFun rfl)

variable [Algebra (RatFunc Fq) F] [FunctionField Fq F] [IsScalarTower Fq (RatFunc Fq) F]
  [IsTrivialOn Fq v]

local instance : FiniteDimensional (K_aux Fq v) F :=
  FunctionField.finiteDimensional_of_adjoin_transcendental
    (Polynomial.transcendental_algebraMap_pole _ _)

local instance : Algebra.IsAlgebraic (R_aux Fq v) F :=
  have := IsLocalization.isAlgebraic (K_aux Fq v) (nonZeroDivisors (R_aux Fq v))
  Algebra.IsAlgebraic.trans (R_aux Fq v) (K_aux Fq v) F

instance : IsFractionRing (R Fq v) F := integralClosure.isFractionRing_of_algebraic (by simp)

open IsLocalRing in
theorem 𝔭_ne_bot (w : ValuativeRel F) [ht : IsTrivialOn Fq w.valuation]
    [w.IsRankLeOne] [w.IsDiscrete] (hwv : ¬ Compatible v) :
    (RingHom.ker ((residue w.valuation.valuationSubring).comp (g Fq v w hwv))) ≠ ⊥ := by
  have : IsRankOneDiscrete w.valuation := ValuativeRel.valuation_isRankOneDiscrete w
  have : IsDiscreteValuationRing w.valuation.valuationSubring := inferInstance
  by_contra! hinj
  rw [← RingHom.injective_iff_ker_eq_bot] at hinj
  let f := IsFractionRing.lift (A := (R Fq v)) hinj (K := F)
  have hFin : FiniteDimensional Fq (ResidueField (w.valuation.valuationSubring)) :=
    let : IsTrivialOn Fq (ValuativeRel.valuation F).valuationSubring.valuation :=
      Valuation.IsEquiv.isTrivialOn (isEquiv_valuation_valuationSubring _) ht
    FunctionField.residueField_finite (w.valuation.valuationSubring)
  have : ¬ Algebra.IsAlgebraic Fq F := by
    refine Algebra.transcendental_iff_not_isAlgebraic.mp ?_
    use (algebraMap _ _ (RatFunc.X : RatFunc Fq))
    exact (transcendental_algebraMap_iff (FaithfulSMul.algebraMap_injective (RatFunc Fq) F)).mpr
      RatFunc.transcendental_X
  apply this (@Algebra.IsAlgebraic.of_finite _ _ _ _ _ _ ?_)
  let : Algebra F (ResidueField (w.valuation.valuationSubring)) := f.toAlgebra
  have : IsScalarTower Fq F (ResidueField (w.valuation.valuationSubring)) := by
    apply IsScalarTower.of_algebraMap_eq
    intro a
    rw [RingHom.algebraMap_toAlgebra f, IsScalarTower.algebraMap_apply _ (R Fq v) F _,
      IsFractionRing.lift_algebraMap]
    rfl -- TODO?: add a lemma for this
  exact FiniteDimensional.left Fq F (ResidueField w.valuation.valuationSubring)

def 𝔭 (w : ValuativeRel F) [IsTrivialOn Fq w.valuation]
    [w.IsRankLeOne] [w.IsDiscrete] (hwv : ¬ Compatible v) :
    IsDedekindDomain.HeightOneSpectrum (R Fq v) where
  asIdeal := (RingHom.ker ((IsLocalRing.residue w.valuation.valuationSubring).comp
    (g Fq v w hwv)))
  isPrime :=
    have := RingHom.ker_isPrime (IsLocalRing.residue w.valuation.valuationSubring)
    Ideal.comap_isPrime (g Fq v w hwv)
      (RingHom.ker (IsLocalRing.residue w.valuation.valuationSubring))
  ne_bot := 𝔭_ne_bot _ _ _ _

instance : IsDedekindDomain (R_aux Fq v) :=
  IsDedekindDomain.of_ringEquiv (Polynomial.algEquiv_R_aux Fq v).symm.toRingEquiv

instance [Algebra.IsSeparable (K_aux Fq v) F] : IsDedekindDomain (R Fq v) :=
  integralClosure.isDedekindDomain (R_aux Fq v) (K_aux Fq v) F

variable [Algebra.IsSeparable (K_aux Fq v) F]

open Localization ValuationSubring

local notation "R_𝔭" => valuationSubringAtPrime F (𝔭 Fq v w hwv)

theorem R_𝔭_le_valuationSubring : R_𝔭 ≤ w.valuation.valuationSubring := by
  intro x hx
  simp_all only [mem_valuationSubring_iff]
  obtain ⟨a, s, hs, rfl⟩ := hx
  simp only [Ideal.mem_primeCompl_iff, map_mul, map_inv₀] at hs ⊢
  have h1le : 1 ≤ w.valuation _ (algebraMap (R Fq v) F s) := by
    apply le_of_eq (Eq.symm _)
    simpa [𝔭, ValuationSubring.valuation_eq_one_iff,
      ← (w.valuation.isEquiv_valuation_valuationSubring).eq_one_iff_eq_one] using hs
  have hle1 : w.valuation _ (algebraMap (R Fq v) F a) ≤ 1 := by
    obtain ⟨a, ha⟩ := a
    apply integralClosure_R_aux_le_valuationSubring Fq v w hwv
    simpa using ha
  rw [one_le_val_iff w.valuation (by intro h; simp [h] at h1le)] at h1le
  apply mul_le_one' hle1 (by simpa using h1le)

theorem ValuationSubring.localization_at_𝔭_eq_valuationSubring :
    R_𝔭 = w.valuation.valuationSubring :=
  have : w.valuation.IsRankOneDiscrete := ValuativeRel.valuation_isRankOneDiscrete w
  eq_of_le_of_ne_top _ (R_𝔭_le_valuationSubring ..)
    (by simpa using IsRankOneDiscrete.instIsNontrivial w.valuation)

-- Do we want to change all of this in terms of compatible? I don't think so since these
-- are not refering to a general valuativeRel. We would have to write something like
-- theorem prime_not_compatible (p : IsDedekindDomain.HeightOneSpectrum (R Fq v)) :
--     ¬ IsCompatible v (wr := ValuativeRel.ofValuation (p.valuation F)) := by
-- which is a bit more awkward to use.

theorem IsEquiv_val_R_p_w : IsEquiv (R_𝔭).valuation w.valuation :=
  (isEquiv_iff_valuationSubring _ _).mpr (by simpa using
    (localization_at_𝔭_eq_valuationSubring Fq v w hwv))

theorem IsEquiv_val_R_p_val_p :
  IsEquiv (R_𝔭).valuation ((𝔭 Fq v w hwv).valuation F) :=
  (isEquiv_iff_valuationSubring _ _).mpr
    (by simpa using valuationSubringAtPrime_eq_valuationSubring ..)

theorem IsEquiv_w_val_p : IsEquiv w.valuation ((𝔭 Fq v w hwv).valuation F) :=
  IsEquiv.trans (IsEquiv_val_R_p_w Fq v w hwv).symm (IsEquiv_val_R_p_val_p Fq v w hwv)

theorem prime_not_IsEquiv (p : IsDedekindDomain.HeightOneSpectrum (R Fq v)) :
    ¬ (p.valuation F).IsEquiv v := by
  simp only [isEquiv_iff_val_le_one, not_forall]
  push Not
  use (pole Fq v).val
  obtain hv := pole_spec Fq v
  simp_all only [Subalgebra.algebraMap_apply, and_true]
  exact Or.inl <| IsDedekindDomain.HeightOneSpectrum.valuation_le_one p
    ⟨(pole Fq v), pole_mem_R Fq v⟩

end integralClosure

end LinearOrderedCommGroupWithZero

section MultiplicativeWithZero

set_option backward.isDefEq.respectTransparency false

open WithZero IsDedekindDomain HeightOneSpectrum Valuation Localization ValuationSubring

variable (Fq : Type*) [Field Fq] {F : Type u} [Field F] (v : Valuation F ℤᵐ⁰)
variable [Algebra (RatFunc Fq) F] [FunctionField Fq F] [Algebra Fq F]
  [IsScalarTower Fq (RatFunc Fq) F] [IsTrivialOn Fq v]
  [v.ExistsPole (coeffRing Fq v)] [Algebra.IsSeparable (↥(K_aux Fq v)) F]

local instance (p : IsDedekindDomain.HeightOneSpectrum (R Fq v)) :
    (⟦p.valuation F⟧ : Quotient Valuation.setoidIsEquiv).out.IsRankOneDiscrete :=
  IsEquiv.isRankOneDiscrete
    ((Quotient.mk_out (s := Valuation.setoidIsEquiv) (p.valuation F) :
      Valuation.IsEquiv (⟦(p.valuation F)⟧.out) (p.valuation F))).symm (by infer_instance)

section integralClosure

local instance : Algebra Fq (R Fq v) := (integralClosure (R_aux Fq v) F).algebra'

instance (p : HeightOneSpectrum (R Fq v)) : IsTrivialOn Fq (p.valuation F) := by
  apply IsTrivialOn.of_le_one
  intro x
  rw [IsScalarTower.algebraMap_apply Fq (R Fq v) F]
  apply IsDedekindDomain.HeightOneSpectrum.valuation_le_one

/- def valuation_equiv_primes :
    {w : Quotient Valuation.setoidIsEquiv // w.out.IsRankOneDiscrete ∧
      (IsTrivialOn Fq w.out) ∧ w ≠ ⟦v⟧} ≃ IsDedekindDomain.HeightOneSpectrum (R Fq v) where
  toFun := fun ⟨w, hD, ht, hw⟩ ↦ (𝔭 Fq v w.out (by simpa [Quotient.eq_mk_iff_out] using hw))
  invFun p := by
    refine ⟨⟦p.valuation F⟧, ?_, ?_ ,?_⟩
    · exact IsEquiv.isRankOneDiscrete
        (Quotient.mk_out (s := Valuation.setoidIsEquiv) (p.valuation F)).symm (by infer_instance)
    · exact Valuation.IsEquiv.isTrivialOn Fq
        (Quotient.mk_out (s := Valuation.setoidIsEquiv) (p.valuation F)).symm
        (by infer_instance)
    · simpa [Quotient.eq_iff_equiv] using prime_not_IsEquiv Fq v p
  left_inv := fun ⟨w, hD, ht, hw⟩ ↦ by
    simpa [Quotient.mk_eq_iff_out] using
      (IsEquiv_w_val_p Fq v w.out (by simpa [Quotient.eq_mk_iff_out] using hw)).symm
  right_inv p := by
    letI := Valuation.IsEquiv.isTrivialOn Fq
        (Quotient.mk_out (s := Valuation.setoidIsEquiv) (p.valuation F)).symm
        (by infer_instance)
    simpa using IsDedekindDomain.HeightOneSpectrum.eq_of_valuation_isEquiv_valuation (K := F)
      (Valuation.IsEquiv.trans (IsEquiv_w_val_p Fq v ⟦p.valuation F⟧.out
        (fun h ↦ (prime_not_IsEquiv Fq v p) (Valuation.IsEquiv.trans (Setoid.symm
          (Quotient.mk_out (p.valuation F))) h))).symm
            (Quotient.mk_out (s := Valuation.setoidIsEquiv) (p.valuation F)))
 -/

-- TODO: Use `Compatible` rather than `Equiv` everywhere.

def valuativeRel_equiv_primes :
    {w : ValuativeRel F // IsTrivialOn Fq w.valuation ∧ w.IsRankLeOne ∧
    w.IsDiscrete ∧ ¬ Compatible v} ≃ IsDedekindDomain.HeightOneSpectrum (R Fq v) where
  toFun := fun ⟨w, ht, hrk, hd, hwv⟩ ↦ 𝔭 Fq v w hwv
  invFun p := ⟨ValuativeRel.ofValuation (p.valuation F),
      (ValuativeRel.isEquiv_ofValuation (p.valuation F)).isTrivialOn inferInstance,
      inferInstance, inferInstance, fun h ↦ prime_not_IsEquiv Fq v p
        (IsEquiv.trans (ValuativeRel.isEquiv_ofValuation (p.valuation F))
        (@ValuativeRel.isEquiv _ _ (ValuativeRel.ofValuation (p.valuation F)) _ _ _ _ _ _ _ _))⟩
  left_inv := fun ⟨w, ht, hrk, hd, hwv⟩ ↦ by
    simp only [Subtype.mk.injEq]
    ext x y
    rw [(Compatible.ofValuation ((𝔭 Fq v w hwv).valuation F)).vle_iff_le, w.valuation.vle_iff_le]
    exact iff_comm.mp (IsEquiv_w_val_p Fq v w hwv x y)
  right_inv p := by
    ext x
    simp only [← intValuation_lt_one_iff_mem, ← valuation_of_algebraMap (K := F)]
    have heq : (p.valuation F).IsEquiv
      ((𝔭 Fq v (ValuativeRel.ofValuation (p.valuation F)) (fun h ↦ prime_not_IsEquiv Fq v p
          ((ValuativeRel.isEquiv_ofValuation (p.valuation F)).trans
          (@ValuativeRel.isEquiv _ _
            (.ofValuation (p.valuation F)) _ _ _ _ _ _ _ _)))).valuation F) := by
      apply IsEquiv.trans (ValuativeRel.isEquiv_ofValuation (p.valuation F))
        (IsEquiv_w_val_p Fq v (ValuativeRel.ofValuation (p.valuation F))
          ((fun h ↦ prime_not_IsEquiv Fq v p
            ((ValuativeRel.isEquiv_ofValuation (p.valuation F)).trans
            (@ValuativeRel.isEquiv _ _ (.ofValuation (p.valuation F))
              _ _ _ _ _ _ _ _)))))
    rw [isEquiv_iff_val_lt_one.mp heq]

theorem coeffRing_eq_R : R Fq v = (coeffRing Fq v).toSubring := by
  have heq : (⨅ v' : IsDedekindDomain.HeightOneSpectrum (R Fq v),
      (subalgebra.ofField F _ v'.asIdeal.primeCompl_le_nonZeroDivisors).toSubring)
      = (⊥ : Subalgebra (R Fq v) F).toSubring := by
    ext x
    simp [← IsDedekindDomain.HeightOneSpectrum.iInf_localization_eq_bot (R Fq v) F]
  rw [← Algebra.toSubring_bot _ (R Fq v), ← heq, coeffRing_toSubring_eq_iInf]
  symm
  apply Equiv.iInf_congr (valuativeRel_equiv_primes Fq v) (fun ⟨w, hD, ht, hw1, hw2⟩ ↦ ?_)
  simp [← localization_at_𝔭_eq_valuationSubring Fq v w
    (by simpa [Quotient.eq_mk_iff_out] using hw2), valuativeRel_equiv_primes,
    valuationSubringAtPrime]

theorem coeffRing_eq_integralClosure :
    (coeffRing Fq v) = (integralClosure (R_aux Fq v) F).restrictScalars Fq :=
  (Subalgebra.toSubring_injective (coeffRing_eq_R Fq v).symm)

instance inst_isIntegralClosure : IsIntegralClosure (coeffRing Fq v) (R_aux Fq v) F := by
  change IsIntegralClosure (coeffRing Fq v).toSubring (R_aux Fq v).toSubring F
  rw [← coeffRing_eq_R Fq v]
  apply integralClosure.isIntegralClosure

end integralClosure

local instance : FiniteDimensional (K_aux Fq v) F :=
  FunctionField.finiteDimensional_of_adjoin_transcendental
    (Polynomial.transcendental_algebraMap_pole _ _)

instance coeffRing_isDedekindDomain : IsDedekindDomain (coeffRing Fq v) :=
  IsIntegralClosure.isDedekindDomain (R_aux Fq v) (K_aux Fq v) F (coeffRing Fq v)

lemma IsCoeffRing.isDedekindDomain (A : Type u) [CommRing A]
    [Algebra A F] [FaithfulSMul A F] [IsCoeffRing Fq v A] : IsDedekindDomain A :=
  IsDedekindDomain.of_ringEquiv (isCoeffRingEquivCoeffRing Fq v A)

theorem IsCoeffRing.isDomain [IsRankOneDiscrete v] (A : Type u) [CommRing A] [Algebra A F]
    [FaithfulSMul A F] [IsCoeffRing Fq v A] : IsDomain A :=
  (IsCoeffRing.isDedekindDomain Fq v A).toIsDomain

-- X: For me `IsIntegralClosure.isIntegral_algebra _ F` is a bit faster.
instance : Algebra.IsIntegral ↥(R_aux Fq v) ↥(coeffRing Fq v) :=
  -- IsIntegralClosure.isIntegral_algebra _ F -- slower?
  Algebra.isIntegral_def.mpr fun x ↦ IsIntegralClosure.isIntegral _ F x

instance inst_isAlgebraic :
    Algebra.IsAlgebraic (R_aux Fq v) (coeffRing Fq v) := Algebra.IsIntegral.isAlgebraic

open Polynomial

instance : EuclideanDomain ↥(R_aux Fq v) :=
  EuclideanDomain.of_ringEquiv (S := Fq[X]) (Polynomial.algEquiv_R_aux Fq v).symm

variable [Finite Fq]
-- Fintype.ofFinite Fq
def abv : AbsoluteValue ↥(R_aux Fq v) ℤ where
  toFun r  := @cardPowDegree _ _ (Fintype.ofFinite Fq)
    ((Polynomial.algEquiv_R_aux Fq v).symm r)
  map_mul' := by simp
  nonneg'  := by simp
  eq_zero' := by simp
  add_le' r s := by
    rw [map_add]
    exact AbsoluteValue.add_le (@cardPowDegree _ _ (Fintype.ofFinite Fq))
      ((algEquiv_R_aux Fq v).symm r) ((algEquiv_R_aux Fq v).symm s)

-- TODO: golf
def habv : (abv Fq v).IsAdmissible (R := R_aux Fq v) where
  map_lt_map_iff' {r} {s} := by
    simp only [abv, AbsoluteValue.coe_mk, MulHom.coe_mk]
    rw [(@cardPowDegreeIsAdmissible Fq (Fintype.ofFinite Fq) _).map_lt_map_iff']
    rfl -- Missing lemma?
  card x := (@cardPowDegreeIsAdmissible Fq (Fintype.ofFinite Fq) _).card x
  exists_partition' n ε hε {b} hb A := by
    let c := (Polynomial.algEquiv_R_aux Fq v).symm b
    have hc : c ≠ 0 := by simp [c, hb]
    let B := (Polynomial.algEquiv_R_aux Fq v).symm.toFun.comp A
    obtain ⟨t, ht⟩ := (@cardPowDegreeIsAdmissible Fq (Fintype.ofFinite Fq) _).exists_partition'
      n hε hc B
    use t
    intro n m h
    specialize ht n m h
    simp only [AlgEquiv.toEquiv_eq_coe, Equiv.toFun_as_coe, EquivLike.coe_coe, Function.comp_apply,
      zsmul_eq_mul, B, c] at ht
    simp_rw [abv, AbsoluteValue.coe_mk, MulHom.coe_mk, _root_.map_sub, zsmul_eq_mul]
    --simp only times out
    convert ht
    · exact (AlgEquiv.symm_apply_eq (algEquiv_R_aux Fq v)).mpr rfl
    · exact (AlgEquiv.symm_apply_eq (algEquiv_R_aux Fq v)).mpr rfl

instance : Infinite ↥(R_aux Fq v) := by
  apply Transcendental.infinite (R := Fq)
  swap
  · use (coeffRing.pole Fq v)
    exact Algebra.self_mem_adjoin_singleton _ _
  · by_contra!
    simp only [Transcendental, not_not] at this
    apply Polynomial.transcendental_pole Fq v
    apply IsAlgebraic.algebraMap this

section ClassGroup

set_option pp.instances true in
instance fintype_classGroup' :
    Fintype (ClassGroup (coeffRing Fq v)) := by
  classical
  exact ClassGroup.fintypeOfAdmissibleOfFinite (K_aux Fq v) F (habv Fq v)

--include Fq in
lemma finite_classGroup [IsRankOneDiscrete v] (A : Type u) [CommRing A] [IsDomain A]
    [Algebra A F] [FaithfulSMul A F] [IsCoeffRing Fq v A] :
    Finite (ClassGroup A) :=
  have : Fintype Fq := Fintype.ofFinite Fq
  Finite.of_equiv _ (RingEquiv.classGroupEquiv (isCoeffRingEquivCoeffRing Fq v A)).symm.toEquiv

-- TODO: add namespaces in this file

def IsCoeffRing.classNumber [IsRankOneDiscrete v] (A : Type u) [CommRing A] [IsDomain A]
    [Algebra A F] [FaithfulSMul A F] [IsCoeffRing Fq v A] : ℕ :=
  Nat.card (ClassGroup A)

theorem IsCoeffRing.classNumber_ne_zero [IsRankOneDiscrete v] (A : Type u) [CommRing A]
    [IsDomain A] [Algebra A F] [FaithfulSMul A F] [IsCoeffRing Fq v A] :
    IsCoeffRing.classNumber Fq v A ≠ 0 := by
  unfold classNumber
  exact Nat.card_ne_zero.mpr ⟨instNonemptyOfInhabited, finite_classGroup Fq v A⟩

end ClassGroup

end MultiplicativeWithZero

section IsFractionRing

set_option backward.isDefEq.respectTransparency false

open WithZero

variable (Fq : Type*) [Field Fq] {F : Type u} [Field F] (v : Valuation F ℤᵐ⁰)
variable [Finite Fq] [Algebra Fq F] [Algebra (RatFunc Fq) F] [FunctionField Fq F]
    [IsScalarTower Fq (RatFunc Fq) F] {A : Type u} [CommRing A] [Algebra A F]
    [FaithfulSMul A F] [IsCoeffRing Fq v A]

variable {Fq v} in
instance inst_isFractionRing [v.ExistsPole (coeffRing Fq v)]
    [Algebra.IsSeparable (K_aux Fq v) F] : IsFractionRing (coeffRing Fq v) F :=
  letI : FiniteDimensional (↥(K_aux Fq v)) F := by exact
    instFiniteDimensionalSubtypeMemIntermediateFieldK_aux Fq v
  IsIntegralClosure.isFractionRing_of_finite_extension
    (R_aux Fq v) (K_aux Fq v) F (coeffRing Fq v)

theorem IsCoeffRing.isFractionRing [v.ExistsPole (coeffRing Fq v)]
    [Algebra.IsSeparable (K_aux Fq v) F] : IsFractionRing A F := by
  rw [IsFractionRing.isFractionRing_iff_of_base_ringEquiv F (isCoeffRingEquivCoeffRing Fq v A)]
  convert inst_isFractionRing
  · congr 1
    simp only [RingEquiv.toRingHom_eq_coe, Algebra.algebraMap_self, RingHomCompTriple.comp_eq]
    ext x
    obtain ⟨y, hy⟩ := (isCoeffRingEquivCoeffRing Fq v A).surjective x
    rw [show x = isCoeffRingEquivCoeffRing Fq v A y by rw [hy]]
    simp only [RingHom.coe_comp, RingHom.coe_coe, Function.comp_apply, RingEquiv.symm_apply_apply]
    rw [isCoeffRingEquivCoeffRing_apply]
    aesop
  all_goals aesop

end IsFractionRing

section HeightOneSpectrum

set_option backward.isDefEq.respectTransparency false

open WithZero IsDedekindDomain coeffRing

variable (Fq : Type*) [Field Fq] {F : Type u} [Field F] (v : Valuation F ℤᵐ⁰)
variable [Finite Fq] [Algebra Fq F] [Algebra (RatFunc Fq) F] [FunctionField Fq F]
    [IsScalarTower Fq (RatFunc Fq) F] --[v.IsRankOneDiscrete]
    [v.ExistsPole (coeffRing Fq v)] [Algebra.IsSeparable (K_aux Fq v) F]

instance : Algebra (R_aux Fq v) (R Fq v) := (integralClosure (R_aux Fq v) F).algebra

attribute [-instance] Subalgebra.instSMulSubtypeMem -- This instance is quite problematic..

-- The instance search situation here got way worse with the update.

instance : Algebra (↥(R_aux Fq v)) (↥(integralClosure (R_aux Fq v) F)) :=
  Subalgebra.algebra _

instance : Monoid ↥(integralClosure (↥(R_aux Fq v)) F) :=
  SubmonoidClass.toMonoid (integralClosure (↥(R_aux Fq v)) F)

instance : IsScalarTower (R_aux Fq v) (integralClosure (R_aux Fq v) F) F :=
  IsScalarTower.subalgebra' (↥(R_aux Fq v)) F F (integralClosure (↥(R_aux Fq v)) F)

instance : FaithfulSMul (R_aux Fq v) (integralClosure (R_aux Fq v) F) :=
  FaithfulSMul.tower_bot (R_aux Fq v) (integralClosure (R_aux Fq v) F) F

instance : AddCommMonoid ↥(integralClosure (↥(R_aux Fq v)) F) :=
  AddSubmonoidClass.toAddCommMonoid (integralClosure (↥(R_aux Fq v)) F)

instance :  Module.IsTorsionFree (↥(R_aux Fq v)) F :=
  FaithfulSMul.to_isTorsionFree (↥(R_aux Fq v)) F

instance : Module ↥(R_aux Fq v) ↥(integralClosure (↥(R_aux Fq v)) F) :=
  Algebra.toModule

instance : Module.IsTorsionFree ↥(R_aux Fq v) ↥(integralClosure (↥(R_aux Fq v)) F) :=
  Subalgebra.instIsTorsionFree (integralClosure (↥(R_aux Fq v)) F)

open coeffRing Polynomial

-- TODO: reorganize variables
omit [Algebra (RatFunc Fq) F] [FunctionField Fq F] [IsScalarTower Fq (RatFunc Fq) F]
  [Algebra.IsSeparable (↥(K_aux Fq v)) F] in
lemma prime_pole : Prime (⟨coeffRing.pole Fq v,
    Algebra.self_mem_adjoin_singleton Fq (pole Fq v)⟩ : R_aux Fq v) := by
  let x := algEquivOfTranscendental (R := Fq) (pole Fq v) (transcendental_pole Fq v)
    Polynomial.X
  have hx : Prime x := (MulEquiv.prime_iff (algEquivOfTranscendental Fq (pole Fq v)
    (transcendental_pole Fq v))).mpr prime_X
  convert hx
  rw [algEquivOfTranscendental_apply_X Fq (pole Fq v) (transcendental_pole Fq v)]

omit [Algebra (RatFunc Fq) F] [FunctionField Fq F] [IsScalarTower Fq (RatFunc Fq) F]
  [Algebra.IsSeparable (↥(K_aux Fq v)) F] in
lemma prime_pole_sub_C (c : Fq) : Prime (⟨coeffRing.pole Fq v - (algebraMap Fq _ c), by
    have := Polynomial.aeval_mem_adjoin_singleton Fq (p := X - (algebraMap Fq _ c)) (pole Fq v)
    simpa using this⟩ : R_aux Fq v) := by
  let x := algEquivOfTranscendental (R := Fq) (pole Fq v) (transcendental_pole Fq v)
    (Polynomial.X - (C c))
  have hx : Prime x := (MulEquiv.prime_iff (algEquivOfTranscendental Fq (pole Fq v)
    (transcendental_pole Fq v))).mpr (prime_X_sub_C c)
  convert hx
  simp

instance : Nontrivial (HeightOneSpectrum (R_aux Fq v)) where
  exists_pair_ne := by
    let P := HeightOneSpectrum.ofPrime (Ideal.prime_span_singleton_iff.mpr (prime_pole Fq v))
    use P, (HeightOneSpectrum.ofPrime
      (Ideal.prime_span_singleton_iff.mpr (prime_pole_sub_C Fq v 1)))
    simp only [HeightOneSpectrum.ofPrime, map_one, ne_eq, HeightOneSpectrum.mk.injEq, P]
    intro h
    apply Ideal.IsPrime.one_notMem P.isPrime
    let p : R_aux Fq v := ⟨pole Fq v, Algebra.self_mem_adjoin_singleton Fq (pole Fq v)⟩
    let p1 : R_aux Fq v := ⟨pole Fq v - 1, by
      have := Polynomial.aeval_mem_adjoin_singleton Fq (p := X - 1) (pole Fq v)
      simpa using this⟩
    have hsub : p - p1 = 1 := by simp [Subtype.ext_iff, p, p1]
    simp only [← hsub, HeightOneSpectrum.ofPrime_asIdeal, P]
    exact Ideal.sub_mem _ (Ideal.mem_span_singleton_self p) (h ▸ Ideal.mem_span_singleton_self p1)

variable [Algebra (RatFunc Fq) F] [FunctionField Fq F] [IsScalarTower Fq (RatFunc Fq) F]
  [Algebra.IsSeparable (K_aux Fq v) F]

instance : Nontrivial (HeightOneSpectrum (coeffRing Fq v)) :=
  Algebra.IsIntegral.nontrivial_heightOneSpectrum (R_aux Fq v) (coeffRing Fq v)

/- omit [Algebra (RatFunc Fq) F] [FunctionField Fq F] [IsScalarTower Fq (RatFunc Fq) F]
  [Algebra.IsSeparable (↥(K_aux Fq v)) F] -/
set_option linter.unusedSectionVars false in -- TODO: remove
theorem IsCoeffRing.nontrivial_heightOneSpectrum (A : Type u) [CommRing A] [Algebra A F]
    [FaithfulSMul A F] [IsCoeffRing Fq v A] : Nontrivial (HeightOneSpectrum A) :=
  sorry --(isCoeffRingEquivCoeffRing Fq v A).nontrivial_heightOneSpectrum

end HeightOneSpectrum

--#lint
