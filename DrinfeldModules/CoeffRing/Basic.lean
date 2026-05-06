/-
Copyright (c) 2026 María Inés de Frutos-Fernández, Xavier Généreux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: María Inés de Frutos-Fernández, Xavier Généreux
-/
import DrinfeldModules.CoeffRing.Defs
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
import Mathlib.RingTheory.Valuation.RankOne
import DrinfeldModules.ForMathlib.RingTheory.DedekindDomain.ComapMaximalIdeal

universe u

section names

variable {F : Type u} {Γ : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ]

-- Adding this abbrev for now to be able to access `wr`.
/- abbrev Valuation.IsCompatible {R Γ : Type*} [CommRing R] [LinearOrderedCommMonoidWithZero Γ]
  (v : Valuation R Γ) [wr : ValuativeRel R] := @Valuation.Compatible _ _ _ _ v wr -/

theorem Valuation.Compatible.ofIsEquiv {S : Type*} [CommRing S] (v : Valuation S Γ)
    [ValuativeRel S] (h : v.IsEquiv (ValuativeRel.valuation S)) :
    Compatible v  := by
  constructor
  intro x y
  specialize h x y
  rw [← h.symm]
  simp [ValuativeRel.valuation]

theorem Valuation.compatible_iff_isEquiv {S : Type*} [CommRing S] (v : Valuation S Γ)
    [wr : ValuativeRel S] :
    Compatible v ↔ v.IsEquiv wr.valuation := by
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
  rw [← compatible_iff_isEquiv] at hw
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
  · let hw : wr.valuation.normalized.IsEquiv wr.valuation := (IsEquiv.normalized _).symm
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

section Polynomial

open IsDedekindDomain.HeightOneSpectrum Polynomial WithZero RatFunc

variable (Fq : Type*) [Field Fq] (F : Type u) [Field F] [Finite Fq] [DecidableEq (RatFunc Fq)]

-- TODO: move
instance {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
    [IsFractionRing R K] (p : IsDedekindDomain.HeightOneSpectrum R) :
    (ValuativeRel.ofValuation (p.valuation K)).IsNontrivial := by
  let  := (ValuativeRel.ofValuation (p.valuation K))
  have : (p.valuation K).Compatible := Valuation.Compatible.ofValuation (p.valuation K)
  rw [ValuativeRel.isNontrivial_iff_isNontrivial (p.valuation _)]
  infer_instance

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
  refine ⟨inferInstance, inferInstance, inferInstance, inferInstance, ?_, ?_⟩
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
  reg p w hwt hwrk hwd hnt hwv := by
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

local notation "π" => (coeffRing.pole Fq v)
open Algebra
-- TODO: rename
-- abbrev adjoinPole : Subalgebra Fq (coeffRing Fq v) := Algebra.adjoin Fq {(pole Fq v)}
-- #check (π : F)

abbrev fieldAdjoinPole : IntermediateField Fq F :=
  IntermediateField.adjoin Fq {algebraMap (coeffRing Fq v) F (pole Fq v)}

def Polynomial.algEquiv_adjoinPole : Fq[X] ≃ₐ[Fq] Fq[π] :=
  Polynomial.algEquivOfTranscendental Fq _ (transcendental_pole _ _)

instance : Algebra Fq[π] (RatFunc Fq) :=
  ((algebraMap _ _).comp (Polynomial.algEquiv_adjoinPole Fq v).symm.toRingHom).toAlgebra

instance : Algebra Fq[π] (fieldAdjoinPole Fq v) :=
  (RingHom.adjoinAlgebraMapOfAlgebra (pole Fq v)).toAlgebra

instance : Algebra (Algebra.adjoin Fq {algebraMap _ F (pole Fq v)}) (fieldAdjoinPole Fq v) :=
  (Subalgebra.inclusion <| algebra_adjoin_le_adjoin _ {((algebraMap _ _) _)}).toRingHom.toAlgebra

set_option backward.isDefEq.respectTransparency false in
instance : IsFractionRing Fq[π] (fieldAdjoinPole Fq v) := by
  rw [IsFractionRing.isFractionRing_iff_of_base_ringEquiv (fieldAdjoinPole Fq v)
    (Algebra.RingHom.adjoinAlgebraMapEquiv (A := Fq) (C := F) (pole Fq v))]
  convert algebraAdjoinAdjoin.instIsFractionRingSubtypeMemSubalgebraAdjoinAdjoin Fq
      {(algebraMap (coeffRing Fq v) F) (pole Fq v)}
  rw [Algebra.compHom_algebraMap_eq _ (Algebra.RingHom.adjoinAlgebraMapEquiv (A := Fq)
    (C := F) (pole Fq v)).toRingHom]
  simp [RingHom.comp_assoc]
  rfl

instance : IsScalarTower Fq[π] (fieldAdjoinPole Fq v) F := inferInstance

def RatFunc.ringEquiv_fieldAdjoinPole : RatFunc Fq ≃+* (fieldAdjoinPole Fq v) :=
  IsFractionRing.ringEquivOfRingEquiv (Polynomial.algEquiv_adjoinPole Fq v).toRingEquiv

end Polynomial

section integralClosure

open coeffRing Algebra

local notation "π" => (coeffRing.pole Fq v)

variable {Γ' : Type*} [LinearOrderedCommGroupWithZero Γ'] [v.ExistsPole (coeffRing Fq v)]
  (w : ValuativeRel F) [IsTrivialOn Fq w.valuation] [w.IsRankLeOne] [w.IsDiscrete] [w.IsNontrivial]

example [hwv : Fact ¬ Compatible v] :
    Fq[(π : F)].toSubring ≤ w.valuation.valuationSubring.toSubring := by
  letI S' : Subalgebra Fq F := { w.valuation.valuationSubring with
    algebraMap_mem' r := by simp }
  apply Algebra.adjoin_singleton_le (S := S')
  simp [S', (pole Fq v).prop w hwv.out]

-- TODO : Unify the next two proofs with ProductFormula. (example above + integral closure.)
lemma val_le_one_of_not_isEquiv [hwv : Fact ¬ Compatible v]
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
  exact (pole Fq v).prop w hwv.out

-- TODO: see above
omit [ValuativeRel.IsNontrivial F] in
theorem integralClosure_adjoinPole_le_valuationSubring [hwv : Fact ¬ Compatible v] :
    (integralClosure Fq[π] F).toSubring ≤ w.valuation.valuationSubring.toSubring := by
  obtain ⟨hwv⟩ := hwv
  -- rw [Subring.integralClosure_le_iff]
  -- intro y
  -- simp only [Subalgebra.algebraMap_apply, ValuationSubring.mem_toSubring]
  -- rw [show
  --     ((algebraMap (↥Fq[π]) F) y ∈ (ValuativeRel.valuation F).valuationSubring) =
  --       ((ValuativeRel.valuation F) ((algebraMap (↥Fq[π]) F) y) ≤ 1)
  --     from rfl]
  -- apply val_le_one_of_not_isEquiv
  -- apply Fqx_le_valuationSubring Fq x S
  -- aesop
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
  replace heq : eval₂ (algebraMap (↥Fq[π]) F) x p.eraseLead =
    - (algebraMap (↥Fq[π]) F) p.leadingCoeff * x ^ p.natDegree := by grind
  replace heq := congr(w.valuation _ $heq)
  simp [Monic.leadingCoeff hpm] at heq
  obtain hle := valuation_aeval_le_valuation_X_pow_natDegree_of_one_lt_valuation_X Fq[π]
    F x h (by
      intro a ha
      sorry) (p := p.eraseLead)
  -- TODO golf?
  simp only [aeval, aevalEquiv, Equiv.coe_fn_mk, eval₂AlgHom_apply, Algebra.toRingHom_ofId, heq,
    pow_le_pow_iff_right₀ h] at hle
  replace hle := le_trans hle (p.eraseLead_natDegree_le)
  grind

variable [hwv : Fact (¬ Compatible v)]

open Set

attribute [-instance] IsIntegralClosure.of_isIntegrallyClosed

instance : Algebra Fq (valuationSubring w.valuation) :=
    RingHom.toAlgebra <| (algebraMap Fq F).codRestrict (valuationSubring w.valuation) (by simp)

instance : IsScalarTower Fq w.valuation.valuationSubring F :=
  IsScalarTower.of_algebraMap_eq (congrFun rfl)

theorem pole_mem_R : (pole Fq v).val ∈ (integralClosure Fq[π] F) := by
  simp only [mem_integralClosure_iff]
  change IsIntegral (Algebra.adjoin Fq {(pole Fq v)})
    (algebraMap _ F (algebraMap _ (coeffRing Fq v) (⟨(pole Fq v),
    Algebra.self_mem_adjoin_singleton Fq (pole Fq v)⟩
    : (Algebra.adjoin Fq {(pole Fq v)}))))
  exact isIntegral_algebraMap

-- When using `(integralClosure Fq[π] F)`, everything breaks - almost all associated
-- instances fail to synthesize.
def R : Subring F := (integralClosure Fq[π] F).toSubring

local instance : Algebra Fq (integralClosure Fq[π] F) := (integralClosure Fq[π] F).algebra'

-- TODO: change hypotheses
-- def g (w : ValuativeRel F) [IsTrivialOn Fq w.valuation]
--     [w.IsRankLeOne] [w.IsDiscrete] (hwv : ¬ Compatible v) :
--     (integralClosure Fq[π] F) →+* w.valuation.valuationSubring where
--   toFun x := ⟨x, integralClosure_adjoinPole_le_valuationSubring Fq v w hwv (SetLike.coe_mem x)⟩
--   map_one' := rfl
--   map_mul' x y := by simp
--   map_zero' := rfl
--   map_add' x y := by simp

instance : IsScalarTower Fq (integralClosure Fq[π] F) F := .of_algebraMap_eq (congrFun rfl)

variable [Algebra (RatFunc Fq) F] [FunctionField Fq F] [IsScalarTower Fq (RatFunc Fq) F]
  [IsTrivialOn Fq v]

local instance : FiniteDimensional (fieldAdjoinPole Fq v) F :=
  FunctionField.finiteDimensional_of_adjoin_transcendental
    (Polynomial.transcendental_algebraMap_pole _ _)

local instance : Algebra.IsAlgebraic Fq[π] F :=
  have := IsLocalization.isAlgebraic (fieldAdjoinPole Fq v) (nonZeroDivisors Fq[π])
  Algebra.IsAlgebraic.trans Fq[π] (fieldAdjoinPole Fq v) F

instance : IsFractionRing (integralClosure Fq[π] F) F :=
  integralClosure.isFractionRing_of_algebraic (by simp)

local instance : Algebra (integralClosure Fq[π] F) w.valuation.valuationSubring :=
  RingHom.toAlgebra (Subring.inclusion (integralClosure_adjoinPole_le_valuationSubring Fq v w))

local instance : IsScalarTower (integralClosure Fq[π] F) w.valuation.valuationSubring F :=
  IsScalarTower.of_algebraMap_smul fun _ ↦ congrFun rfl

instance : IsRankOneDiscrete (ValuativeRel.valuation F) :=
  by apply ValuativeRel.valuation_isRankOneDiscrete

instance : IsDiscreteValuationRing ↥(ValuativeRel.valuation F).valuationSubring := by
  exact valuationSubring_isDiscreteValuationRing (ValuativeRel.valuation F)

def 𝔭 (w : ValuativeRel F) [IsTrivialOn Fq w.valuation]
    [w.IsRankLeOne] [w.IsDiscrete] [w.IsNontrivial] [hwv : Fact ¬v.Compatible] :
    IsDedekindDomain.HeightOneSpectrum (integralClosure Fq[π] F) :=
  comapMaximalIdeal (integralClosure Fq[π] F) w.valuation.valuationSubring
  (comap_maximalIdeal_ne_bot_of_DVR _ _ F)

instance : IsDedekindDomain Fq[π] :=
  IsDedekindDomain.of_ringEquiv (Polynomial.algEquiv_adjoinPole Fq v).symm.toRingEquiv

instance [Algebra.IsSeparable (fieldAdjoinPole Fq v) F] :
    IsDedekindDomain (integralClosure Fq[π] F) :=
  integralClosure.isDedekindDomain Fq[π] (fieldAdjoinPole Fq v) F

variable [Algebra.IsSeparable (fieldAdjoinPole Fq v) F]

open Localization ValuationSubring

local notation "R_𝔭" => valuationSubringAtPrime F (𝔭 Fq v w)

theorem ValuationSubring.localization_at_𝔭_eq_valuationSubring :
    R_𝔭 = w.valuation.valuationSubring := by
  apply valuationSubringAtPrime_comapMaximalIdeal_eq
  exact IsDiscreteValuationRing.not_a_field ↥(ValuativeRel.valuation F).valuationSubring

-- Do we want to change all of this in terms of compatible? I don't think so since these
-- are not refering to a general valuativeRel. We would have to write something like
-- theorem prime_not_compatible (p : IsDedekindDomain.HeightOneSpectrum (integralClosure Fq[π] F)) :
--     ¬ IsCompatible v (wr := ValuativeRel.ofValuation (p.valuation F)) := by
-- which is a bit more awkward to use.

theorem IsEquiv_val_R_p_w : IsEquiv (R_𝔭).valuation w.valuation :=
  (isEquiv_iff_valuationSubring _ _).mpr (by simpa using
    (localization_at_𝔭_eq_valuationSubring Fq v w))

theorem IsEquiv_val_R_p_val_p :
  IsEquiv (R_𝔭).valuation ((𝔭 Fq v w).valuation F) :=
  (isEquiv_iff_valuationSubring _ _).mpr
    (by simpa using valuationSubringAtPrime_eq_valuationSubring ..)

theorem IsEquiv_w_val_p : IsEquiv w.valuation ((𝔭 Fq v w).valuation F) :=
  IsEquiv.trans (IsEquiv_val_R_p_w Fq v w).symm (IsEquiv_val_R_p_val_p Fq v w)

theorem prime_not_IsEquiv (p : IsDedekindDomain.HeightOneSpectrum (integralClosure Fq[π] F)) :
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
  [v.ExistsPole (coeffRing Fq v)] [Algebra.IsSeparable (↥(fieldAdjoinPole Fq v)) F]

open Algebra
local notation "π" => (coeffRing.pole Fq v)

local instance (p : IsDedekindDomain.HeightOneSpectrum (integralClosure Fq[π] F)) :
    (⟦p.valuation F⟧ : Quotient Valuation.setoidIsEquiv).out.IsRankOneDiscrete :=
  IsEquiv.isRankOneDiscrete
    ((Quotient.mk_out (s := Valuation.setoidIsEquiv) (p.valuation F) :
      Valuation.IsEquiv (⟦(p.valuation F)⟧.out) (p.valuation F))).symm (by infer_instance)

section integralClosure

local instance : Algebra Fq (integralClosure Fq[π] F) := (integralClosure Fq[π] F).algebra'

instance (p : HeightOneSpectrum (integralClosure Fq[π] F)) : IsTrivialOn Fq (p.valuation F) := by
  apply IsTrivialOn.of_le_one
  intro x
  rw [IsScalarTower.algebraMap_apply Fq (integralClosure Fq[π] F) F]
  apply IsDedekindDomain.HeightOneSpectrum.valuation_le_one

/- def valuation_equiv_primes :
    {w : Quotient Valuation.setoidIsEquiv // w.out.IsRankOneDiscrete ∧
      (IsTrivialOn Fq w.out) ∧ w ≠ ⟦v⟧} ≃
        IsDedekindDomain.HeightOneSpectrum (integralClosure Fq[π] F) where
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
    {w : ValuativeRel F // IsTrivialOn Fq w.valuation ∧ w.IsRankLeOne ∧ w.IsDiscrete
    ∧ w.IsNontrivial ∧ ¬ Compatible v} ≃
      IsDedekindDomain.HeightOneSpectrum (integralClosure Fq[π] F) where
  toFun := fun ⟨w, ht, hrk, hd, hnt, hwv⟩ ↦ 𝔭 Fq v w (hwv := ⟨hwv⟩)
  invFun p := ⟨ValuativeRel.ofValuation (p.valuation F),
      (ValuativeRel.isEquiv_ofValuation (p.valuation F)).isTrivialOn inferInstance,
      inferInstance, inferInstance, inferInstance, fun h ↦ prime_not_IsEquiv Fq v p
        (IsEquiv.trans (ValuativeRel.isEquiv_ofValuation (p.valuation F))
        (@ValuativeRel.isEquiv _ _ (ValuativeRel.ofValuation (p.valuation F)) _ _ _ _ _ _ _ _))⟩
  left_inv := fun ⟨w, ht, hrk, hd, hnt, hwv⟩ ↦ by
    simp only [Subtype.mk.injEq]
    ext x y
    have : Fact ¬v.Compatible := ⟨hwv⟩
    rw [(Compatible.ofValuation ((𝔭 Fq v w).valuation F)).vle_iff_le, w.valuation.vle_iff_le]
    exact iff_comm.mp (IsEquiv_w_val_p Fq v w x y)
  right_inv p := by
    ext x
    simp only [← intValuation_lt_one_iff_mem, ← valuation_of_algebraMap (K := F)]
    let := (ValuativeRel.ofValuation (p.valuation F))
    have : Fact ¬v.Compatible :=
      ⟨(fun h ↦ prime_not_IsEquiv Fq v p
          ((ValuativeRel.isEquiv_ofValuation (p.valuation F)).trans
          (@ValuativeRel.isEquiv _ _
            (.ofValuation (p.valuation F)) _ _ _ _ _ _ _ _)))⟩
    have heq : (p.valuation F).IsEquiv
      ((𝔭 Fq v (ValuativeRel.ofValuation (p.valuation F))).valuation F) := by
      apply IsEquiv.trans (ValuativeRel.isEquiv_ofValuation (p.valuation F))
        (IsEquiv_w_val_p Fq v (ValuativeRel.ofValuation (p.valuation F)))
    rw [isEquiv_iff_val_lt_one.mp heq]

theorem coeffRing_eq_R : (integralClosure Fq[π] F).toSubring = (coeffRing Fq v).toSubring := by
  have heq : (⨅ v' : IsDedekindDomain.HeightOneSpectrum (integralClosure Fq[π] F),
      (subalgebra.ofField F _ v'.asIdeal.primeCompl_le_nonZeroDivisors).toSubring)
      = (⊥ : Subalgebra (integralClosure Fq[π] F) F).toSubring := by
    ext x
    simp [← IsDedekindDomain.HeightOneSpectrum.iInf_localization_eq_bot (integralClosure Fq[π] F) F]
  rw [← Algebra.toSubring_bot _ ((integralClosure Fq[π] F).toSubring), ← heq,
    coeffRing_toSubring_eq_iInf]
  symm
  apply Equiv.iInf_congr (valuativeRel_equiv_primes Fq v) (fun ⟨w, hD, ht, hnt, hw1, hw2⟩ ↦ ?_)
  have : Fact ¬v.Compatible := ⟨by simpa [Quotient.eq_mk_iff_out] using hw2⟩
  simp [← localization_at_𝔭_eq_valuationSubring Fq v w, valuativeRel_equiv_primes,
    valuationSubringAtPrime]

theorem coeffRing_eq_integralClosure :
    (coeffRing Fq v) = (integralClosure Fq[π] F).restrictScalars Fq :=
  (Subalgebra.toSubring_injective (coeffRing_eq_R Fq v).symm)

instance inst_isIntegralClosure : IsIntegralClosure (coeffRing Fq v) Fq[π] F := by
  change IsIntegralClosure (coeffRing Fq v).toSubring Fq[π].toSubring F
  rw [← coeffRing_eq_R Fq v]
  apply integralClosure.isIntegralClosure

end integralClosure

local instance : FiniteDimensional (fieldAdjoinPole Fq v) F :=
  FunctionField.finiteDimensional_of_adjoin_transcendental
    (Polynomial.transcendental_algebraMap_pole _ _)

instance coeffRing_isDedekindDomain : IsDedekindDomain (coeffRing Fq v) :=
  IsIntegralClosure.isDedekindDomain Fq[π] (fieldAdjoinPole Fq v) F (coeffRing Fq v)

lemma IsCoeffRing.isDedekindDomain (A : Type u) [CommRing A]
    [Algebra A F] [FaithfulSMul A F] [IsCoeffRing Fq v A] : IsDedekindDomain A :=
  IsDedekindDomain.of_ringEquiv (isCoeffRingEquivCoeffRing Fq v A)

theorem IsCoeffRing.isDomain [IsRankOneDiscrete v] (A : Type u) [CommRing A] [Algebra A F]
    [FaithfulSMul A F] [IsCoeffRing Fq v A] : IsDomain A :=
  (IsCoeffRing.isDedekindDomain Fq v A).toIsDomain

-- X: For me `IsIntegralClosure.isIntegral_algebra _ F` is a bit faster.
instance : Algebra.IsIntegral ↥Fq[π] ↥(coeffRing Fq v) :=
  -- IsIntegralClosure.isIntegral_algebra _ F -- slower?
  Algebra.isIntegral_def.mpr fun x ↦ IsIntegralClosure.isIntegral _ F x

instance inst_isAlgebraic :
    Algebra.IsAlgebraic Fq[π] (coeffRing Fq v) := Algebra.IsIntegral.isAlgebraic

open Polynomial

instance : EuclideanDomain ↥Fq[π] :=
  EuclideanDomain.of_ringEquiv (S := Fq[X]) (Polynomial.algEquiv_adjoinPole Fq v).symm

variable [Finite Fq]
-- Fintype.ofFinite Fq
def abv : AbsoluteValue ↥Fq[π] ℤ where
  toFun r  := @cardPowDegree _ _ (Fintype.ofFinite Fq)
    ((Polynomial.algEquiv_adjoinPole Fq v).symm r)
  map_mul' := by simp
  nonneg'  := by simp
  eq_zero' := by simp
  add_le' r s := by
    rw [map_add]
    exact AbsoluteValue.add_le (@cardPowDegree _ _ (Fintype.ofFinite Fq))
      ((algEquiv_adjoinPole Fq v).symm r) ((algEquiv_adjoinPole Fq v).symm s)

-- TODO: golf
def habv : (abv Fq v).IsAdmissible (R := Fq[π]) where
  map_lt_map_iff' {r} {s} := by
    simp only [abv, AbsoluteValue.coe_mk, MulHom.coe_mk]
    rw [(@cardPowDegreeIsAdmissible Fq (Fintype.ofFinite Fq) _).map_lt_map_iff']
    rfl -- Missing lemma?
  card x := (@cardPowDegreeIsAdmissible Fq (Fintype.ofFinite Fq) _).card x
  exists_partition' n ε hε {b} hb A := by
    let c := (Polynomial.algEquiv_adjoinPole Fq v).symm b
    have hc : c ≠ 0 := by simp [c, hb]
    let B := (Polynomial.algEquiv_adjoinPole Fq v).symm.toFun.comp A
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
    · exact (AlgEquiv.symm_apply_eq (algEquiv_adjoinPole Fq v)).mpr rfl
    · exact (AlgEquiv.symm_apply_eq (algEquiv_adjoinPole Fq v)).mpr rfl

instance : Infinite ↥Fq[π] := by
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
  exact ClassGroup.fintypeOfAdmissibleOfFinite (fieldAdjoinPole Fq v) F (habv Fq v)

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

local notation "π" => (coeffRing.pole Fq v)
open Algebra

variable {Fq v} in
instance inst_isFractionRing [v.ExistsPole (coeffRing Fq v)]
    [Algebra.IsSeparable (fieldAdjoinPole Fq v) F] : IsFractionRing (coeffRing Fq v) F :=
  letI : FiniteDimensional (↥(fieldAdjoinPole Fq v)) F :=
    instFiniteDimensionalSubtypeMemIntermediateFieldFieldAdjoinPoleWithZeroMultiplicativeInt Fq v
  IsIntegralClosure.isFractionRing_of_finite_extension
    Fq[π] (fieldAdjoinPole Fq v) F (coeffRing Fq v)

theorem IsCoeffRing.isFractionRing [v.ExistsPole (coeffRing Fq v)]
    [Algebra.IsSeparable (fieldAdjoinPole Fq v) F] : IsFractionRing A F := by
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

open WithZero IsDedekindDomain coeffRing Algebra

variable (Fq : Type*) [Field Fq] {F : Type u} [Field F] (v : Valuation F ℤᵐ⁰)
variable [Finite Fq] [Algebra Fq F] [Algebra (RatFunc Fq) F] [FunctionField Fq F]
    [IsScalarTower Fq (RatFunc Fq) F] --[v.IsRankOneDiscrete]
    [v.ExistsPole (coeffRing Fq v)] [Algebra.IsSeparable (fieldAdjoinPole Fq v) F]

local notation "π" => (coeffRing.pole Fq v)

instance : Algebra Fq[π] (integralClosure Fq[π] F) := (integralClosure Fq[π] F).algebra

attribute [-instance] Subalgebra.instSMulSubtypeMem -- This instance is quite problematic..

-- The instance search situation here got way worse with the update.

instance : Algebra (↥Fq[π]) (↥(integralClosure Fq[π] F)) :=
  Subalgebra.algebra _

instance : Monoid ↥(integralClosure (↥Fq[π]) F) :=
  SubmonoidClass.toMonoid (integralClosure (↥Fq[π]) F)

instance : IsScalarTower Fq[π] (integralClosure Fq[π] F) F :=
  IsScalarTower.subalgebra' (↥Fq[π]) F F (integralClosure (↥Fq[π]) F)

instance : FaithfulSMul Fq[π] (integralClosure Fq[π] F) :=
  FaithfulSMul.tower_bot Fq[π] (integralClosure Fq[π] F) F

instance : AddCommMonoid ↥(integralClosure (↥Fq[π]) F) :=
  AddSubmonoidClass.toAddCommMonoid (integralClosure (↥Fq[π]) F)

instance :  Module.IsTorsionFree (↥Fq[π]) F :=
  FaithfulSMul.to_isTorsionFree (↥Fq[π]) F

instance : Module ↥Fq[π] ↥(integralClosure (↥Fq[π]) F) :=
  Algebra.toModule

instance : Module.IsTorsionFree ↥Fq[π] ↥(integralClosure (↥Fq[π]) F) :=
  Subalgebra.instIsTorsionFree (integralClosure (↥Fq[π]) F)

open coeffRing Polynomial

-- TODO: reorganize variables
omit [Algebra (RatFunc Fq) F] [FunctionField Fq F] [IsScalarTower Fq (RatFunc Fq) F]
  [Algebra.IsSeparable (↥(fieldAdjoinPole Fq v)) F] in
lemma prime_pole : Prime (⟨coeffRing.pole Fq v,
    Algebra.self_mem_adjoin_singleton Fq (pole Fq v)⟩ : Fq[π]) := by
  let x := algEquivOfTranscendental (R := Fq) (pole Fq v) (transcendental_pole Fq v)
    Polynomial.X
  have hx : Prime x := (MulEquiv.prime_iff (algEquivOfTranscendental Fq (pole Fq v)
    (transcendental_pole Fq v))).mpr prime_X
  convert hx
  rw [algEquivOfTranscendental_apply_X Fq (pole Fq v) (transcendental_pole Fq v)]

omit [Algebra (RatFunc Fq) F] [FunctionField Fq F] [IsScalarTower Fq (RatFunc Fq) F]
  [Algebra.IsSeparable (↥(fieldAdjoinPole Fq v)) F] in
lemma prime_pole_sub_C (c : Fq) : Prime (⟨coeffRing.pole Fq v - (algebraMap Fq _ c), by
    have := Polynomial.aeval_mem_adjoin_singleton Fq (p := X - (algebraMap Fq _ c)) (pole Fq v)
    simpa using this⟩ : Fq[π]) := by
  let x := algEquivOfTranscendental (R := Fq) (pole Fq v) (transcendental_pole Fq v)
    (Polynomial.X - (C c))
  have hx : Prime x := (MulEquiv.prime_iff (algEquivOfTranscendental Fq (pole Fq v)
    (transcendental_pole Fq v))).mpr (prime_X_sub_C c)
  convert hx
  simp

instance : Nontrivial (HeightOneSpectrum Fq[π]) where
  exists_pair_ne := by
    let P := HeightOneSpectrum.ofPrime (Ideal.prime_span_singleton_iff.mpr (prime_pole Fq v))
    use P, (HeightOneSpectrum.ofPrime
      (Ideal.prime_span_singleton_iff.mpr (prime_pole_sub_C Fq v 1)))
    simp only [HeightOneSpectrum.ofPrime, map_one, ne_eq, HeightOneSpectrum.mk.injEq, P]
    intro h
    apply Ideal.IsPrime.one_notMem P.isPrime
    let p : Fq[π] := ⟨pole Fq v, Algebra.self_mem_adjoin_singleton Fq (pole Fq v)⟩
    let p1 : Fq[π] := ⟨pole Fq v - 1, by
      have := Polynomial.aeval_mem_adjoin_singleton Fq (p := X - 1) (pole Fq v)
      simpa using this⟩
    have hsub : p - p1 = 1 := by simp [Subtype.ext_iff, p, p1]
    simp only [← hsub, HeightOneSpectrum.ofPrime_asIdeal, P]
    exact Ideal.sub_mem _ (Ideal.mem_span_singleton_self p) (h ▸ Ideal.mem_span_singleton_self p1)

variable [Algebra (RatFunc Fq) F] [FunctionField Fq F] [IsScalarTower Fq (RatFunc Fq) F]
  [Algebra.IsSeparable (fieldAdjoinPole Fq v) F]

instance : Nontrivial (HeightOneSpectrum (coeffRing Fq v)) :=
  Algebra.IsIntegral.nontrivial_heightOneSpectrum Fq[π] (coeffRing Fq v)

/- omit [Algebra (RatFunc Fq) F] [FunctionField Fq F] [IsScalarTower Fq (RatFunc Fq) F]
  [Algebra.IsSeparable (↥(fieldAdjoinPole Fq v)) F] -/
set_option linter.unusedSectionVars false in -- TODO: remove
theorem IsCoeffRing.nontrivial_heightOneSpectrum (A : Type u) [CommRing A] [Algebra A F]
    [FaithfulSMul A F] [IsCoeffRing Fq v A] : Nontrivial (HeightOneSpectrum A) :=
  HeightOneSpectrum.RingEquiv.nontrivial_heightOneSpectrum (isCoeffRingEquivCoeffRing Fq v A)
  -- TODO: wrong namespace

end HeightOneSpectrum

--#lint
