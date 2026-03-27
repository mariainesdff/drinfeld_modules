/-
Copyright (c) 2026 María Inés de Frutos-Fernández, Xavier Généreux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: María Inés de Frutos-Fernández, Xavier Généreux
-/
import DrinfeldModules.CoeffRing.Defs
import DrinfeldModules.ForMathlib.Algebra.Algebra.Subalgebra.Lattice
import DrinfeldModules.ForMathlib.FieldTheory.RatFunc.AsPolynomial
import DrinfeldModules.ForMathlib.FieldTheory.RatFunc.Basic
import Mathlib.NumberTheory.RatFunc.Ostrowski
import DrinfeldModules.ForMathlib.NumberTheory.FunctionField.Rosen.PrimeDegreeFinite
import DrinfeldModules.ForMathlib.RingTheory.ClassGroup
import DrinfeldModules.ForMathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import DrinfeldModules.ForMathlib.RingTheory.RingHom
import DrinfeldModules.ForMathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.NumberTheory.ClassNumber.AdmissibleCardPowDegree
import Mathlib.NumberTheory.ClassNumber.Finite
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.Adjoin.Singleton

universe u

section Polynomial

open IsDedekindDomain.HeightOneSpectrum Polynomial WithZero

variable (Fq : Type*) [Field Fq] (F : Type u) [Field F] [Finite Fq] [DecidableEq (RatFunc Fq)]

-- TODO: golf
lemma RatFunc.denom_eq_one_of_mem_coeffRing (B : Type*) [CommRing B] [Algebra B (RatFunc Fq)]
    (hB : ∀ (x : B), algebraMap _ _ x ∈ coeffRing Fq (FunctionField.inftyValuation Fq)) :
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
  use b, mp.valuation _
  rw [← RatFunc.num_div_denom ((algebraMap B (RatFunc Fq)) b), Valuation.map_div, div_eq_mul_inv]
  have : 1 ≤ mp.valuation _ ((algebraMap _ (RatFunc Fq)) ((algebraMap B (RatFunc Fq)) b).num) := by
    rw [← not_lt, valuation_lt_one_iff_dvd, hmp, span_singleton_dvd_span_singleton_iff_dvd]
    exact fun this ↦ Irreducible.not_isUnit hp_irred
      (IsCoprime.isUnit_of_dvd' (RatFunc.isCoprime_num_denom _) this hp_dvd)
  rw [eq_of_le_of_ge (valuation_le_one mp _) this, one_mul,
    one_lt_inv₀ (by simp [Valuation.pos_iff, hb0]), valuation_lt_one_iff_dvd, hmp,
    span_singleton_dvd_span_singleton_iff_dvd]
  exact ⟨inferInstance, inferInstance,
    RatFunc.adicValuation_not_isEquiv_infty_valuation mp, hp_dvd⟩

-- TODO: golf
theorem polynomial_isCoeffRing : IsCoeffRing Fq (FunctionField.inftyValuation Fq) Fq[X] where
  reg p w hw htw hwv := by
    have : Fintype Fq := Fintype.ofFinite Fq
    obtain ⟨u, hu, _⟩ := RatFunc.valuation_isEquiv_adic_of_not_isEquiv_infty hwv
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

open Function IntermediateField IsDedekindDomain.HeightOneSpectrum Multiplicative
  Polynomial Set Valuation WithZero

--`Type u` is needed
variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] (Fq : Type*) [Field Fq]
  {F : Type u} [Field F] (v : Valuation F Γ) [Algebra Fq F]

section pole

set_option backward.isDefEq.respectTransparency false

variable [IsTrivialOn Fq v] [p : v.ExistsPole (coeffRing Fq v)]

open coeffRing Algebra

-- TODO: golf
lemma Polynomial.aeval_pole_injective : Injective (aeval (R := Fq) (pole Fq v)) := by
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
    Injective (aeval (R := Fq) (algebraMap _ F (pole Fq v))).toRingHom := by
  intro a₁ a₂ h
  apply Polynomial.aeval_pole_injective Fq v (FaithfulSMul.algebraMap_injective _ F _)
  simpa [Polynomial.aeval_algebraMap_apply] using h

lemma transcendental_pole : Transcendental Fq (pole Fq v) :=
    transcendental_iff_injective.mpr (Polynomial.aeval_pole_injective ..)

lemma transcendental_algebraMap_pole : Transcendental Fq (algebraMap _ F (pole Fq v)) :=
    transcendental_iff_injective.mpr (Polynomial.aeval_algebraMap_pole_injective _ _)

-- TODO : I think we should have some notation for the pole (say `π`) and then we can just
--   write `Fq[π]`. Hopefully we can also open IntermediateField and write `Fq⟮π⟯`.

/-- The `Fq`-subalgebra of `coeffRing Fq v` obtained by adjoining `pole Fq v`. -/
abbrev adjoinPole : Subalgebra Fq (coeffRing Fq v) := Fq[pole Fq v]

/-- The `Fq`-subextension of `F` obtained by adjoining the image of `pole Fq v`. -/
abbrev fieldAdjoinPole : IntermediateField Fq F :=
  IntermediateField.adjoin Fq {algebraMap (coeffRing Fq v) F (pole Fq v)}

def Polynomial.algEquiv_adjoinPole : Fq[X] ≃ₐ[Fq] (adjoinPole Fq v) :=
  Polynomial.algEquivOfTranscendental Fq _ (transcendental_pole _ _)

instance : Algebra (adjoinPole Fq v) (RatFunc Fq) :=
  ((algebraMap _ _).comp (Polynomial.algEquiv_adjoinPole Fq v).symm.toRingHom).toAlgebra

instance : Algebra (adjoinPole Fq v) (fieldAdjoinPole Fq v) :=
  (RingHom.adjoinAlgebraMapOfAlgebra (pole Fq v)).toAlgebra

instance : Algebra (Fq [algebraMap _ F (pole Fq v)]) (fieldAdjoinPole Fq v) :=
  (Subalgebra.inclusion <| algebra_adjoin_le_adjoin _ {((algebraMap _ _) _)}).toRingHom.toAlgebra

instance : IsFractionRing (adjoinPole Fq v) (fieldAdjoinPole Fq v) := by
  rw [IsFractionRing.isFractionRing_iff_of_base_ringEquiv (fieldAdjoinPole Fq v)
    (Algebra.RingHom.adjoinAlgebraMapEquiv (A := Fq) (C := F) (pole Fq v))]
  convert algebraAdjoinAdjoin.instIsFractionRingSubtypeMemSubalgebraAdjoinAdjoin Fq
      {(algebraMap (coeffRing Fq v) F) (pole Fq v)}
  rw [Algebra.compHom_algebraMap_eq _ (Algebra.RingHom.adjoinAlgebraMapEquiv (A := Fq)
    (C := F) (pole Fq v)).toRingHom]
  simp [RingHom.comp_assoc]
  rfl

instance : IsScalarTower (adjoinPole Fq v) (fieldAdjoinPole Fq v) F := inferInstance

def RatFunc.ringEquiv_fieldAdjoinPole : RatFunc Fq ≃+* (fieldAdjoinPole Fq v) :=
  IsFractionRing.ringEquivOfRingEquiv (Polynomial.algEquiv_adjoinPole Fq v).toRingEquiv

end pole

section integralClosure

set_option backward.isDefEq.respectTransparency false

open coeffRing

variable [v.ExistsPole (coeffRing Fq v)] (w : Valuation F Γ) [w.IsRankOneDiscrete]
  [IsTrivialOn Fq w]

lemma val_le_one_of_not_isEquiv (hw : ¬w.IsEquiv v)
    (x : Algebra.adjoin Fq {(pole Fq v).val}) :
    w ((Algebra.adjoin Fq {(pole Fq v).val}).val.toRingHom x) ≤ 1 := by
  obtain ⟨p, hp⟩ := by simpa only
    [Algebra.adjoin_singleton_eq_range_aeval, AlgHom.mem_range] using x.2
  change w (x : F) ≤ 1
  simp only [← hp, Polynomial.aeval_def, Polynomial.eval₂_def]
  apply Valuation.map_sum_le _ (fun n hn ↦ ?_)
  rw [Valuation.map_mul, Valuation.map_pow]
  simp only [IsTrivialOn.eq_one _ (Polynomial.mem_support_iff.mp hn), one_mul]
  exact pow_le_one₀ zero_le' ((pole Fq v).prop w hw)

theorem integralClosure_adjoinPole_le_valuationSubring (hw : ¬w.IsEquiv v) :
    (integralClosure (adjoinPole Fq v) F).toSubring ≤ w.valuationSubring.toSubring := by
  intro x hx
  simp only [ValuationSubring.mem_toSubring, mem_valuationSubring_iff]
  obtain ⟨p, hpm, heq⟩ := hx
  have hdeg : 1 ≤ p.natDegree := by
    by_contra!
    simp only [Nat.lt_one_iff, Polynomial.natDegree_eq_zero] at this
    obtain ⟨a, rfl⟩ := this
    aesop
  by_contra!
  rw [← Polynomial.eraseLead_add_C_mul_X_pow p, eval₂_add, eval₂_mul, eval₂_C, eval₂_X_pow] at heq
  replace heq : eval₂ (algebraMap (↥(adjoinPole Fq v)) F) x p.eraseLead =
    - (algebraMap (↥(adjoinPole Fq v)) F) p.leadingCoeff * x ^ p.natDegree := by grind
  replace heq := congr(w $heq)
  simp [Monic.leadingCoeff hpm] at heq
  obtain hle := valuation_aeval_le_valuation_X_pow_natDegree_of_one_lt_valuation_X (adjoinPole Fq v)
    (Γ := Γ) F x this (by aesop) (p := p.eraseLead)
  -- TODO golf?
  simp only [aeval, aevalEquiv, Equiv.coe_fn_mk, eval₂AlgHom_apply, Algebra.toRingHom_ofId, heq,
    pow_le_pow_iff_right₀ this] at hle
  replace hle := le_trans hle (p.eraseLead_natDegree_le)
  grind

variable (hw : ¬w.IsEquiv v)

open Set

attribute [-instance] IsIntegralClosure.of_isIntegrallyClosed

instance : Algebra Fq (valuationSubring w) :=
    RingHom.toAlgebra <| (algebraMap Fq F).codRestrict (valuationSubring w) (by simp)

instance : IsScalarTower Fq w.valuationSubring F :=
  IsScalarTower.of_algebraMap_eq (congrFun rfl)

theorem pole_mem_R : (pole Fq v).val ∈ (integralClosure (adjoinPole Fq v) F) := by
  simp only [adjoinPole, mem_integralClosure_iff]
  change IsIntegral (Algebra.adjoin Fq {(pole Fq v)})
    (algebraMap _ F (algebraMap _ (coeffRing Fq v) (⟨(pole Fq v),
    Algebra.self_mem_adjoin_singleton Fq (pole Fq v)⟩
    : (Algebra.adjoin Fq {(pole Fq v)}))))
  exact isIntegral_algebraMap

-- TODO : Check why we need this?
-- When using `(integralClosure (adjoinPole Fq v) F)`, everything breaks - almost all associated
-- instances fail to synthesize.
def R : Subring F := (integralClosure (adjoinPole Fq v) F).toSubring

local instance : Algebra Fq (R Fq v) := (integralClosure (adjoinPole Fq v) F).algebra'

def g : R Fq v →+* w.valuationSubring where
  toFun x := ⟨x, integralClosure_adjoinPole_le_valuationSubring Fq v w hw (SetLike.coe_mem x)⟩
  map_one' := rfl
  map_mul' x y := by simp
  map_zero' := rfl
  map_add' x y := by simp

instance : IsScalarTower Fq (R Fq v) F := IsScalarTower.of_algebraMap_eq (congrFun rfl)

variable [Algebra (RatFunc Fq) F] [FunctionField Fq F] [IsScalarTower Fq (RatFunc Fq) F]
  [IsTrivialOn Fq v]

local instance : FiniteDimensional (fieldAdjoinPole Fq v) F :=
  FunctionField.finiteDimensional_of_transcendental (transcendental_algebraMap_pole _ _)

local instance : Algebra.IsAlgebraic (adjoinPole Fq v) F :=
  have := IsLocalization.isAlgebraic (fieldAdjoinPole Fq v) (nonZeroDivisors (adjoinPole Fq v))
  Algebra.IsAlgebraic.trans (adjoinPole Fq v) (fieldAdjoinPole Fq v) F

instance : IsFractionRing (R Fq v) F := integralClosure.isFractionRing_of_algebraic (by simp)

open IsLocalRing in
theorem 𝔭_ne_bot : (RingHom.ker ((residue w.valuationSubring).comp (g Fq v w hw))) ≠ ⊥ := by
  by_contra! hinj
  rw [← RingHom.injective_iff_ker_eq_bot] at hinj
  let f := IsFractionRing.lift (A := (R Fq v)) hinj (K := F)
  have hFin : FiniteDimensional Fq (ResidueField (w.valuationSubring)) :=
    have : IsTrivialOn Fq w.valuationSubring.valuation := by
      apply IsEquiv.isTrivialOn (v₁ := w) (by grind only [isEquiv_valuation_valuationSubring])
        (inferInstance)
    sorry --FunctionField.residueField_finite (w.valuationSubring)
  have : ¬ Algebra.IsAlgebraic Fq F := by
    refine Algebra.transcendental_iff_not_isAlgebraic.mp ?_
    use (algebraMap _ _ (RatFunc.X : RatFunc Fq))
    exact (transcendental_algebraMap_iff (FaithfulSMul.algebraMap_injective (RatFunc Fq) F)).mpr
      RatFunc.transcendental_X
  apply this (@Algebra.IsAlgebraic.of_finite _ _ _ _ _ _ ?_)
  let : Algebra F (ResidueField (w.valuationSubring)) := f.toAlgebra
  have : IsScalarTower Fq F (ResidueField (w.valuationSubring)) := by
    apply IsScalarTower.of_algebraMap_eq
    intro a
    rw [RingHom.algebraMap_toAlgebra f, IsScalarTower.algebraMap_apply _ (R Fq v) F _,
      IsFractionRing.lift_algebraMap]
    rfl -- TODO?: add a lemma for this
  exact FiniteDimensional.left Fq F (ResidueField w.valuationSubring)

def 𝔭 : IsDedekindDomain.HeightOneSpectrum (R Fq v) where
  asIdeal := (RingHom.ker ((IsLocalRing.residue w.valuationSubring).comp (g Fq v w hw)))
  isPrime :=
    have := RingHom.ker_isPrime (IsLocalRing.residue (w.valuationSubring))
    Ideal.comap_isPrime (g Fq v w hw) (RingHom.ker (IsLocalRing.residue w.valuationSubring))
  ne_bot := 𝔭_ne_bot _ _ _ _

instance : IsDedekindDomain (adjoinPole Fq v) :=
  IsDedekindDomain.of_ringEquiv (Polynomial.algEquiv_adjoinPole Fq v).symm.toRingEquiv

instance [Algebra.IsSeparable (fieldAdjoinPole Fq v) F] : IsDedekindDomain (R Fq v) :=
  integralClosure.isDedekindDomain (adjoinPole Fq v) (fieldAdjoinPole Fq v) F

variable [Algebra.IsSeparable (fieldAdjoinPole Fq v) F]

open Localization ValuationSubring

instance : IsDedekindDomain (subalgebra.ofField F _
    (𝔭 Fq v w hw).asIdeal.primeCompl_le_nonZeroDivisors) :=
  IsLocalization.AtPrime.isDedekindDomain (R Fq v) (𝔭 Fq v w hw).asIdeal
  (subalgebra.ofField F _ (𝔭 Fq v w hw).asIdeal.primeCompl_le_nonZeroDivisors)

instance : IsLocalRing (subalgebra.ofField F _
    (𝔭 Fq v w hw).asIdeal.primeCompl_le_nonZeroDivisors) :=
  IsLocalization.AtPrime.isLocalRing (subalgebra.ofField F _
    (𝔭 Fq v w hw).asIdeal.primeCompl_le_nonZeroDivisors) (𝔭 Fq v w hw).asIdeal

def R_𝔭 : ValuationSubring F := .ofSubring
    (subalgebra.ofField F _ (𝔭 Fq v w hw).asIdeal.primeCompl_le_nonZeroDivisors).toSubring (fun x ↦
      by simpa [IsLocalization.IsInteger] using ValuationRing.isInteger_or_isInteger
          (subalgebra.ofField F _ (𝔭 Fq v w hw).asIdeal.primeCompl_le_nonZeroDivisors) x)

instance : Algebra (R Fq v) (R_𝔭 Fq v w hw) :=
  (subalgebra.ofField F _ (𝔭 Fq v w hw).asIdeal.primeCompl_le_nonZeroDivisors).algebra'

instance : IsScalarTower (R Fq v) (R_𝔭 Fq v w hw) F := .of_algebraMap_eq (fun _ ↦ rfl)

instance : FaithfulSMul (R Fq v) (R_𝔭 Fq v w hw) := by
  rw [faithfulSMul_iff_algebraMap_injective]
  obtain h : Function.Injective (algebraMap (R Fq v) F) := IsFractionRing.injective (R Fq v) F
  rw [IsScalarTower.algebraMap_eq _ (R_𝔭 Fq v w hw) _] at h
  simpa [Function.Injective.of_comp_iff (FaithfulSMul.algebraMap_injective (R_𝔭 Fq v w hw) F)]
    using h

instance : IsDedekindDomain (R_𝔭 Fq v w hw) :=
  instIsDedekindDomainSubtypeMemSubalgebraSubringROfFieldPrimeComplAsIdeal𝔭 Fq v w hw

-- We shouldn't need this if we have `IsDedekindDomain`.
instance : Ring.KrullDimLE 1 (R_𝔭 Fq v w hw) :=
  Ring.KrullDimLE.mk₁' (fun _ hbot _ ↦ IsPrime.to_maximal_ideal hbot)

theorem R_𝔭_le_valuationSubring : (R_𝔭 Fq v w hw) ≤ w.valuationSubring := by
  intro x hx
  simp_all only [mem_valuationSubring_iff]
  obtain ⟨a, s, hs, rfl⟩ := hx
  simp only [Ideal.mem_primeCompl_iff, map_mul, map_inv₀] at hs ⊢
  have h1le : 1 ≤ w ((algebraMap (R Fq v) F) s) := by
    apply le_of_eq (Eq.symm _)
    simpa [𝔭, ValuationSubring.valuation_eq_one_iff,
      ← Valuation.IsEquiv.eq_one_iff_eq_one (w.isEquiv_valuation_valuationSubring)] using hs
  have hle1 : w ((algebraMap (R Fq v) F) a) ≤ 1 := by
    obtain ⟨a, ha⟩ := a
    apply integralClosure_adjoinPole_le_valuationSubring Fq v w hw
    simpa using ha
  rw [one_le_val_iff w (by intro h; simp [h] at h1le)] at h1le
  apply mul_le_one' hle1 (by simpa using h1le)

theorem ValuationSubring.localization_at_𝔭_eq_valuationSubring :
    (R_𝔭 Fq v w hw) = w.valuationSubring :=
  eq_of_le_of_ne_top _ (R_𝔭_le_valuationSubring ..)
    (by simpa using IsRankOneDiscrete.instIsNontrivial w)

theorem IsEquiv_val_R_p_w : IsEquiv (R_𝔭 Fq v w hw).valuation w :=
  (isEquiv_iff_valuationSubring _ _).mpr (by simpa using
    (localization_at_𝔭_eq_valuationSubring Fq v w hw))

theorem IsEquiv_val_R_p_val_p : IsEquiv (R_𝔭 Fq v w hw).valuation (valuation F (𝔭 Fq v w hw)) :=
  (isEquiv_iff_valuationSubring _ _).mpr
    (by simpa using ofPrimeOfIsDedekindDomain_eq_valuationSubring ..)

theorem IsEquiv_w_val_p : IsEquiv w (valuation F (𝔭 Fq v w hw)) :=
  IsEquiv.trans (IsEquiv_val_R_p_w Fq v w hw).symm (IsEquiv_val_R_p_val_p Fq v w hw)

theorem prime_not_IsEquiv (p : IsDedekindDomain.HeightOneSpectrum (R Fq v)) :
    ¬ (p.valuation F).IsEquiv v := by
  simp only [isEquiv_iff_val_le_one, not_forall]
  push_neg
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

local instance (p : IsDedekindDomain.HeightOneSpectrum (R Fq v)) :
    (⟦valuation F p⟧ : Quotient Valuation.setoidIsEquiv).out.IsRankOneDiscrete :=
  IsEquiv.isRankOneDiscrete
    ((Quotient.mk_out (s := Valuation.setoidIsEquiv) (valuation F p) :
      Valuation.IsEquiv (⟦(valuation F p)⟧.out) (valuation F p))).symm (by infer_instance)

section integralClosure

local instance : Algebra Fq (R Fq v) := (integralClosure (adjoinPole Fq v) F).algebra'

instance (p : HeightOneSpectrum (R Fq v)) : IsTrivialOn Fq (p.valuation F) := by
  apply IsTrivialOn.of_le_one
  intro x
  rw [IsScalarTower.algebraMap_apply Fq (R Fq v) F]
  apply IsDedekindDomain.HeightOneSpectrum.valuation_le_one

def valuation_equiv_primes :
    {w : Quotient Valuation.setoidIsEquiv // w.out.IsRankOneDiscrete ∧
      (IsTrivialOn Fq w.out) ∧ w ≠ ⟦v⟧} ≃ IsDedekindDomain.HeightOneSpectrum (R Fq v) where
  toFun := fun ⟨w, hD, ht, hw⟩ ↦ (𝔭 Fq v w.out (by simpa [Quotient.eq_mk_iff_out] using hw))
  invFun p := by
    refine ⟨⟦p.valuation F⟧, ?_, ?_ ,?_⟩
    · exact IsEquiv.isRankOneDiscrete
        (Quotient.mk_out (s := Valuation.setoidIsEquiv) (valuation F p)).symm (by infer_instance)
    · exact Valuation.IsEquiv.isTrivialOn
        (Quotient.mk_out (s := Valuation.setoidIsEquiv) (HeightOneSpectrum.valuation F p)).symm
        (by infer_instance)
    · simpa [Quotient.eq_iff_equiv] using prime_not_IsEquiv Fq v p
  left_inv := fun ⟨w, hD, ht, hw⟩ ↦ by
    simpa [Quotient.mk_eq_iff_out] using
      (IsEquiv_w_val_p Fq v w.out (by simpa [Quotient.eq_mk_iff_out] using hw)).symm
  right_inv p := by
    letI := Valuation.IsEquiv.isTrivialOn (A := Fq)
        (Quotient.mk_out (s := Valuation.setoidIsEquiv) (HeightOneSpectrum.valuation F p)).symm
        (by infer_instance)
    simpa using IsDedekindDomain.HeightOneSpectrum.eq_of_valuation_isEquiv_valuation (K := F)
      (Valuation.IsEquiv.trans (IsEquiv_w_val_p Fq v ⟦valuation F p⟧.out
        (fun h ↦ (prime_not_IsEquiv Fq v p) (Valuation.IsEquiv.trans (Setoid.symm
          (Quotient.mk_out (valuation F p))) h))).symm
            (Quotient.mk_out (s := Valuation.setoidIsEquiv) (valuation F p)))

theorem coeffRing_eq_R : R Fq v = (coeffRing Fq v).toSubring := by
  have heq : (⨅ v' : IsDedekindDomain.HeightOneSpectrum (R Fq v),
      (subalgebra.ofField F _ v'.asIdeal.primeCompl_le_nonZeroDivisors).toSubring)
      = (⊥ : Subalgebra (R Fq v) F).toSubring := by
    ext x
    simp [← IsDedekindDomain.HeightOneSpectrum.iInf_localization_eq_bot (R Fq v) F]
  rw [← Subalgebra.bot_toSubring _ (R Fq v), ← heq, coeffRing_toSubring_eq_iInf_quotient]
  symm
  apply Equiv.iInf_congr (valuation_equiv_primes Fq v) (fun ⟨w, hD, ht, hw⟩ ↦ ?_)
  simp [← localization_at_𝔭_eq_valuationSubring Fq v w.out
    (by simpa [Quotient.eq_mk_iff_out] using hw), R_𝔭, valuation_equiv_primes]

theorem coeffRing_eq_integralClosure :
    (coeffRing Fq v) = (integralClosure (adjoinPole Fq v) F).restrictScalars Fq :=
  (Subalgebra.toSubring_injective (coeffRing_eq_R Fq v).symm)

instance inst_isIntegralClosure : IsIntegralClosure (coeffRing Fq v) (adjoinPole Fq v) F := by
  change IsIntegralClosure (coeffRing Fq v).toSubring (adjoinPole Fq v).toSubring F
  rw [← coeffRing_eq_R Fq v]
  apply integralClosure.isIntegralClosure

end integralClosure

-- TODO: rename
local instance finiteDimensional : FiniteDimensional (fieldAdjoinPole Fq v) F :=
  FunctionField.finiteDimensional_of_transcendental (transcendental_algebraMap_pole _ _)

instance coeffRing_isDedekindDomain : IsDedekindDomain (coeffRing Fq v) :=
  IsIntegralClosure.isDedekindDomain (adjoinPole Fq v) (fieldAdjoinPole Fq v) F (coeffRing Fq v)

lemma IsCoeffRing.isDedekindDomain (A : Type u) [CommRing A]
    [Algebra A F] [FaithfulSMul A F] [IsCoeffRing Fq v A] : IsDedekindDomain A :=
  IsDedekindDomain.of_ringEquiv (isCoeffRingEquivCoeffRing Fq v A)

theorem IsCoeffRing.isDomain [IsRankOneDiscrete v] (A : Type u) [CommRing A] [Algebra A F]
    [FaithfulSMul A F] [IsCoeffRing Fq v A] : IsDomain A :=
  (IsCoeffRing.isDedekindDomain Fq v A).toIsDomain

-- X: For me `IsIntegralClosure.isIntegral_algebra _ F` is a bit faster.
instance : Algebra.IsIntegral ↥(adjoinPole Fq v) ↥(coeffRing Fq v) :=
  -- IsIntegralClosure.isIntegral_algebra _ F -- slower?
  Algebra.isIntegral_def.mpr fun x ↦ IsIntegralClosure.isIntegral _ F x

instance inst_isAlgebraic :
    Algebra.IsAlgebraic (adjoinPole Fq v) (coeffRing Fq v) := Algebra.IsIntegral.isAlgebraic

open Polynomial

instance : EuclideanDomain ↥(adjoinPole Fq v) :=
  EuclideanDomain.of_ringEquiv (S := Fq[X]) (Polynomial.algEquiv_adjoinPole Fq v).symm

variable [Finite Fq]
-- Fintype.ofFinite Fq
def abv : AbsoluteValue ↥(adjoinPole Fq v) ℤ where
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
def habv : (abv Fq v).IsAdmissible (R := adjoinPole Fq v) where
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


instance : Infinite ↥(adjoinPole Fq v) := by
  apply Transcendental.infinite (R := Fq)
  swap
  · use (coeffRing.pole Fq v)
    exact Algebra.self_mem_adjoin_singleton _ _
  · by_contra!
    simp only [Transcendental, not_not] at this
    apply transcendental_pole Fq v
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

variable {Fq v} in
instance inst_isFractionRing [v.ExistsPole (coeffRing Fq v)]
    [Algebra.IsSeparable (fieldAdjoinPole Fq v) F] : IsFractionRing (coeffRing Fq v) F :=
  letI : FiniteDimensional (↥(fieldAdjoinPole Fq v)) F := finiteDimensional Fq v
  IsIntegralClosure.isFractionRing_of_finite_extension
    (adjoinPole Fq v) (fieldAdjoinPole Fq v) F (coeffRing Fq v)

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

open WithZero IsDedekindDomain coeffRing

variable (Fq : Type*) [Field Fq] {F : Type u} [Field F] (v : Valuation F ℤᵐ⁰)
variable [Finite Fq] [Algebra Fq F] [Algebra (RatFunc Fq) F] [FunctionField Fq F]
    [IsScalarTower Fq (RatFunc Fq) F] --[v.IsRankOneDiscrete]
    [v.ExistsPole (coeffRing Fq v)] [Algebra.IsSeparable (fieldAdjoinPole Fq v) F]

instance : Algebra (adjoinPole Fq v) (R Fq v) := (integralClosure (adjoinPole Fq v) F).algebra

attribute [-instance] Subalgebra.instSMulSubtypeMem -- This instance is quite problematic..

-- The instance search situation here got way worse with the update.

instance : Algebra (↥(adjoinPole Fq v)) (↥(integralClosure (adjoinPole Fq v) F)) :=
  Subalgebra.algebra _

instance : Monoid ↥(integralClosure (↥(adjoinPole Fq v)) F) :=
  SubmonoidClass.toMonoid (integralClosure (↥(adjoinPole Fq v)) F)

instance : IsScalarTower (adjoinPole Fq v) (integralClosure (adjoinPole Fq v) F) F :=
  IsScalarTower.subalgebra' (↥(adjoinPole Fq v)) F F (integralClosure (↥(adjoinPole Fq v)) F)

instance : FaithfulSMul (adjoinPole Fq v) (integralClosure (adjoinPole Fq v) F) :=
  FaithfulSMul.tower_bot (adjoinPole Fq v) (integralClosure (adjoinPole Fq v) F) F

instance : AddCommMonoid ↥(integralClosure (↥(adjoinPole Fq v)) F) :=
  AddSubmonoidClass.toAddCommMonoid (integralClosure (↥(adjoinPole Fq v)) F)

instance :  Module.IsTorsionFree (↥(adjoinPole Fq v)) F :=
  FaithfulSMul.to_isTorsionFree (↥(adjoinPole Fq v)) F

instance : Module ↥(adjoinPole Fq v) ↥(integralClosure (↥(adjoinPole Fq v)) F) :=
  Algebra.toModule

instance : Module.IsTorsionFree ↥(adjoinPole Fq v) ↥(integralClosure (↥(adjoinPole Fq v)) F) :=
  Subalgebra.instIsTorsionFree (integralClosure (↥(adjoinPole Fq v)) F)

open coeffRing Polynomial

-- TODO: reorganize variables
omit [Algebra (RatFunc Fq) F] [FunctionField Fq F] [IsScalarTower Fq (RatFunc Fq) F]
  [Algebra.IsSeparable (↥(fieldAdjoinPole Fq v)) F] in
lemma prime_pole : Prime (⟨coeffRing.pole Fq v,
    Algebra.self_mem_adjoin_singleton Fq (pole Fq v)⟩ : adjoinPole Fq v) := by
  let x := Polynomial.algEquivOfTranscendental (R := Fq) (pole Fq v) (transcendental_pole Fq v)
    Polynomial.X
  have hx : Prime x := (MulEquiv.prime_iff (Polynomial.algEquivOfTranscendental _ (pole Fq v)
    (transcendental_pole Fq v))).mpr prime_X
  convert hx
  rw [Polynomial.algEquivOfTranscendental_apply_X _ (pole Fq v) (transcendental_pole Fq v)]

omit [Algebra (RatFunc Fq) F] [FunctionField Fq F] [IsScalarTower Fq (RatFunc Fq) F]
  [Algebra.IsSeparable (↥(fieldAdjoinPole Fq v)) F] in
lemma prime_pole_sub_C (c : Fq) : Prime (⟨coeffRing.pole Fq v - (algebraMap Fq _ c), by
    have := Polynomial.aeval_mem_adjoin_singleton Fq (p := X - (algebraMap Fq _ c)) (pole Fq v)
    simpa using this⟩ : adjoinPole Fq v) := by
  let x := Polynomial.algEquivOfTranscendental (R := Fq) (pole Fq v) (transcendental_pole Fq v)
    (Polynomial.X - (C c))
  have hx : Prime x := (MulEquiv.prime_iff (Polynomial.algEquivOfTranscendental _ (pole Fq v)
    (transcendental_pole Fq v))).mpr (prime_X_sub_C c)
  convert hx
  simp

instance : Nontrivial (HeightOneSpectrum (adjoinPole Fq v)) where
  exists_pair_ne := by
    let P := HeightOneSpectrum.ofPrime (Ideal.prime_span_singleton_iff.mpr (prime_pole Fq v))
    use P, (HeightOneSpectrum.ofPrime
      (Ideal.prime_span_singleton_iff.mpr (prime_pole_sub_C Fq v 1)))
    simp only [HeightOneSpectrum.ofPrime, map_one, ne_eq, HeightOneSpectrum.mk.injEq, P]
    intro h
    apply Ideal.IsPrime.one_notMem P.isPrime
    let p : adjoinPole Fq v := ⟨pole Fq v, Algebra.self_mem_adjoin_singleton Fq (pole Fq v)⟩
    let p1 : adjoinPole Fq v := ⟨pole Fq v - 1, by
      have := Polynomial.aeval_mem_adjoin_singleton Fq (p := X - 1) (pole Fq v)
      simpa using this⟩
    have hsub : p - p1 = 1 := by simp [Subtype.ext_iff, p, p1]
    simp only [← hsub, HeightOneSpectrum.ofPrime_asIdeal, P]
    exact Ideal.sub_mem _ (Ideal.mem_span_singleton_self p) (h ▸ Ideal.mem_span_singleton_self p1)

variable [Algebra (RatFunc Fq) F] [FunctionField Fq F] [IsScalarTower Fq (RatFunc Fq) F]
  [Algebra.IsSeparable (fieldAdjoinPole Fq v) F]

instance : Nontrivial (HeightOneSpectrum (coeffRing Fq v)) :=
  Algebra.IsIntegral.nontrivial_heightOneSpectrum (adjoinPole Fq v) (coeffRing Fq v)

/- omit [Algebra (RatFunc Fq) F] [FunctionField Fq F] [IsScalarTower Fq (RatFunc Fq) F]
  [Algebra.IsSeparable (↥(fieldAdjoinPole Fq v)) F] -/
set_option linter.unusedSectionVars false in -- TODO: remove
theorem IsCoeffRing.nontrivial_heightOneSpectrum (A : Type u) [CommRing A] [Algebra A F]
    [FaithfulSMul A F] [IsCoeffRing Fq v A] : Nontrivial (HeightOneSpectrum A) :=
  sorry --(isCoeffRingEquivCoeffRing Fq v A).nontrivial_heightOneSpectrum

end HeightOneSpectrum

--#lint
