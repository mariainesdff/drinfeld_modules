/-
Copyright (c) 2026 María Inés de Frutos-Fernández, Xavier Généreux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: María Inés de Frutos-Fernández, Xavier Généreux
-/
import DrinfeldModules.CoeffRing.Basic
import DrinfeldModules.ForMathlib.NumberTheory.FunctionField.DegreeQuotient
import DrinfeldModules.ForMathlib.NumberTheory.FunctionField.ProductFormula

/-! # The product formula specialized to a coefficient ring.

Let `F` be a field extension of a finite field `Fq`, let `v` be a valuation on `F` which is
trivial on `F`, and let `A` be a coefficient ring for `v`.

## Main result

* `Valuation.IsCoeffRing.log_normalized_mul_degree_eq_finrank_quotient `: for every `a : A`, we have
  the equality `log v a * v.degree = deg a`, where `deg a` is defined as the dimension of `A/(a)`
  over `Fq`.

## References

* M. Rosen (2002), *Number Theory in Function Fields*.

## Declaration of AI use
In this file, Xavier Généreux used the following tool(s):
`Claude Opus 4.8 (agent)`, closely supervised: proofs prototyped, later rewritten by hand.
-/

universe u

noncomputable section

open IsDedekindDomain HeightOneSpectrum Multiplicative Place Valuation WithZero

namespace Valuation.IsCoeffRing

open IntermediateField

variable {A : Type u} {Fq : Type*} {F : Type u} [CommRing A] [Field Fq] [Field F] [Algebra Fq F]
  {v : Valuation F ℤᵐ⁰} [Algebra A F] [FaithfulSMul A F] [IsCoeffRing Fq v A]

variable [Algebra (RatFunc Fq) F] [FunctionField Fq F] [IsScalarTower Fq (RatFunc Fq) F]

section Poles

open Algebra Valuation IsCoeffRing

variable [v.IsRankOneDiscrete] [IsTrivialOn Fq v] (a : A)
  [∀ x : F, Module.Finite Fq[x] (integralClosure Fq[x] F)]

theorem poles_eq_singleton (ha : 1 < v (algebraMap A F a)) :
    poles Fq (algebraMap A F a) = {ofValuation Fq v} := by
  ext P
  rw [Finset.mem_singleton, mem_poles_iff]
  refine ⟨place_eq_ofValuation_of_one_lt_valuation a, ?_⟩
  rintro rfl
  exact v.isEquiv_valuation_valuationSubring.one_lt_iff_one_lt.mp ha

lemma poles_eq_empty_of_valuation_le_one (h : v (algebraMap A F a) ≤ 1) :
    poles Fq (algebraMap A F a) = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro w hw
  rw [mem_poles_iff, place_eq_ofValuation_of_one_lt_valuation (v := v) a hw,
    ← (isEquiv_valuation_valuationSubring _).one_lt_iff_one_lt] at hw
  grind

variable {a}

variable (Fq) in
include Fq in
lemma one_le_valuation_algebraMap (ha : algebraMap A F a ≠ 0) : 1 ≤ v (algebraMap A F a) := by
  by_contra! hlt
  have h := FunctionField.sum_zeros_add_sum_poles_eq_zero Fq (algebraMap A F a) ha
  rw [poles_eq_empty_of_valuation_le_one (v := v) a hlt.le, Finset.sum_empty, add_zero] at h
  have hzero : ofValuation Fq v ∈ zeros Fq ha := by
    simpa [mem_zeros_iff] using (v.isEquiv_valuation_valuationSubring).lt_one_iff_lt_one.mp hlt
  have hneg (w : Place Fq F) (hw : w ∈ zeros Fq ha) :
      w.degree • log (w.valuation.normalized (algebraMap A F a)) < 0 := by
    have hlt : w.valuation.normalized (algebraMap A F a) < 1 := by grind
    have hne : w.valuation.normalized (algebraMap A F a) ≠ 0 :=
      w.valuation.normalized.ne_zero_iff.mpr ha
    exact mul_neg_of_pos_of_neg (by grind [w.degree_pos])
      (by simpa using (log_lt_log hne one_ne_zero).mpr hlt)
  suffices ∑ w ∈ zeros Fq ha, w.degree • (w.valuation.normalized (algebraMap A F a)).log < 0 by
    grind
  exact Finset.sum_neg hneg (by use (ofValuation Fq v))

lemma not_isEquiv_of_valuation_lt_one (ha : algebraMap A F a ≠ 0)
    {P : Place Fq F} (hP : P.valuation (algebraMap A F a) < 1) :
    ¬ P.valuation.IsEquiv v :=
  fun h ↦ absurd (h.lt_one_iff_lt_one.mp hP)
    (not_lt.mpr (one_le_valuation_algebraMap Fq (v := v) ha))

lemma sum_poles_eq (ha : algebraMap A F a ≠ 0) :
    ∑ w ∈ poles Fq (algebraMap A F a), w.degree • log (w.valuation.normalized (algebraMap A F a)) =
      ((v.normalized (algebraMap A F a)).log.toNat * v.degree Fq : ℤ) := by
  rcases (one_le_valuation_algebraMap Fq (v := v) ha).eq_or_lt with heq | hlt
  · simp [poles_eq_empty_of_valuation_le_one (v := v) a heq.ge,
      v.normalized_eq_one_iff.mpr heq.symm]
  · rw [poles_eq_singleton a hlt, Finset.sum_singleton,
      ← v.isEquiv_valuation_valuationSubring.normalized_eq]
    have hlog : 0 ≤ (v.normalized (algebraMap A F a)).log :=
      le_log_of_exp_le (by grind [= exp_zero])
    simp [Int.toNat_of_nonneg hlog]; ring!

end Poles

variable [v.NonInteger (coeffRing Fq v)]

/-! ### Specializing the product formula to a coefficient ring: the zeros -/

section Zeros

open Algebra Valuation IsCoeffRing

variable [v.IsRankOneDiscrete] [IsTrivialOn Fq v] [Algebra Fq A] [IsScalarTower Fq A F]
  [∀ x : F, Module.Finite Fq[x] (integralClosure Fq[x] F)]

instance :
    Module.Finite Fq[coeffRing.nonInteger Fq v] (integralClosure Fq[coeffRing.nonInteger Fq v] F) :=
  Module.Finite.integralClosure_adjoin _

variable (v) in
/-- The equivalence between places of `Fq` belonging to the zeros of `a` and the
  height one ideals of `A` containing `a`. -/
def zerosEquivPrimes [IsDedekindDomain A] {a : A} (ha : algebraMap A F a ≠ 0) :
    {w : Place Fq F // w ∈ zeros Fq ha} ≃ {P : HeightOneSpectrum A // a ∈ P.asIdeal} :=
  have : IsFractionRing A F := isFractionRing Fq v A
  (Equiv.subtypeEquivRight fun w ↦
    ⟨fun hw ↦
      have hlt := (mem_zeros_iff (k := Fq) ha).mp hw
      ⟨(forall_mem_valuationSubring_iff v A w).mpr (not_isEquiv_of_valuation_lt_one ha hlt), hlt⟩,
    fun h ↦ (mem_zeros_iff (k := Fq) ha).mpr h.2⟩).trans (equivHeightOneSpectrumLtOne Fq a)

lemma zerosEquivPrimes_symm_apply_coe [IsDedekindDomain A] {a : A} (ha : algebraMap A F a ≠ 0)
    (P : HeightOneSpectrum A) (hP : a ∈ P.asIdeal) :
    have : IsFractionRing A F := isFractionRing Fq v A
    (((zerosEquivPrimes v ha).symm ⟨P, hP⟩ : {w : Place Fq F // w ∈ zeros Fq ha}) : Place Fq F) =
      P.toPlace Fq := rfl

lemma zerosEquivPrimes_symm_apply_valuation_normalized (x : F) [IsDedekindDomain A] {a : A}
    (ha : algebraMap A F a ≠ 0) (P : HeightOneSpectrum A) (hP : a ∈ P.asIdeal) :
    have : IsFractionRing A F := isFractionRing Fq v A
    ((zerosEquivPrimes (Fq := Fq) v ha).symm ⟨P, hP⟩ : Place Fq F).valuation.normalized x =
      ((P.toPlace Fq).valuation).normalized x := rfl

end Zeros

section DegreeIdentity

open Algebra Module

variable [v.IsRankOneDiscrete] [Finite Fq] [Algebra Fq A] [IsScalarTower Fq A F]
  [∀ x : F, Module.Finite Fq[x] (integralClosure Fq[x] F)] {a : A} (ha : algebraMap A F a ≠ 0)

include v in
/-- The zero side of the product formula: the zeros of `algebraMap A F a` contribute exactly
`-finrank Fq (A ⧸ (a))`, by `zerosEquivPrimes` and `finrank_quotient_eq_sum_degree`. -/
lemma sum_zeros_eq [IsDedekindDomain A] :
    ∑ w ∈ zeros Fq ha, w.degree • log (w.valuation.normalized (algebraMap A F a)) =
      - (finrank Fq (A ⧸ Ideal.span {a}) : ℤ) := by
  classical
  have : IsFractionRing A F := Valuation.IsCoeffRing.isFractionRing Fq v A
  have ha0 : a ≠ 0 := fun h ↦ ha (by simp [h])
  have hI : Ideal.span {a} ≠ (0 : Ideal A) := by
    simpa [Ne, Ideal.span_singleton_eq_bot] using ha0
  have hmemiff : ∀ P : HeightOneSpectrum A,
      P ∈ (Ideal.finite_factors hI).toFinset ↔ a ∈ P.asIdeal := fun P ↦ by
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Ideal.dvd_span_singleton]
  rw [finrank_quotient_eq_sum_degree (F := F) hI, Nat.cast_sum,
    ← Finset.sum_neg_distrib, ← Finset.sum_attach ((Ideal.finite_factors hI).toFinset),
    ← Finset.sum_attach (zeros Fq ha)]
  refine (Fintype.sum_equiv ((Equiv.subtypeEquivRight hmemiff).trans
    ((zerosEquivPrimes (v := v) ha).symm)) _ _ fun ⟨P, hP⟩ ↦ ?_).symm
  simp [Equiv.subtypeEquivRight_apply, zerosEquivPrimes_symm_apply_valuation_normalized,
    valuation_of_algebraMap, intValuation_eq_exp_neg_multiplicity _ ha0]
  ring!

/-- For every `a : A`, we have the equality `log v a * v.degree = deg a`, where `deg a` is
defined as the dimension of `A/(a)` over `Fq`.

See [Rosen02, Theorem 13.8]. Note that Rosen uses additive language for valuations, stating the
formula as `- v_add a * v.degree = deg a`, where `v_add` denotes the additive valuation
corresponding to `v`, so that `v a = x ^ - v_add a` and `log v a = - v.add a`. -/
lemma log_normalized_mul_degree_eq_finrank_quotient [IsDedekindDomain A] (ha : a ≠ 0) :
    (v.normalized (algebraMap A F a)).log.toNat * v.degree Fq =
      finrank Fq (A ⧸ Ideal.span {a}) := by
  replace ha : algebraMap A F a ≠ 0 := by simp [ha]
  have h := FunctionField.sum_zeros_add_sum_poles_eq_zero Fq (algebraMap A F a) ha
  rw [sum_zeros_eq (v := v) ha, sum_poles_eq (v := v) ha] at h
  omega

end DegreeIdentity

end Valuation.IsCoeffRing
