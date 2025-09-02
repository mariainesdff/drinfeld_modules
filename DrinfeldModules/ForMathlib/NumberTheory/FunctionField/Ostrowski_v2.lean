import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.FunctionField
import Mathlib.RingTheory.Valuation.Discrete.Basic

set_option autoImplicit false -- DO NOT DELETE BEFORE PRing

noncomputable section

-- [Mathlib.FieldTheory.RatFunc.Basic]
@[simp]
theorem RatFunc.coe_polynomial_eq_algebraMap (K : Type*) [CommRing K] [IsDomain K]
    (p : Polynomial K) : (p : RatFunc K) = algebraMap (Polynomial K) (RatFunc K) p := rfl

open Multiplicative RatFunc WithZero

-- PR to Ostrowski file (?)
lemma FiniteField.valuation_algebraMap_eq_one {Fq A Γ₀ : Type*} [Field Fq] [Fintype Fq]
    [Ring A] [Algebra Fq A] [LinearOrderedCommMonoidWithZero Γ₀] (v : Valuation A Γ₀) (a : Fq)
    (ha : a ≠ 0) : v ((algebraMap Fq A) a) = 1 := by
  have hpow : (v ((algebraMap Fq A) a)) ^ (Fintype.card Fq - 1) = 1 := by
    simp only [← _root_.map_pow, FiniteField.pow_card_sub_one_eq_one a ha, _root_.map_one]
  rwa [pow_eq_one_iff] at hpow
  have h2 : 2 ≤ Fintype.card Fq := IsPrimePow.two_le (FiniteField.isPrimePow_card _)
  omega

-- [Mathlib.RingTheory.DedekindDomain.AdicValuation]
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Valuation in
theorem IsDedekindDomain.HeightOneSpectrum.eq_of_valuation_isEquiv_valuation {R K : Type*}
    [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    {p q : HeightOneSpectrum R} (hpq : (valuation K p).IsEquiv (valuation K q)) : p = q := by
  rw [isEquiv_iff_val_lt_one] at hpq
  rw [HeightOneSpectrum.ext_iff, ← Ring.DimensionLeOne.prime_le_prime_iff_eq p.ne_bot]
  intro x hx
  specialize hpq (x := algebraMap R K x)
  rw [valuation_lt_one_iff_dvd p x, valuation_lt_one_iff_dvd q x, Ideal.dvd_span_singleton,
    Ideal.dvd_span_singleton] at hpq
  exact hpq.mp hx

namespace Valuation

-- [Mathlib.RingTheory.Valuation.Discrete.Basic]
theorem exists_zpow_Uniformizer {K Γ₀ : Type*} [Field K]
    [LinearOrderedCommGroupWithZero Γ₀] {v : Valuation K Γ₀} [IsRankOneDiscrete v]
    {r : K} (hr : r ≠ 0) (x : Uniformizer v) :
    ∃ n : ℤ, ∃ u : (v.valuationSubring)ˣ, r = (x.1 ^ n) * u.1 := by
  obtain ⟨num, den, hd, rfl⟩ := IsFractionRing.div_surjective (A := v.valuationSubring) r
  have hnum : num ≠ 0 := fun h ↦ by simp [h] at hr
  have hden : den ≠ 0 := fun h ↦ by simp [h] at hr
  obtain ⟨n1, u1, h1⟩ := exists_pow_Uniformizer hnum x
  obtain ⟨n2, u2, h2⟩ := exists_pow_Uniformizer hden x
  have hu2 : ((u2 : v.valuationSubring) : K)⁻¹ = u2⁻¹ :=
    inv_eq_of_mul_eq_one_left (by norm_cast; simp)
  use ((n1 : ℤ) - n2), u1 * u2⁻¹
  simp only [ValuationSubring.algebraMap_apply, h1, SubmonoidClass.coe_pow, h2, div_eq_mul_inv,
    mul_inv_rev, hu2, zpow_sub₀ (Uniformizer.ne_zero x), zpow_natCast, Units.val_mul,
    MulMemClass.coe_mul]
  ring

end Valuation

open Classical

namespace FunctionField

variable (Fq : Type*) [Field Fq]

-- TODO: add API for exp, or use `exp` instead of `ofAdd` in `inftyValuation` lemmas.

-- TODO: remove `inftyValuation_apply` from the simp set, and make
-- `inftyValuation.X`, `inftyValuation.C` stop using `inftyValuationDef`.

-- [Mathlib.NumberTheory.FunctionField] (?)
-- lemma inftyValuation.X_zpow (m : ℤ) : inftyValuation Fq (RatFunc.X^m) = ↑(ofAdd m) := by
--   have : ((ofAdd (1 : ℤ)) ^ m : Multiplicative ℤ) = (WithZero.exp (1 : ℤ))^ m := rfl
--   rw [map_zpow₀, inftyValuation_apply, inftyValuation.X, ← WithZero.coe_zpow, this,
--     ← exp_zsmul, Int.zsmul_eq_mul, mul_one, exp]

-- -- [Mathlib.NumberTheory.FunctionField]
-- theorem inftyValuation.X_inv :
--     inftyValuation Fq (1/RatFunc.X) = Multiplicative.ofAdd (-(1 : ℤ)) := by
--   rw [one_div, ← zpow_neg_one, inftyValuation.X_zpow]

end FunctionField

variable {Fq Γ : Type*} [Field Fq] [LinearOrderedCommGroupWithZero Γ]
  {v : Valuation (RatFunc Fq) Γ}

namespace RatFunc

section Infinity

open FunctionField Polynomial Valuation

theorem valuation_eq_valuation_X_zpow_intDegree_of_one_lt_valuation_X {f : RatFunc Fq}
    (h : ∀ a : Fq, a ≠ 0 → v (algebraMap Fq (RatFunc Fq) a) = 1)
    (hlt : 1 < v X) (hf : f ≠ 0) : v f = v RatFunc.X ^ (f.intDegree) := by
  induction f using RatFunc.induction_on with
  | f p q hne0 =>
    simp_all only [ne_eq, algebraMap_eq_C, div_eq_mul_inv, mul_eq_zero,
      FaithfulSMul.algebraMap_eq_zero_iff, inv_eq_zero, or_false, map_mul, map_inv₀]
    rw [intDegree_mul (by aesop) (by aesop)]
    simp [intDegree_polynomial, intDegree_inv]
    rw_mod_cast [zpow_add₀ (by aesop),
      ← valuation_eq_valuation_X_pow_natDegree_of_one_lt_valuation_X _ h hlt hf,
      zpow_neg, ← valuation_eq_valuation_X_pow_natDegree_of_one_lt_valuation_X _ h hlt hne0]
    rw [RatFunc.coe_polynomial_eq_algebraMap, RatFunc.coe_polynomial_eq_algebraMap]

theorem valuation_isEquiv_inftyValuation_of_one_lt_valuation_X
    (h : ∀ a : Fq, a ≠ 0 → v (C a) = 1) (hlt : 1 < v X) : v.IsEquiv (inftyValuation Fq) := by
  rw [isEquiv_iff_val_lt_one]
  intro f
  by_cases hf : f = 0
  · simp_all
  · have hlt' : 1 < inftyValuation Fq X := by simp [← ofAdd_zero, exp]
    rw [valuation_eq_valuation_X_zpow_intDegree_of_one_lt_valuation_X h hlt hf,
      valuation_eq_valuation_X_zpow_intDegree_of_one_lt_valuation_X
        (fun _ ha ↦ by simp [inftyValuation.C _ ha]) hlt' hf,
      ← not_iff_not, not_lt, not_lt, one_le_zpow_iff_right₀ hlt, one_le_zpow_iff_right₀ hlt']

end Infinity

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Multiplicative Set

open RatFunc Valuation FunctionField

open Polynomial Valuation WithZero

theorem setOf_polynomial_valuation_lt_one_and_ne_zero_nonempty [v.IsNontrivial]
    (h : ∀ a : Fq, a ≠ 0 → v (algebraMap Fq (RatFunc Fq) a) = 1) (hle : v RatFunc.X ≤ 1) :
    {p : Fq[X] | v p < 1 ∧ p ≠ 0}.Nonempty := by
  obtain ⟨w , h0, h1⟩ := IsNontrivial.exists_lt_one (v := v)
  rw [Valuation.ne_zero_iff] at h0
  induction w using RatFunc.induction_on with
  | f p q =>
    simp only [ne_eq, RatFunc.algebraMap_eq_C, _root_.div_eq_zero_iff,
      FaithfulSMul.algebraMap_eq_zero_iff, not_or, map_div₀] at *
    have hor : ¬v ↑p = 1 ∨ ¬v ↑q = 1 := by rw [← not_and_or]; aesop
    suffices ∀ r : Fq[X], v (↑r) ≠ 1 → r ≠ 0 → {p : Fq[X] | v ↑p < 1 ∧ ¬p = 0}.Nonempty by
      exact Or.elim hor (fun hp ↦ this p hp h0.1) (fun hq ↦ this q hq h0.2)
    exact fun r hr hr0 ↦ ⟨r, lt_iff_le_and_ne.mpr
      ⟨Polynomial.valuation_le_one_of_valuation_X_le_one _ h hle r, hr⟩, hr0⟩

private lemma one_le_valuation_factor (hne : {p : Fq[X] | v p < 1 ∧ p ≠ 0}.Nonempty) {a b : Fq[X]}
    (hab : v ↑(a * b) < 1 ∧ a ≠ 0 ∧ b ≠ 0) (hπᵥ : (WellFounded.min degree_lt_wf _ hne) = a * b)
    (hb : ¬IsUnit b) : 1 ≤ v ↑a := by
  set πᵥ := (WellFounded.min degree_lt_wf _ hne)
  have hda : a.degree < πᵥ.degree := by
    obtain hbpos := degree_pos_of_ne_zero_of_nonunit hab.2.2 hb
    simp_rw [hπᵥ, degree_mul, degree_eq_natDegree hab.2.1, degree_eq_natDegree hab.2.2] at hbpos ⊢
    norm_cast
    simpa using hbpos
  obtain hlea := imp_not_comm.mp (WellFounded.not_lt_min degree_lt_wf _ hne) hda
  simp_all only [ne_eq, mem_setOf_eq, not_and, not_not, degree_mul, imp_false, not_lt]

theorem irreducible_min_polynomial_valuation_lt_one_and_ne_zero
    (hne : {p : Fq[X] | v p < 1 ∧ p ≠ 0}.Nonempty)
    (hle : v RatFunc.X ≤ 1) (h : ∀ a : Fq, a ≠ 0 → v (algebraMap Fq (RatFunc Fq) a) = 1) :
    Irreducible (WellFounded.min degree_lt_wf {p : Fq[X] | v p < 1 ∧ p ≠ 0} hne) := by
  set πᵥ := (WellFounded.min degree_lt_wf _ hne)
  have hπᵥ : v πᵥ < 1 ∧ πᵥ ≠ 0 := WellFounded.min_mem degree_lt_wf _ hne
  rw [irreducible_iff]
  constructor
  · simp only [Polynomial.isUnit_iff, isUnit_iff_ne_zero, ne_eq, not_exists, not_and]
    intro a ha0 ha
    absurd hπᵥ.1
    rw [RatFunc.coePolynomial, ← ha, algebraMap_C, ← RatFunc.algebraMap_eq_C, h a ha0]
    exact lt_irrefl 1
  · by_contra!
    obtain ⟨a, b, hab, hua, hub⟩ := this
    rw [hab, mul_ne_zero_iff] at hπᵥ
    suffices v a = 1 ∧ v b = 1 by simp_all [RatFunc.coePolynomial]
    refine ⟨antisymm (Polynomial.valuation_le_one_of_valuation_X_le_one _ h hle _)
        (one_le_valuation_factor hne hπᵥ hab hub),
      antisymm (Polynomial.valuation_le_one_of_valuation_X_le_one _ h hle _) ?_⟩
    simp only [mul_comm a b, And.comm (a := a ≠ 0)] at hπᵥ hab
    exact one_le_valuation_factor hne hπᵥ hab hua

section valuation_X_le_one

variable (hle : v RatFunc.X ≤ 1) (h : ∀ (a : Fq), a ≠ 0 → v ((algebraMap Fq (RatFunc Fq)) a) = 1)
   [v.IsNontrivial]

/-- uniformizingPolynomial -/
local notation "πᵥ" =>
  WellFounded.min degree_lt_wf _ (setOf_polynomial_valuation_lt_one_and_ne_zero_nonempty h hle)

lemma uniformizingPolynomial_ne_zero : ¬ πᵥ = 0 := by
  obtain hπᵥ := WellFounded.min_mem degree_lt_wf _
    ((setOf_polynomial_valuation_lt_one_and_ne_zero_nonempty h hle))
  simp_all only [coe_polynomial_eq_algebraMap, ne_eq, mem_setOf_eq, not_false_eq_true]

open Ideal in
def heightOneSpectrumOfUniformizingPolynomial : HeightOneSpectrum Fq[X] where
  asIdeal := Submodule.span Fq[X] {πᵥ}
  isPrime := IsMaximal.isPrime (PrincipalIdealRing.isMaximal_of_irreducible
    (irreducible_min_polynomial_valuation_lt_one_and_ne_zero
      (setOf_polynomial_valuation_lt_one_and_ne_zero_nonempty h hle) hle h))
  ne_bot := by simp; exact uniformizingPolynomial_ne_zero hle h

local notation "Pᵥ" => RatFunc.heightOneSpectrumOfUniformizingPolynomial hle h

section Associates

open EuclideanDomain in
theorem valuation_case_le_1_eq_πᵥ_pow  (p : Fq[X]) (hp : p ≠ 0) :
    v (algebraMap Fq[X] (RatFunc Fq) p) = v (πᵥ ^ ((Associates.mk (Pᵥ).asIdeal).count
      (Associates.mk (Ideal.span {p})).factors)) := by
  obtain ⟨k, q, hnq, heq⟩ := WfDvdMonoid.max_power_factor hp
    (irreducible_min_polynomial_valuation_lt_one_and_ne_zero _ hle h)
  obtain hπᵥ := WellFounded.min_mem degree_lt_wf _
    (setOf_polynomial_valuation_lt_one_and_ne_zero_nonempty h hle)
  simp only [ne_eq, mem_setOf_eq] at hπᵥ
  nth_rw 1 [heq]
  simp only [ne_eq, _root_.map_mul, _root_.map_pow]
  suffices v ((algebraMap Fq[X] (RatFunc Fq)) q) = 1 by
    simp only [this, mul_one]
    congr
    exact (Ideal.count_associates_eq (irreducible_iff_prime.mp
      (irreducible_min_polynomial_valuation_lt_one_and_ne_zero _ hle h)) hnq heq).symm
  rw [← mod_add_div q πᵥ, _root_.map_add]
  rw [← mod_eq_zero] at hnq
  suffices v ((algebraMap Fq[X] (RatFunc Fq)) (q % πᵥ)) = 1 ∧
    v ((algebraMap Fq[X] (RatFunc Fq)) (πᵥ * (q / πᵥ))) < 1 by
      nth_rw 4 [← this.1]; nth_rw 5 [← this.1] at this
      apply Valuation.map_add_eq_of_lt_left _ this.2
  constructor
  · obtain hnπᵥ := imp_not_comm.mp (WellFounded.not_lt_min degree_lt_wf _
      (setOf_polynomial_valuation_lt_one_and_ne_zero_nonempty h hle))
        (EuclideanDomain.remainder_lt q (hπᵥ.2))
    simp only [ne_eq, mem_setOf_eq, not_and_or, not_not] at hnπᵥ
    rcases hnπᵥ with hnπᵥ | hnπᵥ
    · simp_rw [not_lt] at hnπᵥ
      exact antisymm (Polynomial.valuation_le_one_of_valuation_X_le_one _ h hle _) hnπᵥ
    contradiction
  simp_rw [_root_.map_mul]; nth_rw 3 [← one_mul 1]; rw [mul_comm]
  exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos
    (Polynomial.valuation_le_one_of_valuation_X_le_one _ h hle _) hπᵥ.1 zero_le' zero_lt_one

-- Done up to some cleaning
/- The `generalize` can be removed; they are only there to make the proof state readable. -/
theorem uniformizingPolynomial_isUniformizer [vDisc : IsRankOneDiscrete v] :
    v.IsUniformizer (↑πᵥ) := by
  simp only [IsUniformizer]
  obtain ⟨x, hx⟩ := exists_isUniformizer_of_isCyclic_of_nontrivial v
  set y := (x : RatFunc Fq) with hy
  revert hx
  induction y using RatFunc.induction_on with
  | f p q hne0 =>
    intro hx
    have hp : p ≠ 0 := by
      by_contra hp0
      simp only [hp0, map_zero, zero_div] at hx
      exact (Valuation.IsUniformizer.ne_zero hx) rfl
    simp only [IsUniformizer, map_div₀] at hx
    rw [valuation_case_le_1_eq_πᵥ_pow hle h p hp,
    valuation_case_le_1_eq_πᵥ_pow hle h q hne0] at hx
    generalize hn : (Associates.mk (Pᵥ).asIdeal).count
      (Associates.mk (Ideal.span {p})).factors = n
    generalize hm : (Associates.mk (Pᵥ).asIdeal).count
      (Associates.mk (Ideal.span {q})).factors = m
    simp_all only [ne_eq, Submodule.zero_eq_bot, Ideal.span_singleton_eq_bot, not_false_eq_true,
      Associates.factors_mk, _root_.map_pow]
    clear hn hm -- readability
    have hpi0 : v ↑πᵥ ≠ 0 := by
      simp only [ne_eq, map_eq_zero]
      change ¬ algebraMap Fq[X] (RatFunc Fq) πᵥ = 0
      simpa using uniformizingPolynomial_ne_zero hle h
    simp only [← zpow_natCast_sub_natCast₀ hpi0,
      ← IsRankOneDiscrete.valueGroup_genLTOne_eq_generator] at hx ⊢
    set pi' : Γˣ := Units.mk0 _ hpi0
    have : v ↑πᵥ = pi' := by
      rw [Units.val_mk0]
    simp only [this, ← Units.val_zpow_eq_zpow_val, Units.val_inj] at hx ⊢
    apply LinearOrderedCommGroup.Subgroup.genLTOne_unique
    · rw  [← Units.val_lt_val, ← this, Units.val_one]
      exact (WellFounded.min_mem degree_lt_wf _
        (setOf_polynomial_valuation_lt_one_and_ne_zero_nonempty h hle)).1
    · apply le_antisymm
      · intro g hg
        apply MonoidWithZeroHom.mem_valueGroup
        simp only [Subgroup.mem_zpowers_iff] at hg
        obtain ⟨k, hk⟩ := hg
        use ↑πᵥ ^ k
        simp only [map_zpow₀, this, ← Units.val_zpow_eq_zpow_val, hk]
      · have h' : Subgroup.zpowers (pi' ^ ((n : ℤ) - ↑m)) = MonoidWithZeroHom.valueGroup v := by
          rw [hx]
          exact LinearOrderedCommGroup.Subgroup.genLTOne_zpowers_eq_top _
        exact h' ▸ Subgroup.zpowers_le_of_mem (Subgroup.zpow_mem_zpowers pi' ((n : ℤ) - m))

theorem Polynomial.OstrowskiFT_prime [IsRankOneDiscrete v] :
    v.IsEquiv ((Pᵥ).valuation (RatFunc Fq)) := by
  rw [isEquiv_iff_val_le_one]
  intro f
  by_cases hf0 : f = 0
  · simp_all
  · induction f using RatFunc.induction_on with
    | f p q hne0 =>
      have hp0 : p ≠ 0 := by simp_all
      have hq0 : q ≠ 0 := by simp_all
      set pi := πᵥ with hpi_def
      have hpi : v.IsUniformizer (pi : RatFunc Fq) := uniformizingPolynomial_isUniformizer hle h
      simp only [map_div₀, valuation_of_algebraMap, intValuation_def, ofAdd_neg, coe_inv,
        if_neg hp0, if_neg hq0, div_inv_eq_mul]
      rw [valuation_case_le_1_eq_πᵥ_pow hle h p hp0, valuation_case_le_1_eq_πᵥ_pow hle h q hq0]
      simp_all [div_le_one₀, inv_mul_le_one₀,
        (pow_le_pow_iff_right_of_lt_one₀ (by simp_all) (IsRankOneDiscrete.generator_lt_one v))]

end Associates

end valuation_X_le_one

theorem adicValuation_not_isEquiv_infty_valuation (p : IsDedekindDomain.HeightOneSpectrum Fq[X]) :
    ¬ (p.valuation (RatFunc Fq)).IsEquiv (inftyValuation Fq) := by
  simp only [isEquiv_iff_val_lt_one, not_forall]
  use 1/X
  simp only [_root_.not_iff, not_lt]
  have hlt : inftyValuation Fq (1/X) < 1 := by simp [inv_lt_one_iff₀, ← ofAdd_zero, exp]
  have hge : 1 ≤ (p.valuation (RatFunc Fq)) (1/X) := by
    simp only [one_div, map_inv₀, one_le_inv_iff₀]
    exact ⟨lt_of_le_of_ne zero_le' (Ne.symm ((p.valuation _).ne_zero_iff.mpr X_ne_zero)),
      p.valuation_le_one (Polynomial.X)⟩
  tauto

theorem adicValuation_ne_inftyValuation (p : IsDedekindDomain.HeightOneSpectrum Fq[X]) :
    p.valuation (RatFunc Fq) ≠ inftyValuation Fq := by
  by_contra h
  exact absurd Valuation.IsEquiv.refl (h ▸ RatFunc.adicValuation_not_isEquiv_infty_valuation p)

section Discrete

variable [IsRankOneDiscrete v]

theorem valuation_isEquiv_adic_of_valuation_X_le_one (hle : v X ≤ 1)
    (h : ∀ a : Fq, a ≠ 0 → v (algebraMap Fq (RatFunc Fq) a) = 1) :
    ∃ (u : HeightOneSpectrum Fq[X]), v.IsEquiv (u.valuation _) := by
  classical exact ⟨RatFunc.heightOneSpectrumOfUniformizingPolynomial hle h, Polynomial.OstrowskiFT_prime hle h⟩

theorem valuation_isEquiv_infty_or_adic
    (h : ∀ a : Fq, a ≠ 0 → v (algebraMap Fq (RatFunc Fq) a) = 1) :
    Xor' (v.IsEquiv (FunctionField.inftyValuation Fq))
      (∃! (u : HeightOneSpectrum Fq[X]), v.IsEquiv (u.valuation _)) := by
  by_cases hlt : 1 < v X
  /- Infinity case -/
  · have hv := valuation_isEquiv_inftyValuation_of_one_lt_valuation_X h hlt
    left
    use hv
    simp only [ExistsUnique, not_exists, not_and, not_forall]
    intro pw hw
    exact absurd (hw.symm.trans hv) (RatFunc.adicValuation_not_isEquiv_infty_valuation pw)
  /- Prime case -/
  · right; push_neg at hlt
    obtain ⟨pw, hw⟩ := valuation_isEquiv_adic_of_valuation_X_le_one hlt h
    exact ⟨⟨pw, hw, fun pw' hw' ↦ eq_of_valuation_isEquiv_valuation (hw'.symm.trans hw)⟩,
      fun hv ↦ absurd (hw.symm.trans hv) (RatFunc.adicValuation_not_isEquiv_infty_valuation pw)⟩

theorem valuation_isEquiv_adic_of_not_isEquiv_infty
    (h : ∀ a : Fq, a ≠ 0 → v (algebraMap Fq (RatFunc Fq) a) = 1)
    (hni : ¬ v.IsEquiv (FunctionField.inftyValuation Fq)) :
    ∃! (u : HeightOneSpectrum Fq[X]), v.IsEquiv (u.valuation _) :=
  (valuation_isEquiv_infty_or_adic h).or.resolve_left hni

section Fintype

variable [Fintype Fq]

variable (v) in
/-- Ostrowski's Theorem for `Fq(t)` with `Fq` a finite field. -/
theorem valuation_isEquiv_infty_or_adic_of_fintype :
    Xor' (v.IsEquiv (FunctionField.inftyValuation Fq))
      (∃! (u : HeightOneSpectrum Fq[X]), v.IsEquiv (u.valuation _)) :=
  valuation_isEquiv_infty_or_adic (FiniteField.valuation_algebraMap_eq_one v)

theorem valuation_isEquiv_adic_of_not_isEquiv_infty_of_fintype
    (hv : ¬ v.IsEquiv (FunctionField.inftyValuation Fq)) :
    ∃! (u : HeightOneSpectrum Fq[X]), v.IsEquiv (u.valuation _) :=
  (valuation_isEquiv_infty_or_adic_of_fintype v).or.resolve_left hv

end Fintype

end Discrete

end RatFunc

-- In #27624
-- theorem pow_le_pow_iff_right_of_lt_one₀ {M₀ : Type*} [MonoidWithZero M₀]
--     [PartialOrder M₀] {a : M₀} {m n : ℕ} [ZeroLEOneClass M₀] [PosMulStrictMono M₀]
--     (ha₀ : 0 < a) (ha₁ : a < 1) : a ^ m ≤ a ^ n ↔ n ≤ m := by
--   exact (pow_right_strictAnti₀ ha₀ ha₁).le_iff_le

/- In #27625. -/
-- @[simp]
-- lemma intDegree_inv (x : RatFunc Fq) : intDegree (x⁻¹) = - intDegree (x) := by
--   by_cases hx : x = 0
--   · simp [hx]
--   · rw [eq_neg_iff_add_eq_zero, ← intDegree_mul (inv_ne_zero hx) hx,
--       inv_mul_cancel₀ hx, intDegree_one]

/- section ofPrime

variable {R : Type*} [CommRing R] [IsDedekindDomain R]

open UniqueFactorizationMonoid

--In PR #24036

@[simps]
def IsDedekindDomain.HeightOneSpectrum.ofPrime
    (p : Ideal R) (hp : Prime p) :
    HeightOneSpectrum R where
  asIdeal := p
  isPrime := Ideal.isPrime_of_prime hp
  ne_bot := hp.ne_zero

open Polynomial Ideal in
@[simps]
def IsDedekindDomain.HeightOneSpectrum.ofIrreducible_element [DecompositionMonoid R]
    {p : R} (hp : Irreducible p) : HeightOneSpectrum R where
  asIdeal := Ideal.span { p }
  isPrime := by aesop (add safe [Ideal.isPrime_of_prime, Irreducible.prime])
  ne_bot := by aesop

/-
This is the suggested version from Zulip but the @[simps] lemma is not as nice?
What is better, add the lemma manually or use the other def?
-/
@[simps!]
def IsDedekindDomain.HeightOneSpectrum.ofIrreducible_element' [DecompositionMonoid R]
    {p : R} (hp : Irreducible p) : IsDedekindDomain.HeightOneSpectrum R :=
  .ofPrime (.span {p}) (by simpa using hp.prime)

end ofPrime -/
