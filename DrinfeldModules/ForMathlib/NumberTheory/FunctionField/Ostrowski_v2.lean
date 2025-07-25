import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.FunctionField
import Mathlib.RingTheory.Valuation.Discrete.Basic
import Mathlib.Algebra.GroupWithZero.Int

import Mathlib.RingTheory.DiscreteValuationRing.Basic

set_option autoImplicit false -- DO NOT DELETE BEFORE PRing

noncomputable section

open Multiplicative RatFunc WithZero

-- TODO: namespace? rename
lemma _root_.valuation_algebraMap_eq_zero  {Fq A Γ₀ : Type*} [Field Fq] [Fintype Fq]
    [Ring A] [Algebra Fq A]
    [LinearOrderedCommMonoidWithZero Γ₀] (v : Valuation A Γ₀) (a : Fq) (ha : a ≠ 0) :
    v ((algebraMap Fq A) a) = 1 := by
  have hpow : (v ((algebraMap Fq A) a)) ^ (Fintype.card Fq - 1) = 1 := by
    simp only [← _root_.map_pow, FiniteField.pow_card_sub_one_eq_one a ha, _root_.map_one]
  rwa [pow_eq_one_iff] at hpow
  have h2 : 2 ≤ Fintype.card Fq := IsPrimePow.two_le (FiniteField.isPrimePow_card _)
  omega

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

namespace RatFunc

variable {F Γ : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ]
  {v : Valuation (RatFunc F) Γ}

/- Renamed. It can be PR'd to Mathlib.FieldTheory.RatFunc.Degree -/
@[simp]
lemma intDegree_inv (x : RatFunc F) : intDegree (x⁻¹) = - intDegree (x) := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [eq_neg_iff_add_eq_zero, ← intDegree_mul (inv_ne_zero hx) hx,
      inv_mul_cancel₀ hx, intDegree_one]

end RatFunc

open Classical

namespace FunctionField

variable (Fq : Type*) [Field Fq] -- [DecidableEq (RatFunc Fq)]

-- TODO: add API for exp, or use `exp` instead of `ofAdd` in `inftyValuation` lemmas.

-- TODO: remove `inftyValuation_apply` from the simp set, and make
-- `inftyValuation.X`, `inftyValuation.C` stop using `inftyValuationDef`.

lemma inftyValuation.X_zpow (m : ℤ) : inftyValuation Fq (RatFunc.X^m) = ↑(ofAdd m) := by
  have : ((ofAdd (1 : ℤ)) ^ m : Multiplicative ℤ) = (WithZero.exp (1 : ℤ))^ m := rfl
  rw [map_zpow₀, inftyValuation_apply, inftyValuation.X,
    ← WithZero.coe_zpow, this, ← exp_zsmul, Int.zsmul_eq_mul, mul_one]
  rfl

theorem inftyValuation.X_inv :
    inftyValuation Fq (1/RatFunc.X) = Multiplicative.ofAdd (-(1 : ℤ)) := by
  rw [one_div, ← zpow_neg_one, inftyValuation.X_zpow]

end FunctionField

section Infinity

namespace RatFunc

open FunctionField Polynomial Valuation

variable {F Γ : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ]
  {v : Valuation (RatFunc F) Γ}

theorem valuation_eq_valuation_X_zpow_intDegree_of_one_lt_valuation_X {f : RatFunc F}
    (h : ∀ a : F, a ≠ 0 → v (algebraMap F (RatFunc F) a) = 1)
    (hlt : 1 < v X) (hf : f ≠ 0) : v f = v RatFunc.X ^ (f.intDegree) := by
  induction f using RatFunc.induction_on' with
  | _pq p q hne0 =>
    simp only [mk_eq_div, ne_eq, _root_.div_eq_zero_iff, FaithfulSMul.algebraMap_eq_zero_iff, hne0,
      or_false] at hf
    simp only [mk_eq_div, div_eq_mul_inv, _root_.map_mul, map_inv₀]
    rw [intDegree_mul (by aesop) (by aesop)]
    simp only [intDegree_polynomial, RatFunc.intDegree_inv]
    rw_mod_cast [zpow_add₀ (by aesop),
      ← valuation_eq_valuation_X_pow_natDegree_of_one_lt_valuation_X _ h hlt hf,
      zpow_neg, ← valuation_eq_valuation_X_pow_natDegree_of_one_lt_valuation_X _ h hlt hne0]
    rfl

theorem valuation_isEquiv_inftyValuation_of_one_lt_valuation_X /- [DecidableEq (RatFunc F)] -/
    (h : ∀ a : F, a ≠ 0 → v (C a) = 1) (hlt : 1 < v X) : v.IsEquiv (inftyValuation F) := by
  rw [isEquiv_iff_val_lt_one]
  intro f
  by_cases hf : f = 0
  · simp [hf, map_zero]
  · have hlt' : 1 < inftyValuation F X := by simp [← ofAdd_zero]
    rw [valuation_eq_valuation_X_zpow_intDegree_of_one_lt_valuation_X h hlt hf,
      valuation_eq_valuation_X_zpow_intDegree_of_one_lt_valuation_X
        (fun _ ha ↦ by simp [inftyValuation.C _ ha]) hlt' hf,
      ← not_iff_not, not_lt, not_lt, one_le_zpow_iff_right₀ hlt, one_le_zpow_iff_right₀ hlt']

end RatFunc

end Infinity

section foo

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

end foo

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Multiplicative Set

variable {F : Type*} [Field F]

section polynomial

open Polynomial Valuation WithZero

section LinearOrderedCommGroupWithZero

variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {v : Valuation (RatFunc F) Γ}

-- TODO: rename
theorem regular_nontrivial_nonempty [v.IsNontrivial]
    (h : ∀ a : F, a ≠ 0 → v (algebraMap F (RatFunc F) a) = 1) (hle : v RatFunc.X ≤ 1) :
    {p : F[X] | v p < 1 ∧ p ≠ 0}.Nonempty := by
  obtain ⟨w , h0, h1⟩ := IsNontrivial.exists_lt_one (v := v)
  rw [Valuation.ne_zero_iff] at h0
  induction w using RatFunc.induction_on' with
  | _pq p q =>
    simp only [ne_eq, RatFunc.algebraMap_eq_C, RatFunc.mk_eq_div, _root_.div_eq_zero_iff,
      FaithfulSMul.algebraMap_eq_zero_iff, not_or, map_div₀] at *
    have hor : v p ≠ 1 ∨ v q ≠ 1 := by
      by_contra! h
      simp only [RatFunc.coePolynomial] at h
      rw [h.1, h.2, div_one] at h1
      exact (lt_self_iff_false 1).mp h1
    suffices ∀ r : F[X], v (↑r) ≠ 1 → r ≠ 0 → {p : F[X] | v ↑p < 1 ∧ ¬p = 0}.Nonempty by
      exact Or.elim hor (fun hp ↦ this p hp h0.1) (fun hq ↦ this q hq h0.2)
    exact fun r hr hr0 ↦ ⟨r, lt_iff_le_and_ne.mpr
      ⟨Polynomial.valuation_le_one_of_valuation_X_le_one _ h hle r, hr⟩, hr0⟩

/- TODO: optimize proof. -/
theorem Polynomial.irreducible_min_of_lt (hne : {p : F[X] | v p < 1 ∧ p ≠ 0}.Nonempty)
    (hpos : v RatFunc.X ≤ 1) (h : ∀ a : F, a ≠ 0 → v (algebraMap F (RatFunc F) a) = 1) :
    Irreducible (WellFounded.min degree_lt_wf {p : F[X] | v p < 1 ∧ p ≠ 0} hne) := by
  let π := (WellFounded.min degree_lt_wf _ hne)
  obtain hπ := WellFounded.min_mem degree_lt_wf _ hne
  simp only [ne_eq, mem_setOf_eq] at hπ
  replace hπ : v π < 1 ∧ π ≠ 0 := hπ
  rw [irreducible_iff]
  constructor
  · rw [isUnit_iff]
    push_neg
    intro a hua ha
    specialize h a (IsUnit.ne_zero hua)
    suffices v π = v ((algebraMap F (RatFunc F)) a) by
      absurd hπ.1
      simp only [this, h, lt_self_iff_false, not_false_eq_true]
    rw [RatFunc.coePolynomial, RatFunc.algebraMap_eq_C, ← RatFunc.algebraMap_comp_C,
      RingHom.coe_comp, Function.comp_apply, ha]
  by_contra!
  rcases this with ⟨a, b, hab, hua, hub⟩
  replace hab : π = a * b := hab
  rw [hab, mul_ne_zero_iff] at hπ
  suffices v a = 1 ∧ v b = 1 by
    simp_all [RatFunc.coePolynomial]
  refine ⟨antisymm (Polynomial.valuation_le_one_of_valuation_X_le_one _ h hpos _) ?_,
    antisymm (Polynomial.valuation_le_one_of_valuation_X_le_one _ h hpos _) ?_⟩
  -- Is there a better way to do this? I would like to exploit the symmetry of the two goals.
  swap; swap_var a b; swap_var hua hub
  simp only [And.comm (a := b ≠ 0)] at hπ hab
  all_goals
    { have hda : a.degree < π.degree := by
        obtain hbpos := degree_pos_of_ne_zero_of_nonunit hπ.2.2 hub
        simp_rw [hab, degree_mul, degree_eq_natDegree hπ.2.1, degree_eq_natDegree hπ.2.2] at hbpos ⊢
        norm_cast
        simpa using hbpos
      obtain hlea := imp_not_comm.mp (WellFounded.not_lt_min degree_lt_wf _ hne) hda
      simp_all only [ne_eq, mem_setOf_eq, not_and, not_not, degree_mul, imp_false, not_lt]
    }

end LinearOrderedCommGroupWithZero

section Integers

variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {v : Valuation (RatFunc F) Γ}

variable (hle : v RatFunc.X ≤ 1) (h : ∀ (a : F), a ≠ 0 → v ((algebraMap F (RatFunc F)) a) = 1)
variable [v.IsNontrivial]

local notation "π" => (WellFounded.min degree_lt_wf _ (regular_nontrivial_nonempty h hle))

open Ideal in
def OstrowskiFT_primeDef : HeightOneSpectrum F[X] where
  asIdeal := Submodule.span F[X] {π}
  isPrime := IsMaximal.isPrime (PrincipalIdealRing.isMaximal_of_irreducible
    (irreducible_min_of_lt (regular_nontrivial_nonempty h hle) hle h))
  ne_bot := by
    obtain hπ := WellFounded.min_mem degree_lt_wf _ ((regular_nontrivial_nonempty h hle))
    simp_all only [ne_eq, mem_setOf_eq, submodule_span_eq, span_singleton_eq_bot, not_false_eq_true]

local notation "vₚ" => (OstrowskiFT_primeDef hle h)

section Associates

/- variable [DecidableEq (Associates (Ideal F[X]))]
  [(p : Associates (Ideal F[X])) → Decidable (Irreducible p)] -/

open EuclideanDomain in
theorem valuation_case_le_1_eq_π_pow  (p : F[X]) (hp : p ≠ 0) :
    v p = v (π ^ ((Associates.mk (vₚ).asIdeal).count
      (Associates.mk (Ideal.span {p})).factors)) := by
  obtain ⟨k, q, hnq, heq⟩ := WfDvdMonoid.max_power_factor hp
    (irreducible_min_of_lt _ hle h)
  obtain hπ := WellFounded.min_mem degree_lt_wf _ (regular_nontrivial_nonempty h hle)
  simp only [ne_eq, mem_setOf_eq] at hπ
  nth_rw 1 [heq, RatFunc.coePolynomial]
  simp only [ne_eq, _root_.map_mul, _root_.map_pow]
  suffices v ((algebraMap F[X] (RatFunc F)) q) = 1 by
    simp only [this, mul_one, RatFunc.coePolynomial]
    congr
    exact (Ideal.count_associates_eq
      (irreducible_iff_prime.mp (irreducible_min_of_lt _ hle h)) hnq heq).symm
  rw [← mod_add_div q π, _root_.map_add]
  rw [← mod_eq_zero] at hnq
  suffices v ((algebraMap F[X] (RatFunc F)) (q % π)) = 1 ∧
    v ((algebraMap F[X] (RatFunc F)) (π * (q / π))) < 1 by
      nth_rw 4 [← this.1]; nth_rw 5 [← this.1] at this
      apply Valuation.map_add_eq_of_lt_left _ this.2
  constructor
  · obtain hnπ := imp_not_comm.mp (WellFounded.not_lt_min degree_lt_wf _
      (regular_nontrivial_nonempty h hle)) (EuclideanDomain.remainder_lt q (hπ.2))
    simp only [ne_eq, mem_setOf_eq, not_and_or, not_not] at hnπ
    rcases hnπ with hnπ | hnπ
    · simp_rw [not_lt] at hnπ
      exact antisymm (Polynomial.valuation_le_one_of_valuation_X_le_one _ h hle _) hnπ
    contradiction
  simp_rw [_root_.map_mul]; nth_rw 3 [← one_mul 1]; rw [mul_comm]
  exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos
    (Polynomial.valuation_le_one_of_valuation_X_le_one _ h hle _) hπ.1 zero_le' zero_lt_one

-- Done up to some cleaning
/- The `generalize` can be removed; they are only there to make the proof state readable. -/
theorem π_isUniformizer [vDisc : IsRankOneDiscrete v] : v.IsUniformizer (↑π) := by
  set pi := π
  simp only [IsUniformizer]
  obtain ⟨x, hx⟩ := exists_isUniformizer_of_isCyclic_of_nontrivial v
  set y := (x : RatFunc F) with hy
  revert hx
  induction y using RatFunc.induction_on' with
  | _pq p q hne0 =>
    intro hx
    have hp : p ≠ 0 := by
      by_contra hp0
      simp only [hp0, mk_eq_div, map_zero, zero_div] at hx
      exact (Valuation.IsUniformizer.ne_zero hx) rfl
    simp only [IsUniformizer, RatFunc.mk_eq_div, map_div₀] at hx
    rw [← RatFunc.coePolynomial, ← RatFunc.coePolynomial] at hx
    rw [valuation_case_le_1_eq_π_pow hle h p hp,
    valuation_case_le_1_eq_π_pow hle h q hne0] at hx
    generalize hn : (Associates.mk (OstrowskiFT_primeDef hle h).asIdeal).count
      (Associates.mk (Ideal.span {p})).factors = n
    generalize hm : (Associates.mk (OstrowskiFT_primeDef hle h).asIdeal).count
      (Associates.mk (Ideal.span {q})).factors = m
    simp_all only [ne_eq, Submodule.zero_eq_bot, Ideal.span_singleton_eq_bot, not_false_eq_true,
      Associates.factors_mk, _root_.map_pow]
    clear hn hm -- readability
    have hpi0 : v ↑pi ≠ 0 := by --TODO: lemma pi ≠ 0
      simp only [ne_eq, map_eq_zero]
      change ¬ algebraMap F[X] (RatFunc F) pi = 0
      rw [← map_zero (algebraMap F[X] (RatFunc F)),
         (RatFunc.algebraMap_injective F).eq_iff]
      exact (WellFounded.min_mem degree_lt_wf _ (regular_nontrivial_nonempty h hle)).2
    rw [← zpow_natCast_sub_natCast₀ hpi0] at hx
    · simp only [← IsRankOneDiscrete.valueGroup_genLTOne_eq_generator] at hx ⊢
      set pi' : Γˣ := Units.mk0 _ hpi0
      have : v ↑pi = pi' := by
        rw [Units.val_mk0]
      simp only [this, ← Units.val_zpow_eq_zpow_val, Units.val_inj] at hx ⊢
      have h' : Subgroup.zpowers (pi' ^ ((n : ℤ) - ↑m)) = MonoidWithZeroHom.valueGroup v := by
        rw [hx]
        exact LinearOrderedCommGroup.Subgroup.genLTOne_zpowers_eq_top _
      apply LinearOrderedCommGroup.Subgroup.genLTOne_unique
      · rw  [← Units.val_lt_val, ← this, Units.val_one]
        obtain ⟨hπ, -⟩ := WellFounded.min_mem degree_lt_wf _ (regular_nontrivial_nonempty h hle)
        exact hπ
      · apply le_antisymm
        · intro g hg
          apply MonoidWithZeroHom.mem_valueGroup
          simp only [Subgroup.mem_zpowers_iff] at hg
          obtain ⟨k, hk⟩ := hg
          use ↑pi ^ k
          simp only [map_zpow₀]
          rw [this]
          rw [← Units.val_zpow_eq_zpow_val, hk]
        · exact h' ▸ Subgroup.zpowers_le_of_mem (Subgroup.zpow_mem_zpowers pi' ((n : ℤ) - m))

theorem _root_.Valuation.mem_maximalIdeal_iff' {K Γ₀ : Type*} [Field K]
    [LinearOrderedCommGroupWithZero Γ₀] {v : Valuation K Γ₀} {a : K} :
    a ∈ (algebraMap v.valuationSubring K) '' IsLocalRing.maximalIdeal (v.valuationSubring) ↔
      v a < 1 := by
  simp only [ValuationSubring.algebraMap_apply, mem_image, SetLike.mem_coe, mem_maximalIdeal_iff,
    Subtype.exists, mem_valuationSubring_iff, exists_and_left, exists_prop,
    exists_eq_right_right]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, le_of_lt h⟩⟩

-- TODO: move; clean up
theorem _root_.Valuation.exists_zpow_Uniformizer {K Γ₀ : Type*} [Field K]
    [LinearOrderedCommGroupWithZero Γ₀] {v : Valuation K Γ₀} [IsRankOneDiscrete v]
    {r : K} (hr : r ≠ 0) (x : Uniformizer v) :
    ∃ n : ℤ, ∃ u : (v.valuationSubring)ˣ, r = (x.1 ^ n) * u.1 := by
  obtain ⟨num, den, hd, rfl⟩ := IsFractionRing.div_surjective (A := v.valuationSubring) r
  have hnum : num ≠ 0 := sorry
  have hden : den ≠ 0 := sorry
  have hx0 : (x.val : K) ≠ 0 := sorry
  obtain ⟨n1, u1, h1⟩ := exists_pow_Uniformizer hnum x
  obtain ⟨n2, u2, h2⟩ := exists_pow_Uniformizer hden x
  use ((n1 : ℤ) - n2)
  use u1 * u2⁻¹
  simp only [ValuationSubring.algebraMap_apply, h1, SubmonoidClass.coe_pow, h2, Units.val_mul,
    MulMemClass.coe_mul]
  rw [div_eq_mul_inv]
  rw [zpow_sub₀ hx0, div_eq_mul_inv]
  simp only [mul_inv_rev]
  have : ((u2 : v.valuationSubring) : K)⁻¹ = u2⁻¹ := by
    refine inv_eq_of_mul_eq_one_left ?_
    norm_cast
    simp
  rw [this]
  simp only [zpow_natCast]
  ring

theorem Polynomial.OstrowskiFT_prime --[DecidableEq (Associates (Ideal F[X]))]
   [IsRankOneDiscrete v] :
    v.IsEquiv ((OstrowskiFT_primeDef hle h).valuation (RatFunc F)) := by
  rw [isEquiv_iff_val_le_one]
  intro f
  induction f using RatFunc.induction_on' with
  | _pq p q hne0 =>
    simp only [mk_eq_div, map_div₀]
    have hp0 : p ≠ 0 := sorry
    have hq0 : q ≠ 0 := sorry
    set pi := π with hpi_def
    have hpi : v.IsUniformizer (pi : RatFunc F) := π_isUniformizer hle h
    set w := (OstrowskiFT_primeDef hle h).valuation (RatFunc F) with w_def
    have hw : w.IsRankOneDiscrete := sorry
    have hle' : w RatFunc.X ≤ 1 := sorry
    have h' : ∀ a : F, a ≠ 0 → w (algebraMap F (RatFunc F) a) = 1 := sorry
    have : IsDedekindDomain ↥w.valuationSubring := sorry
    have hpi' : w.IsUniformizer (pi : RatFunc F) := by

      rw [IsUniformizer.iff]
      have : (algebraMap F[X] (RatFunc F)) pi = (pi : RatFunc F) := rfl
      rw [← this, valuation_of_algebraMap, intValuation_def, if_neg]
      have : Ideal.span {pi} = (OstrowskiFT_primeDef hle h).asIdeal := rfl
      rw [this]
      rw [Associates.count_self]
      sorry
      sorry
      /- apply isUniformizer_of_maximalIdeal_eq_span w (r := ⟨pi, by sorry⟩)
      /- have : IsLocalRing.maximalIdeal
        ((OstrowskiFT_primeDef hle h).valuation (RatFunc F)).valuationSubring =
        (OstrowskiFT_primeDef hle h).asIdeal := by -/
      ext y
      have hy : (algebraMap w.valuationSubring (RatFunc F)) y = (y : RatFunc F) := rfl
      simp only [Valuation.mem_maximalIdeal_iff, Ideal.mem_span_singleton',
        Subtype.exists, MulMemClass.mk_mul_mk, mem_valuationSubring_iff]
      simp only [w_def, ← hy]
      rw [valuation_of_algebraMap (OstrowskiFT_primeDef hle h) y, intValuation_def] -/
      sorry
    have : (algebraMap F[X] (RatFunc F)) p = (p : RatFunc F) := rfl
    have that : (algebraMap F[X] (RatFunc F)) q = (q : RatFunc F) := rfl

    simp only [w_def]
    simp only [valuation_of_algebraMap, intValuation_def, if_neg hp0, if_neg hq0]
    simp only [this, that]

    rw [valuation_case_le_1_eq_π_pow hle h p hp0,
      valuation_case_le_1_eq_π_pow hle h q hq0,
     /-  valuation_case_le_1_eq_π_pow hle' h' p hp0 -/]

    /- simp only [ne_eq, ← hpi_def, map_pow]
      _root_.map_pow, π_val hle h,
    RatFunc.coePolynomial, valuation_of_algebraMap, intValuation_apply, intValuationDef, if_neg hp] -/
    sorry
  /- ext f
  rcases em (f = 0) with rfl | hn0
  · simp_all only [_root_.map_zero]
  cases' f using RatFunc.induction_on' with p q
  simp_all only [ne_eq, mk_eq_div, _root_.div_eq_zero_iff, FaithfulSMul.algebraMap_eq_zero_iff,
    or_false, map_div₀]
  rw [← coePolynomial, ← coePolynomial, Polynomial.OstrowskiFT_prime hpos h hnt _ hn0,
    Polynomial.OstrowskiFT_prime hpos h hnt q (by assumption)]  -/

end Associates

section rationalFunction

open RatFunc Valuation FunctionField

theorem RatFunc.adicValuation_not_isEquiv_infty_valuation {Fq : Type*} [Field Fq]
    /- [DecidableEq (RatFunc Fq)] -/ (v : IsDedekindDomain.HeightOneSpectrum (Polynomial Fq)) :
    ¬ (v.valuation _).IsEquiv (inftyValuation Fq) := by
  simp only [isEquiv_iff_val_lt_one, not_forall]
  use 1/X
  simp only [_root_.not_iff, not_lt]
  have hlt : inftyValuation Fq (1/X) < 1 := by simp [inv_lt_one_iff₀, ← ofAdd_zero]
  have hge : 1 ≤ (v.valuation (RatFunc Fq)) (1/X) := by
    simp only [one_div, map_inv₀, one_le_inv_iff₀]
    exact ⟨lt_of_le_of_ne zero_le' (Ne.symm ((v.valuation _).ne_zero_iff.mpr X_ne_zero)),
      v.valuation_le_one (Polynomial.X)⟩
  tauto

theorem RatFunc.inftyValuation_ne_adic {Fq : Type*} [Field Fq] --[DecidableEq (RatFunc Fq)]
    (v : IsDedekindDomain.HeightOneSpectrum (Polynomial Fq)) :
    v.valuation _ ≠ inftyValuation Fq := by
  by_contra h
  exact absurd Valuation.IsEquiv.refl (h ▸ RatFunc.adicValuation_not_isEquiv_infty_valuation v)

namespace RatFunc

variable [hv : IsRankOneDiscrete v]

theorem OstrowskiFT_regular' (hle : v X ≤ 1)
    (h : ∀ a : F, a ≠ 0 → v (algebraMap F (RatFunc F) a) = 1) :
    ∃ (u : HeightOneSpectrum (Polynomial F)), v.IsEquiv (u.valuation _) := by
  classical exact ⟨(OstrowskiFT_primeDef hle h), Polynomial.OstrowskiFT_prime hle h⟩

theorem valuation_isEquiv_infty_or_adic --[DecidableEq (RatFunc F)]
    (h : ∀ a : F, a ≠ 0 → v (algebraMap F (RatFunc F) a) = 1) :
    Xor' (v.IsEquiv (FunctionField.inftyValuation F))
      (∃! (u : HeightOneSpectrum (Polynomial F)), v.IsEquiv (u.valuation _)) := by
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
    obtain ⟨pw, hw⟩ := OstrowskiFT_regular' hlt h
    exact ⟨⟨pw, hw, fun pw' hw' ↦ eq_of_valuation_isEquiv_valuation (hw'.symm.trans hw)⟩,
      fun hv ↦ absurd (hw.symm.trans hv) (RatFunc.adicValuation_not_isEquiv_infty_valuation pw)⟩

theorem OstrowskiFT_regular -- [DecidableEq (RatFunc F)]
    (h : ∀ a : F, a ≠ 0 → v (algebraMap F (RatFunc F) a) = 1)
    (hni : ¬ v.IsEquiv (FunctionField.inftyValuation F)) :
    ∃! (u : HeightOneSpectrum (Polynomial F)), v.IsEquiv (u.valuation _) :=
  (valuation_isEquiv_infty_or_adic h).or.resolve_left hni

end RatFunc

end rationalFunction

section Fintype

namespace RatFunc

open FunctionField IsDedekindDomain Multiplicative RatFunc Set WithZero

variable {Fq F Γ : Type*}  [Field Fq] [Fintype Fq] [LinearOrderedCommGroupWithZero Γ]
  (v : Valuation (RatFunc Fq) Γ)

variable [v.IsRankOneDiscrete]

/-- Ostrowski's Theorem for `Fq(t)` with `Fq` a finite field. -/
theorem valuation_isEquiv_infty_or_adic_of_fintype  : --[DecidableEq (RatFunc Fq)] :
    Xor' (v.IsEquiv (FunctionField.inftyValuation Fq))
      (∃! (u : HeightOneSpectrum (Polynomial Fq)), v.IsEquiv (u.valuation _)) :=
  valuation_isEquiv_infty_or_adic (valuation_algebraMap_eq_zero v)

theorem OstrowskiFqT_regular --[DecidableEq (RatFunc Fq)]
    (hv : ¬ v.IsEquiv (FunctionField.inftyValuation Fq)) :
    ∃! (u : HeightOneSpectrum (Polynomial Fq)), v.IsEquiv (u.valuation _) :=
  (valuation_isEquiv_infty_or_adic_of_fintype v).or.resolve_left hv

end RatFunc

end Fintype

end Integers
