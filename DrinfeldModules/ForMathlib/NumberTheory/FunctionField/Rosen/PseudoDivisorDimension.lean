import Mathlib.LinearAlgebra.Dimension.Basic
import Mathlib.NumberTheory.FunctionField
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.LinearAlgebra.TensorProduct.Submodule
import Mathlib.RingTheory.Valuation.ValuationRing
import Mathlib.Tactic
import DrinfeldModules.ForMathlib.NumberTheory.FunctionField.Rosen.ConstantExtensions
import DrinfeldModules.ForMathlib.NumberTheory.FunctionField.Rosen.FiniteOverAdjoinTranscendental


noncomputable section

namespace PseudoDivisor

open Function Multiplicative Set Valuation Algebra IsLocalRing


/-
## Notation
In what follows, `F` is a function field over `Fq`, a finite field.

-/

open RatFunc

variable {Fq F : Type*} [Field Fq] [Fintype Fq] [Field F]

variable [Algebra (RatFunc Fq) F] [FunctionField Fq F]

/-- The Algebra given by the composition of `RatFunc.C` and the inclusion `ι` given by
the `FunctionField` instance.
Question : Is this ok to have as an instance? Does it create diamonds? -/
instance : Algebra Fq F := ((algebraMap (RatFunc Fq) F).comp (algebraMap Fq (RatFunc Fq))).toAlgebra

abbrev test := (Set.range (algebraMap (RatFunc Fq) F))

theorem FunctionField.baseField_mem_IntermediateField :
    ∀ r, (algebraMap Fq F) r ∈ (Set.range (algebraMap (RatFunc Fq) F)) :=
  fun r ↦ ⟨C r, rfl⟩

#check IntermediateField

def FunctionField.IntermediateField_RatFunc : IntermediateField Fq F where
    carrier := (Set.range (algebraMap (RatFunc Fq) F))
    mul_mem' ha hb := by
      simp_all
      obtain ⟨x, hx⟩ := ha
      obtain ⟨y, hy⟩ := hb
      use (x * y)
      simp_all
    add_mem' ha hb := by
      simp_all
      obtain ⟨x, hx⟩ := ha
      obtain ⟨y, hy⟩ := hb
      use (x + y)
      simp_all
    algebraMap_mem' := FunctionField.baseField_mem_IntermediateField
    inv_mem' := by
      simp_all
      intro w
      use (w⁻¹)
      simp_all

/-
TODO :
- [F : Fq(x)] is finite given by functionField_iff.
- The valuation ring is constant across the equivalence class of a valuation.
- So R would simply be v.
-/

variable (R : ValuationSubring F)
variable [Algebra Fq R] [IsScalarTower Fq R F]



def _root_.Valuation.degree : ℕ := Module.finrank Fq (ResidueField R)

theorem Valuation.IsNontrivial.exist_nontrivial_integer {Γ₀ : Type*}
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation F Γ₀)
    [nt : v.IsNontrivial] : ∃ y : Fˣ, v y < 1 := by
  obtain ⟨x, hx⟩ := Valuation.isNontrivial_iff_exists_unit.mp nt
  rcases (Valuation.val_le_one_or_val_inv_lt_one v x) with h | h
  · use x; order
  · use x⁻¹; simp_all

open Polynomial in
lemma Polynomial.valuation_aeval_monomial_eq_valuation_pow {Γ₀ : Type*}
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation F Γ₀) (w : F) (n : ℕ) {a : Fq}
    (hv : ∀ a : Fq, a ≠ 0 → v (algebraMap Fq F a) = 1)
    (ha : a ≠ 0) : v ((monomial n a).aeval w) = (v w) ^ n := by
  simp [← C_mul_X_pow_eq_monomial, _root_.map_mul, _root_.map_pow,
    RatFunc.algebraMap_X, one_mul, hv a ha]

open Polynomial in
theorem Polynomial.valuation_eq_valuation_X_pow_natDegree_of_one_lt_valuation_X {Γ₀ : Type*}
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation F Γ₀) (w : F) (hpos : 1 < v w)
    (hv : ∀ a : Fq, a ≠ 0 → v (algebraMap Fq F a) = 1)
    {p : Polynomial Fq} (hp : p ≠ 0) (hw : w ≠ 0) :
    v (p.aeval w) = v w ^ p.natDegree := by
  rw [← Polynomial.valuation_aeval_monomial_eq_valuation_pow _ _ _ hv ((Polynomial.leadingCoeff_ne_zero).mpr hp)]
  nth_rw 1 [Polynomial.as_sum_range p, map_sum]
  apply map_sum_eq_of_lt _ (by simp) (by simp [hp, hw])
  intro i hi
  simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_singleton, Nat.lt_add_one_iff,
    ← lt_iff_le_and_ne] at hi
  simp_all only [ne_eq, RatFunc.algebraMap_eq_C, ← Polynomial.C_mul_X_pow_eq_monomial, _root_.map_mul,
    RatFunc.algebraMap_C, _root_.map_pow, RatFunc.algebraMap_X, Polynomial.coeff_natDegree,
    Polynomial.leadingCoeff_eq_zero, not_false_eq_true, one_mul, gt_iff_lt]
  by_cases h0 : (p.coeff i) = 0
  · simp [h0, _root_.map_zero, zero_mul, one_mul, hv p.leadingCoeff ((Polynomial.leadingCoeff_ne_zero).mpr hp)]
    exact pow_pos (lt_trans zero_lt_one hpos) p.natDegree
  simp [h0, _root_.map_zero, zero_mul, one_mul, hv p.leadingCoeff ((Polynomial.leadingCoeff_ne_zero).mpr hp)]
  simp [hv _ h0, one_mul, pow_lt_pow_right₀ hpos hi]

open ValuationRing
open Ideal in
theorem Prime.IsTranscendental_exists [nt : Valuation.IsNontrivial (valuation R F)]
    (hv : ∀ a : Fq, a ≠ 0 → (valuation R F) (algebraMap Fq F a) = 1) : ∃ y : R,
    y ∈ IsLocalRing.maximalIdeal R ∧ Transcendental Fq y := by
  obtain ⟨a, ha⟩ :=
    Valuation.IsNontrivial.exist_nontrivial_integer (F := F) (nt := nt) (valuation R F)
  obtain ha2 : a.val ∈ (valuation R F).integer := by rw [Valuation.mem_integer_iff]; order
  rw [ValuationRing.mem_integer_iff] at ha2
  obtain ⟨b, hb⟩ := ha2
  use b
  constructor
  · rw [← ValuationSubring.coe_mem_nonunits_iff]
    simp [ValuationSubring.mem_nonunits_iff]
    aesop
  · simp_all only [ne_eq, ValuationSubring.algebraMap_apply]
    obtain ⟨val, property⟩ := b
    subst hb
    unfold Transcendental
    contrapose! ha
    apply le_of_eq
    apply Eq.symm
    obtain prop := (ValuationSubring.valuation_le_one_iff _ _).mpr property
    rw [show (valuation (↥R) F) = R.valuation by rfl]
    by_contra!
    replace this : R.valuation ↑a < 1 := lt_of_le_of_ne prop this
    rw [Valuation.val_lt_one_iff _ (by simp)] at this
    replace ha : IsAlgebraic Fq ((⟨↑a, property⟩ : R) : F) := by
      rw [show IsAlgebraic Fq ((⟨↑a, property⟩ : R) : F) =
        IsAlgebraic Fq (algebraMap R F (⟨↑a, property⟩ : R)) by rfl]
      exact IsAlgebraic.algebraMap ha
    rw [← IsAlgebraic.inv_iff] at ha
    unfold IsAlgebraic at ha
    obtain ⟨p, hpnt, hp⟩ := ha
    suffices R.valuation (↑a⁻¹) ^ p.natDegree = 0 by
      simp_all
    rw [← Polynomial.valuation_eq_valuation_X_pow_natDegree_of_one_lt_valuation_X] <;> simp_all
    exact hv

local notation "P" => (ResidueField R)

def _root_.Algebra.Equiv_adjoin_quotient_self {y : F} (ht : Transcendental Fq y) :
    adjoin Fq {y} ⧸ Ideal.span {(⟨y, self_mem_adjoin_singleton Fq y⟩ : adjoin Fq {y})} ≃+* Fq := by
  sorry

open IntermediateField
theorem lift_LinearIndependent_family {ι : Type*} (y : F) (ht : Transcendental Fq y)
    (b : ι → P) (h : LinearIndependent Fq b) : ∃ b' : ι → F, LinearIndependent Fq⟮y⟯ b' := by
  use Subtype.val ∘ (Quotient.out ∘ b)
  letI h1 := algebraAdjoinAdjoin.instAlgebraSubtypeMemSubalgebraAdjoinAdjoin Fq {y}
  letI h2 := algebraAdjoinAdjoin.instIsFractionRingSubtypeMemSubalgebraAdjoinAdjoin Fq {y}
  letI h3 := algebraAdjoinAdjoin.instIsScalarTowerSubtypeMemSubalgebraAdjoinAdjoin_1 Fq {y} F
  by_contra!
  rw [← LinearIndependent.iff_fractionRing (Algebra.adjoin Fq {y}) Fq⟮y⟯] at this
  simp [not_linearIndependent_iff] at this
  obtain ⟨s, f, hf, i, hi1, hi2⟩ := this
  suffices ¬ LinearIndependent Fq b by simp_all
  simp [not_linearIndependent_iff]
  clear h1 h2 h3 -- wlog fails if there are `let` hyps in the goal.
  wlog hwlog : ∃ i ∈ s, ¬ (⟨y, self_mem_adjoin_singleton Fq y⟩ : Algebra.adjoin Fq {y}) ∣ f i
  · simp only [ZeroMemClass.coe_eq_zero, not_forall, Classical.not_imp,
    exists_and_left, not_and, not_exists, not_not] at hwlog
    /-
    Here I need to get `f'` such that `f i = y^n * f' i` and `n` is the greatest
    natural number such that `∀ i, y^n ∣ f i`.
    -/
    specialize this (Fq := Fq) R y ht b h s f hf
    sorry
  /-
  Now quotient by `P` to recover the initial `b` vector and coeffs `f'` over `Fq`.
  -/
  sorry



  -- let f' := Ideal.Quotient.mk
  --   (Ideal.span {(⟨y, self_mem_adjoin_singleton Fq y⟩ : Algebra.adjoin Fq {y})}) ∘ f
  -- let f'' := (Equiv_adjoin_quotient_self ht) ∘ f'
  -- have hf' : ∑ x ∈ s, f'' x • (Subtype.val (Quotient.out (b x)) : F) = 0 := by
  --   convert hf
  --   ext
  --   unfold f''
  --   simp
  --let b' : ι → Fq := Quotient.mk ∘ f



theorem t1 (y : F) (ht : Transcendental Fq y) [FiniteDimensional Fq⟮y⟯ F] : FiniteDimensional Fq P := by
  obtain ⟨j, ⟨b'⟩⟩ := Basis.exists_basis Fq P
  have : Finite (↑j) := by
    obtain ⟨b₀, hb⟩ :=
      lift_LinearIndependent_family R y (ι := ↥j) ht (⇑b') (Basis.linearIndependent b')
    apply LinearIndependent.finite hb
  apply FiniteDimensional.of_fintype_basis b'
/-
TODO:
We have shown that [K : F(y)] is finite. We can use this to show the following:
-/
--instance : FaithfulSMul R F := FaithfulSMul.of_field_isFractionRing R F F F

instance [nt : (valuation (↥R) F).IsNontrivial]
    (hv : ∀ a : Fq, a ≠ 0 → (valuation R F) (algebraMap Fq F a) = 1)
    : FiniteDimensional Fq P := by
  obtain ⟨y, hymem, hyt⟩ := Prime.IsTranscendental_exists _ hv
  letI := finiteDimensional_of_transcendental' (Fq := Fq) (K := F) (y := y)
  replace hyt := (by simpa [← transcendental_algebraMap_iff
                        (algebraMap_injective_of_field_isFractionRing R F F F)] using hyt)
  specialize this hyt
  apply t1 _ (y : F) hyt

#exit
theorem Valuation.degree_pos : (v).degree (Fq := Fq) > 0 := by
  apply Module.finrank_pos

open Valuation
-- TODO : think about name
/- We could also encode general divisors with a function `P/∼ → ℕ` that represent
the coefficients of the divisors. -/
/- I think we can assume that it is discrete and prove and the case
* v (π) from it. -/
/-- This a characterization `L(nP)` in terms of valuations-/
def LSpace (n : ℤ) : Submodule Fq F where
  carrier := {x : F | (∀ (w : Valuation F ℤₘ₀) (_ : ¬ w.IsEquiv v), w x ≤ 1) ∧
    v x ≤ ofAdd n}
  add_mem' := by
    intro a b ha hb
    constructor
    simp_all
    · intro w hw
      apply le_trans (Valuation.map_add w _ _) (max_le (ha.1 w hw) (hb.1 w hw))
    · apply le_trans (Valuation.map_add v _ _) (max_le (ha.2) (hb.2))
  zero_mem' := by simp
  smul_mem' := by
    simp_all
    intro c x hx hv
    constructor
    · intro w hw
      rw [Algebra.smul_def, Valuation.map_mul]
      apply mul_le_one₀ _ (by simp) (by simp_all only [not_false_eq_true])
      sorry -- (w ((algebraMap Fq F) c) ≤ 1) Proved in Ostrowski
    · rw [Algebra.smul_def, Valuation.map_mul]
      apply le_trans _ hv
      suffices (v ((algebraMap Fq F) c) ≤ 1) by
        simpa using mul_le_mul this (le_refl _) (by simp) (by simp)
      sorry -- Proved in Ostrowski

def dim (n : ℤ) := Module.rank Fq (LSpace (Fq := Fq) v n)
