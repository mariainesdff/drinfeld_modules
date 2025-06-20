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


/-
See PR #24254. -/
section MathlibPR
variable {Fq F : Type*} [Field Fq] [Field F] [Algebra Fq F]

open Polynomial in
lemma Polynomial.valuation_aeval_monomial_eq_valuation_pow {Γ₀ : Type*}
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation F Γ₀) (w : F) (n : ℕ) {a : Fq}
    (hv : ∀ a : Fq, a ≠ 0 → v (algebraMap Fq F a) = 1)
    (ha : a ≠ 0) : v ((monomial n a).aeval w) = (v w) ^ n := by
  simp [← C_mul_X_pow_eq_monomial, _root_.map_mul, _root_.map_pow,
    RatFunc.algebraMap_X, one_mul, hv a ha]

open Valuation Polynomial in
theorem Polynomial.valuation_eq_valuation_X_pow_natDegree_of_one_lt_valuation_X {Γ₀ : Type*}
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation F Γ₀) (w : F) (hpos : 1 < v w)
    (hv : ∀ a : Fq, a ≠ 0 → v (algebraMap Fq F a) = 1)
    {p : Polynomial Fq} (hp : p ≠ 0) :
    v (p.aeval w) = v w ^ p.natDegree := by
  have h0 : w ≠ 0 := by rw [← v.ne_zero_iff]; aesop
  rw [← Polynomial.valuation_aeval_monomial_eq_valuation_pow _ _ _ hv ((Polynomial.leadingCoeff_ne_zero).mpr hp)]
  nth_rw 1 [Polynomial.as_sum_range p, map_sum]
  apply map_sum_eq_of_lt _ (by simp) (by simp only [Polynomial.coeff_natDegree,
    Polynomial.aeval_monomial, map_mul, map_pow, ne_eq, mul_eq_zero, map_eq_zero,
    Polynomial.leadingCoeff_eq_zero, hp, pow_eq_zero_iff', h0, false_and, or_self,
    not_false_eq_true];)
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


end MathlibPR

namespace PseudoDivisor

open Function Multiplicative Set Valuation Algebra IsLocalRing

/-
## Notation
In what follows, `F` is a function field over `Fq`, a finite field.

-/

open RatFunc

variable {Fq F : Type*} [Field Fq] [Field F]

variable [Algebra (RatFunc Fq) F]

/-- The Algebra given by the composition of `RatFunc.C` and the inclusion `ι` given by
the `FunctionField` instance.
Question : Is this ok to have as an instance? Does it create diamonds? -/
instance : Algebra Fq F := ((algebraMap (RatFunc Fq) F).comp (algebraMap Fq (RatFunc Fq))).toAlgebra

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
    algebraMap_mem' := fun r ↦ ⟨C r, rfl⟩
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

open ValuationRing

theorem Prime.IsTranscendental (hv : ∀ a : Fq, a ≠ 0 → (valuation R F) (algebraMap Fq F a) = 1)
    (y : R) (h0 : y ≠ 0) (hy : y ∈ IsLocalRing.maximalIdeal R) :
    Transcendental Fq y := by
  rw [← ValuationSubring.coe_mem_nonunits_iff, ValuationSubring.mem_nonunits_iff] at hy
  obtain ⟨y, property⟩ := y
  simp_all
  unfold Transcendental
  contrapose! hy
  by_contra!
  rw [Valuation.val_lt_one_iff _ (by contrapose! h0; aesop)] at this
  replace ha : IsAlgebraic Fq ((⟨y, property⟩ : R) : F) := IsAlgebraic.algebraMap hy
  rw [← IsAlgebraic.inv_iff] at ha
  obtain ⟨p, hpnt, hp⟩ := ha
  suffices R.valuation (y⁻¹) ^ p.natDegree = 0 by
    simp_all
  rw [← Polynomial.valuation_eq_valuation_X_pow_natDegree_of_one_lt_valuation_X
    R.valuation _ (by exact_mod_cast this) hv] <;> simp_all

/-
Instead of showing that `¬ isUnit → Trans` one could show that
every (nonzero) algebraic element is a unit.

To do this, use the relation for `w` that says that `∃p, p(w) = 0` and thus
we can write `v(aₙwⁿ) = v(∑ aᵢwⁱ)` obtaining `v(aₙwⁿ) = maxᵢ v(aᵢwⁱ)` and so
`v(w)` has to be `1`.
-/
open Ideal in
theorem Prime.IsTranscendental_exists [nt : Valuation.IsNontrivial (valuation R F)]
    (hv : ∀ a : Fq, a ≠ 0 → (valuation R F) (algebraMap Fq F a) = 1) : ∃ y : R,
    y ∈ IsLocalRing.maximalIdeal R ∧ Transcendental Fq y := by
  obtain ⟨a, ha⟩ := Valuation.IsNontrivial.exist_nontrivial_integer (valuation R F)
  obtain ha2 : a.val ∈ (valuation R F).integer := by rw [Valuation.mem_integer_iff]; order
  obtain ⟨b, hb⟩ := (ValuationRing.mem_integer_iff _ _ _).mp ha2
  use b
  constructor
  · rw [← ValuationSubring.coe_mem_nonunits_iff, ValuationSubring.mem_nonunits_iff]
    aesop
  · obtain ⟨val, property⟩ := b
    subst hb
    apply Prime.IsTranscendental _ hv ⟨a, property⟩ (by rw [ne_eq, ← Subring.coe_eq_zero_iff]; simp)
    rwa [← ValuationSubring.coe_mem_nonunits_iff, ValuationSubring.mem_nonunits_iff]

variable [FunctionField Fq F]

#check (ResidueField R)
local notation "P" => (ResidueField R)

open Polynomial in
example {y : F} (ht : Transcendental Fq y) :
    (Polynomial Fq ⧸ Ideal.span {(Polynomial.X : Polynomial Fq) - Polynomial.C 0}) ≃ₐ[Fq] Fq := by
  exact Polynomial.quotientSpanXSubCAlgEquiv 0

def _root_.Algebra.Equiv_adjoin_quotient_self {y : F} (ht : Transcendental Fq y) :
    adjoin Fq {y} ⧸ Ideal.span {(⟨y, self_mem_adjoin_singleton Fq y⟩ : adjoin Fq {y})} ≃+* Fq := by
  sorry

theorem extr1 {y : R} (hy : y ∈ IsLocalRing.maximalIdeal R) (ht : Transcendental Fq y) :
    Ideal.span {(⟨y, self_mem_adjoin_singleton Fq y⟩ : adjoin Fq {y})}
    = Ideal.comap (algebraMap (Algebra.adjoin Fq {y}) R) (IsLocalRing.maximalIdeal R) := by
  ext x
  simp only [Ideal.mem_comap]
  constructor
  · intro hx
    convert Ideal.mem_map_of_mem (algebraMap ↥(Algebra.adjoin Fq {y}) ↥R) hx
    simp [Ideal.map_span]
    sorry
  · intro hx
    simp [← SetLike.mem_coe] at hx ⊢
    rw [← Function.Injective.mem_set_image (f := (algebraMap ↥(Algebra.adjoin Fq {y}) ↥R)) ( by sorry)]
    convert hx
    sorry

#check (IsScalarTower.toAlgHom Fq R F)
#check RingHom.adjoin_algebraMap

section Algebra

variable {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
variable [Algebra A B] [Algebra B C] [Algebra A C] [IsScalarTower A B C] (a : B)

open Algebra

def RingHom.ofAlgebra.adjoin_algebraMap : Algebra.adjoin A {a} →+* Algebra.adjoin A {(algebraMap B C) a} :=
  RingHom.codRestrict (((Algebra.ofId B C).restrictScalars A).comp
    (Subalgebra.val (Algebra.adjoin A {a}))) _
    (fun x ↦ by
    simp [← Set.image_singleton, Algebra.adjoin_algebraMap, -AlgHom.map_adjoin_singleton]
    use x
    simp
    rfl)

@[simp]
theorem RingHom.ofAlgebra.adjoin_algebraMap_apply (x : Algebra.adjoin A {a}) :
    (RingHom.ofAlgebra.adjoin_algebraMap a x (C := C) : C) = algebraMap B C x := rfl

open Polynomial in
theorem Algebra.adjoin_mem_exists_aeval (b : B) (h : b ∈ Algebra.adjoin A {a}) :
    ∃ p : A[X], aeval a p = b := by
  rw [Algebra.adjoin_singleton_eq_range_aeval] at h
  simp_all

open Polynomial in
theorem Algebra.adjoin_mem_exists_aeval' (b : Algebra.adjoin A {a}) :
    ∃ p : A[X], aeval a p = b := by
  have : (b : B) ∈ Algebra.adjoin A {a} := by simp
  set y := (b : B) with h
  rw [Algebra.adjoin_singleton_eq_range_aeval] at this
  simp_all

theorem RingHom.ofAlgebra.adjoin_algebraMap_surjective :
    Surjective (RingHom.ofAlgebra.adjoin_algebraMap (A := A) a (C := C)) := by
  intro b
  obtain ⟨p, hp⟩ := Algebra.adjoin_mem_exists_aeval' (A := A) ((algebraMap B C) a) b
  rw [Algebra.adjoin_singleton_eq_range_aeval] at b
  use ⟨p.aeval a, by exact Polynomial.aeval_mem_adjoin_singleton A a⟩
  aesop (add safe ((Polynomial.aeval_algebraMap_apply C a p).symm))

instance instAlgebraAdjoin_algebraMap :
    Algebra (Algebra.adjoin A {a}) (Algebra.adjoin A {(algebraMap B C) a}) :=
  RingHom.toAlgebra (RingHom.ofAlgebra.adjoin_algebraMap a)

instance instIsScalarTowerAdjoin_algebraMap :
    IsScalarTower (Algebra.adjoin A {a}) (Algebra.adjoin A {(algebraMap B C) a}) C :=
  IsScalarTower.of_algebraMap_eq' (by rfl)

end Algebra

set_option maxHeartbeats 2000000
open IntermediateField
theorem lift_LinearIndependent_family {ι : Type*} (y : R) (hy : y ∈ IsLocalRing.maximalIdeal R)
    (h0 : y ≠ 0) (hv : ∀ a : Fq, a ≠ 0 → (valuation R F) (algebraMap Fq F a) = 1)
    (b : ι → P) (h : LinearIndependent Fq b) : ∃ b' : ι → F, LinearIndependent Fq⟮(y : F)⟯ b' := by
  have ht : Transcendental Fq y := Prime.IsTranscendental _ hv y h0 hy
  use Subtype.val ∘ (Quotient.out ∘ b)
  letI h1 := algebraAdjoinAdjoin.instAlgebraSubtypeMemSubalgebraAdjoinAdjoin Fq {(y : F)}
  letI h2 := algebraAdjoinAdjoin.instIsFractionRingSubtypeMemSubalgebraAdjoinAdjoin Fq {(y : F)}
  letI h3 := algebraAdjoinAdjoin.instIsScalarTowerSubtypeMemSubalgebraAdjoinAdjoin_1 Fq {(y : F)} F
  rw [← LinearIndependent.iff_fractionRing (Algebra.adjoin Fq {(y : F)}) Fq⟮(y : F)⟯]
  suffices LinearIndependent ((Algebra.adjoin Fq {y})) (Quotient.out ∘ b) by
    rw [show (y : F) = algebraMap R F y by rfl]
    apply LinearIndependent.map_of_surjective_injective
      this (RingHom.ofAlgebra.adjoin_algebraMap y) (Subring.subtype R.toSubring).toAddMonoidHom
    · exact RingHom.ofAlgebra.adjoin_algebraMap_surjective y
    · aesop
    · aesop
  by_contra!
  simp [not_linearIndependent_iff] at this
  obtain ⟨s, f, hf, i, hi1, hi2⟩ := this
  suffices ¬ LinearIndependent Fq b by simp_all
  simp [not_linearIndependent_iff]
  clear h1 h2 h3 -- wlog fails if there are `let` hyps in the goal.
  wlog hwlog : ∃ i ∈ s, ¬ (⟨(y), self_mem_adjoin_singleton Fq (y)⟩ : Algebra.adjoin Fq {(y)}) ∣ f i
  · simp only [ZeroMemClass.coe_eq_zero, not_forall, Classical.not_imp,
    exists_and_left, not_and, not_exists, not_not] at hwlog
    /-
    Here I need to get `f'` such that `f i = y^n * f' i` and `n` is the greatest
    natural number such that `∀ i, y^n ∣ f i`.
    -/
    --specialize this (Fq := Fq) R y ht b h s f hf
    -- comap (algebraMap Algebra.adjoin Fq {y} R) (Ideal.span {y})
    sorry
  push_cast at hf
  simp [Algebra.smul_def] at hf
  use s
  let p := IsLocalRing.maximalIdeal R
  let yF := Ideal.comap (algebraMap (Algebra.adjoin Fq {y}) R) p
  letI : Algebra (↥(Algebra.adjoin Fq {y}) ⧸
      Ideal.comap (algebraMap ↥(Algebra.adjoin Fq {y}) ↥R) p) (ResidueField R) :=
    Ideal.quotientAlgebra (A := R) (R := Algebra.adjoin Fq {(y)}) (I := p)
  suffices ∃ g : ι → Algebra.adjoin Fq {y} ⧸ yF,
      ∑ i ∈ s, g i • b i = 0 ∧ ∃ i ∈ s, ¬g i = 0 by sorry
  simp [Algebra.smul_def]
  use Ideal.Quotient.mk (Ideal.comap (algebraMap ↥(Algebra.adjoin Fq {y}) ↥R) p) ∘ f
  constructor
  · simpa using congrArg (Ideal.Quotient.mk p) hf
  · obtain ⟨j, hjmem, hjne⟩ := hwlog
    use j
    refine ⟨hjmem, ?_⟩
    simp
    contrapose! hjne
    simp only [Ideal.Quotient.eq_zero_iff_mem] at hjne
    rw [← Ideal.Quotient.eq_zero_iff_dvd, Ideal.Quotient.eq_zero_iff_mem]
    suffices Ideal.comap (algebraMap ↥(Algebra.adjoin Fq {y}) ↥R) p ≤
      Ideal.span {(⟨y, self_mem_adjoin_singleton Fq y⟩ : adjoin Fq {y})} from this hjne

    suffices (algebraMap _ R (f j)) ∈ Ideal.span {y} by sorry
    sorry
    -- apply ((Ideal.span_singleton_le_iff_mem p).mpr hy) hjne

    -- convert hjne
    -- · exact extr1 R ht
    -- · exact extr1 R ht
    -- · exact extr1 R ht
    -- · exact extr1 R ht
    -- · exact extr1 R ht



  -- let f' := Ideal.Quotient.mk
  --   (Ideal.span {(⟨y, self_mem_adjoin_singleton Fq y⟩ : Algebra.adjoin Fq {y})}) ∘ f
  -- let f'' := (Equiv_adjoin_quotient_self ht) ∘ f'
  -- have hf' : ∑ x ∈ s, f'' x • (Subtype.val (Quotient.out (b x)) : F) = 0 := by
  --   convert hf
  --   ext
  --   unfold f''
  --   simp
  --let b' : ι → Fq := Quotient.mk ∘ f



theorem t1 (y : R)  [FiniteDimensional Fq⟮(y : F)⟯ F] : FiniteDimensional Fq P := by
  obtain ⟨j, ⟨b'⟩⟩ := Basis.exists_basis Fq P
  have : Finite (↑j) := by
    obtain ⟨b₀, hb⟩ :=
      lift_LinearIndependent_family R y (ι := ↥j) sorry (⇑b') (Basis.linearIndependent b')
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
  replace hyt : Transcendental Fq y := by
    rw [show Transcendental Fq (y : F) = Transcendental Fq (algebraMap R F y) by rfl] at hyt
    simp_rw [Transcendental] at *
    contrapose! hyt
    exact IsAlgebraic.algebraMap hyt
  apply t1 _ (y)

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
