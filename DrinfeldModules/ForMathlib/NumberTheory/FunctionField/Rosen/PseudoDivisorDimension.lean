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
import DrinfeldModules.ForMathlib.NumberTheory.FunctionField.Ostrowski



noncomputable section

/-
See PR #24254. -/
-- section MathlibPR
-- variable {Fq F : Type*} [Field Fq] [Field F] [Algebra Fq F]

-- open Polynomial in
-- lemma Polynomial.valuation_aeval_monomial_eq_valuation_pow {Γ₀ : Type*}
--     [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation F Γ₀) (w : F) (n : ℕ) {a : Fq}
--     (hv : ∀ a : Fq, a ≠ 0 → v (algebraMap Fq F a) = 1)
--     (ha : a ≠ 0) : v ((monomial n a).aeval w) = (v w) ^ n := by
--   simp [← C_mul_X_pow_eq_monomial, _root_.map_mul, _root_.map_pow,
--     RatFunc.algebraMap_X, one_mul, hv a ha]

-- open Valuation Polynomial in
-- theorem Polynomial.valuation_eq_valuation_X_pow_natDegree_of_one_lt_valuation_X {Γ₀ : Type*}
--     [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation F Γ₀) (w : F) (hpos : 1 < v w)
--     (hv : ∀ a : Fq, a ≠ 0 → v (algebraMap Fq F a) = 1) {p : Fq[X]} (hp : p ≠ 0) :
--     v (p.aeval w) = v w ^ p.natDegree := by
--   have h0 : w ≠ 0 := by rw [← v.ne_zero_iff]; aesop
--   rw [← valuation_aeval_monomial_eq_valuation_pow _ _ _ hv ((leadingCoeff_ne_zero).mpr hp)]
--   nth_rw 1 [as_sum_range p, map_sum]
--   apply map_sum_eq_of_lt _ (by simp) (by simp only [coeff_natDegree,
--     aeval_monomial, map_mul, map_pow, ne_eq, mul_eq_zero, map_eq_zero,
--     leadingCoeff_eq_zero, hp, pow_eq_zero_iff', h0, false_and, or_self,
--     not_false_eq_true];)
--   intro i hi
--   simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_singleton, Nat.lt_add_one_iff,
--     ← lt_iff_le_and_ne] at hi
--   simp_all only [ne_eq, RatFunc.algebraMap_eq_C, ← C_mul_X_pow_eq_monomial, _root_.map_mul,
--     RatFunc.algebraMap_C, _root_.map_pow, RatFunc.algebraMap_X, coeff_natDegree,
--     leadingCoeff_eq_zero, not_false_eq_true, one_mul, gt_iff_lt]
--   by_cases h0 : (p.coeff i) = 0
--   · simp [h0, _root_.map_zero, zero_mul, one_mul, hv p.leadingCoeff ((leadingCoeff_ne_zero).mpr hp)]
--     exact pow_pos (lt_trans zero_lt_one hpos) p.natDegree
--   simp [h0, _root_.map_zero, zero_mul, one_mul, hv p.leadingCoeff ((leadingCoeff_ne_zero).mpr hp)]
--   simp [hv _ h0, one_mul, pow_lt_pow_right₀ hpos hi]


-- end MathlibPR

section Polynomial

open Polynomial
-- TODO: PR this?
theorem Polynomial.aeval_sub {R : Type u} {A : Type z}
    [CommRing R] [Ring A] [Algebra R A] {p q : R[X]} (x : A) :
    (aeval x) (p - q) = (aeval x) p - (aeval x) q := by
  rw [map_sub]

end Polynomial

section Subring

@[simp]
theorem Subsemiring.mk_eq_zero {R : Type*} [Semiring R] {S : Subsemiring R} (r : R)
    (hr : r ∈ S) :
  (⟨r, hr⟩ : S) = 0 ↔ r = 0 := by simp [← SetLike.coe_eq_coe]

@[simp]
theorem Subsemiring.val_zero_eq {R : Type*} [Semiring R] {S : Subsemiring R} (s : S) :
  S.subtype (s : S) = (0 : R) ↔ s = 0 := by simp

@[simp]
theorem Subring.val_zero_eq {R : Type*} [Ring R] {S : Subring R} (s : S) :
  S.subtype (s : S) = (0 : R) ↔ s = 0 := by simp

end Subring

namespace PseudoDivisor

open Function Multiplicative Set Valuation Algebra IsLocalRing

/-
## Notation
In what follows, `F` is a function field over `Fq`, a finite field.
-/

variable {Fq F : Type*} [Field Fq] [Field F]

variable [Algebra (RatFunc Fq) F]

/-- The Algebra given by the composition of `RatFunc.C` and the inclusion `ι` given by
the `FunctionField` instance.
Question : Is this ok to have as an instance? Does it create diamonds? -/
instance : Algebra Fq F := ((algebraMap (RatFunc Fq) F).comp (algebraMap Fq (RatFunc Fq))).toAlgebra

open RatFunc in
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

open Polynomial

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
  rw [← valuation_aeval_eq_valuation_X_pow_natDegree_of_one_lt_valuation_X
    (v := R.valuation) _ _ hv _ (by exact_mod_cast this)] <;> simp_all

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

section Algebra

section CommRing

variable {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
variable [Algebra A B] [Algebra B C] [Algebra A C] [IsScalarTower A B C] (a : B)

open Algebra

def RingHom.ofAlgebra.adjoin_algebraMap :
    Algebra.adjoin A {a} →+* Algebra.adjoin A {(algebraMap B C) a} :=
  RingHom.codRestrict (((Algebra.ofId B C).restrictScalars A).comp
    (Subalgebra.val (Algebra.adjoin A {a}))) _
    (fun x ↦ by
     simp [← Set.image_singleton, Algebra.adjoin_algebraMap, -AlgHom.map_adjoin_singleton]
     use x
     simp [Algebra.ofId_apply]) -- This lemma should be a simp lemma

@[simp]
theorem RingHom.ofAlgebra.adjoin_algebraMap_apply (x : Algebra.adjoin A {a}) :
    (RingHom.ofAlgebra.adjoin_algebraMap a x (C := C) : C) = algebraMap B C x := rfl

theorem Algebra.adjoin_mem_exists_aeval (b : B) (h : b ∈ Algebra.adjoin A {a}) :
    ∃ p : A[X], aeval a p = b := by
  rw [Algebra.adjoin_singleton_eq_range_aeval] at h
  simp_all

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
  use ⟨p.aeval a, by exact aeval_mem_adjoin_singleton A a⟩
  aesop (add safe ((aeval_algebraMap_apply C a p).symm))

instance instAlgebraAdjoin_algebraMap :
    Algebra (Algebra.adjoin A {a}) (Algebra.adjoin A {(algebraMap B C) a}) :=
  RingHom.toAlgebra (RingHom.ofAlgebra.adjoin_algebraMap a)

instance instIsScalarTowerAdjoin_algebraMap :
    IsScalarTower (Algebra.adjoin A {a}) (Algebra.adjoin A {(algebraMap B C) a}) C :=
  IsScalarTower.of_algebraMap_eq' (by rfl)

def quotientSpanXAlgEquiv :
    (A[X] ⧸ Ideal.span {(X : A[X])}) ≃ₐ[A] A :=
  (Ideal.quotientEquivAlg _ _ (AlgEquiv.refl)
    (by rw [← Ideal.map_id (Ideal.span {X - Polynomial.C 0})]; congr; simp)).trans
  (quotientSpanXSubCAlgEquiv (0 : A))

@[simp]
theorem quotientSpanXAlgEquiv_mk (p : A[X]) :
    quotientSpanXAlgEquiv (Ideal.Quotient.mk (Ideal.span {(X : A[X])}) p) = p.eval 0 := by
  rfl

set_option profiler true in
def quotientSpanXadjoinTranscendentalAlgEquiv {y : B} (ht : Transcendental A y) :
    (A[X] ⧸ Ideal.span {(X : A[X])}) ≃+* adjoin A {y} ⧸
    Ideal.span {(⟨y, self_mem_adjoin_singleton _ y⟩ : adjoin A {y})} :=
  Ideal.quotientEquiv _ _ (Transcendental.EquivPolynomial_adjoin (R := A) y ht)
  (by simp only [AlgEquiv.toRingEquiv_toRingHom, Ideal.map_span, RingHom.coe_coe,
    Transcendental.EquivPolynomial_adjoin_def', image_singleton, aeval_X])

def adjoinTranscendentalquotientSpanXAlgEquiv {y : B} (ht : Transcendental A y) :
    (adjoin A {y} ⧸ Ideal.span {(⟨y, self_mem_adjoin_singleton _ y⟩ : adjoin A {y})})
    ≃+* (A[X] ⧸ Ideal.span {(X : A[X])}):=
  Ideal.quotientEquiv _ _ (Transcendental.EquivPolynomial_adjoin (R := A) y ht).symm
  (by
    simp only [AlgEquiv.symm_toRingEquiv, Ideal.map_coe, Ideal.map_symm]
    rw [← Ideal.comap_of_equiv (I := Ideal.span {(X : A[X])})
      (Transcendental.EquivPolynomial_adjoin y ht).toRingEquiv]
    simp only [AlgEquiv.toRingEquiv_eq_coe, AlgEquiv.toRingEquiv_toRingHom, Ideal.comap_coe]
    congr
    simp [Ideal.map_span, image_singleton, aeval_X])

def _root_.Algebra.Equiv_adjoin_quotient_self {y : B} (ht : Transcendental A y) :
    adjoin A {y} ⧸ Ideal.span {(⟨y, self_mem_adjoin_singleton A y⟩ : adjoin A {y})} ≃+* A :=
  (adjoinTranscendentalquotientSpanXAlgEquiv ht).trans quotientSpanXAlgEquiv.toRingEquiv

@[simp]
theorem adjoinTranscendentalquotientSpanXAlgEquiv_apply
    {y : B} (ht : Transcendental A y) (p : A[X]) :
    (adjoinTranscendentalquotientSpanXAlgEquiv ht)
    ((Ideal.Quotient.mk (Ideal.span {(⟨y, self_mem_adjoin_singleton A y⟩ : adjoin A {y})}))
    (⟨(aeval y) p, aeval_mem_adjoin_singleton A y⟩ : adjoin A {y}))
    = (Ideal.Quotient.mk (Ideal.span {(X : A[X])}) p) := by
  unfold adjoinTranscendentalquotientSpanXAlgEquiv
  simp; congr
  apply RingEquiv.injective (Transcendental.EquivPolynomial_adjoin y ht).toRingEquiv
  simp only [AlgEquiv.toRingEquiv_eq_coe, RingEquiv.apply_symm_apply, AlgEquiv.coe_ringEquiv,
    Transcendental.EquivPolynomial_adjoin_def']

theorem _root_.Algebra.Quotient_mk_comp_Equiv_adjoin_quotient_self
    {y : B} (ht : Transcendental A y) (p : A[X]) :
    (Equiv_adjoin_quotient_self ht)
    ((Ideal.Quotient.mk (Ideal.span {(⟨y, self_mem_adjoin_singleton A y⟩ : adjoin A {y})}))
    (⟨(aeval y) p, aeval_mem_adjoin_singleton A y⟩ : adjoin A {y}))
    = p.eval 0 := by
  unfold Equiv_adjoin_quotient_self
  -- Used to be `RingEquiv.coe_trans` (from the simp set), but DefEq takes 17 seconds on my machine!
  rw [RingEquiv.trans_apply]
  simp only [AlgEquiv.toRingEquiv_eq_coe, AlgEquiv.coe_ringEquiv,
    adjoinTranscendentalquotientSpanXAlgEquiv_apply, quotientSpanXAlgEquiv_mk]

section induction

theorem Algebra.adjoin_singleton_induction {M : (Algebra.adjoin A {a}) → Prop}
    (x : Algebra.adjoin A {a}) (f : ∀ (p : A[X]),
    M (⟨aeval a p, aeval_mem_adjoin_singleton A a⟩ : Algebra.adjoin A {a})) :
    M x := by
  obtain ⟨p, hp⟩ := Algebra.adjoin_mem_exists_aeval' a x
  aesop

end induction

end CommRing

variable {A B : Type*} [Field A] [CommRing B] [IsLocalRing B]
variable [Algebra A B] (a : B)

theorem comap_span_singleton_eq_span_singleton
    (hy : IsLocalRing.maximalIdeal B = Ideal.span {a}) :
    Ideal.span {(⟨a, self_mem_adjoin_singleton A a⟩ : Algebra.adjoin A {a})} =
    Ideal.comap (algebraMap (Algebra.adjoin A {a}) B) (Ideal.span {a}) := by
  ext x
  constructor
  · intro h
    simp_all [Ideal.mem_span_singleton']
    aesop
  · intro h
    simp_all only [Ideal.mem_span_singleton, Ideal.mem_comap]
    obtain ⟨w, h⟩ := h
    induction x using Algebra.adjoin_singleton_induction with
    | f p =>
    dsimp [(· ∣ ·)]
    rw [Subtype.exists]
    simp_all
    use (p.divX).aeval a
    constructor
    · exact aeval_mem_adjoin_singleton A a
    suffices p.coeff 0 = 0 by
      nth_rw 1 [← h, ← divX_mul_X_add p]
      simp [this]
      ac_rfl
    by_contra!
    suffices hmem : (algebraMap A B (p.coeff 0)) ∈ (IsLocalRing.maximalIdeal B) by
      rw [IsLocalRing.mem_maximalIdeal] at hmem
      simp_all
    simp_all
    replace h : (aeval a) p ∈ Ideal.span {a} := by
      rw [Ideal.mem_span_singleton]; use w
    have : (aeval a) (p - C (p.coeff 0)) ∈ Ideal.span {a} := by
      rw [Ideal.mem_span_singleton]
      nth_rw 1 [← aeval_X (R := A) a]
      apply _root_.map_dvd
      apply X_dvd_sub_C
    convert Ideal.sub_mem (Ideal.span {a}) h this
    simp

end Algebra

local notation "P" => (ResidueField R)

omit [Algebra (RatFunc Fq) F] [IsScalarTower Fq (↥R) F] in
theorem coincide_explicit_quot (p : Fq[X]) {y : R}
    (hy : IsLocalRing.maximalIdeal R = Ideal.span {y}) :
    algebraMap Fq (R ⧸ (IsLocalRing.maximalIdeal R)) (p.aeval 0) =
    algebraMap R (R ⧸ (IsLocalRing.maximalIdeal R)) (p.aeval y) := by
  rw [show algebraMap Fq (R ⧸ (IsLocalRing.maximalIdeal R))
      = (Ideal.Quotient.mk (IsLocalRing.maximalIdeal R)).comp (algebraMap Fq R) by rfl]
  rw [show algebraMap R (R ⧸ (IsLocalRing.maximalIdeal R))
      = (Ideal.Quotient.mk (IsLocalRing.maximalIdeal R)) by rfl]
  simp only [RingHom.coe_comp, comp_apply, Ideal.Quotient.eq, hy, Ideal.mem_span_singleton]
  obtain this := Dvd.dvd.neg_right (_root_.map_dvd (aeval y) (X_dvd_sub_C (p := p)))
  simp only [_root_.map_sub, neg_sub] at this
  convert this <;> simp [coeff_zero_eq_eval_zero]

omit [Algebra (RatFunc Fq) F] [IsScalarTower Fq (↥R) F] in
theorem coincide (p : Fq[X]) {y : R} (hy : IsLocalRing.maximalIdeal R = Ideal.span {y}) :
    algebraMap Fq P (p.aeval 0) = algebraMap R P (p.aeval y) :=
  coincide_explicit_quot R p hy

theorem Subalgebra.algebraMap_apply {α R A : Type*}
  [CommSemiring R] [CommSemiring A] [Semiring α] [Algebra R A] [Algebra A α]
  (S : Subalgebra R A) (a : A) (ha : a ∈ S) :
  (algebraMap S α) (⟨a,ha⟩ : S) = (algebraMap A α) a := rfl

open IntermediateField

set_option maxHeartbeats 400000 in
theorem lift_LinearIndependent_family {ι : Type*} (y : R) (h0 : y ≠ 0)
    (hy : IsLocalRing.maximalIdeal R = Ideal.span {y})
    (hv : ∀ a : Fq, a ≠ 0 → (valuation R F) (algebraMap Fq F a) = 1)
    (b : ι → P) (h : LinearIndependent Fq b) : ∃ b' : ι → F, LinearIndependent Fq⟮(y : F)⟯ b' := by
  have ht : Transcendental Fq y := Prime.IsTranscendental _ hv y h0
    (by rw [hy]; exact Ideal.mem_span_singleton_self y)
  use Subtype.val ∘ (Quotient.out ∘ b)
  letI h1 := algebraAdjoinAdjoin.instAlgebraSubtypeMemSubalgebraAdjoinAdjoin Fq {(y : F)}
  letI h2 := algebraAdjoinAdjoin.instIsFractionRingSubtypeMemSubalgebraAdjoinAdjoin Fq {(y : F)}
  letI h3 := algebraAdjoinAdjoin.instIsScalarTowerSubtypeMemSubalgebraAdjoinAdjoin_1 Fq {(y : F)} F
  rw [← LinearIndependent.iff_fractionRing (Algebra.adjoin Fq {(y : F)}) Fq⟮(y : F)⟯]
  suffices LinearIndependent ((Algebra.adjoin Fq {y})) (Quotient.out ∘ b) by
    rw [show (y : F) = algebraMap R F y by rfl]
    apply LinearIndependent.map_of_surjective_injective
      this (RingHom.ofAlgebra.adjoin_algebraMap y) (ValuationSubring.subtype R).toAddMonoidHom
    · exact RingHom.ofAlgebra.adjoin_algebraMap_surjective y
    · intro m a
      simp_all only [ne_eq, RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe,
        ValuationSubring.subtype_apply, ZeroMemClass.coe_eq_zero]
    · intro r m
      simp_all only [ne_eq, RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe,
        ValuationSubring.subtype_apply, ValuationSubring.algebraMap_apply]
      rfl
  by_contra!
  simp [not_linearIndependent_iff] at this
  obtain ⟨s, f, hf, i, hi1, hi2⟩ := this
  suffices ¬ LinearIndependent Fq b by simp_all only [ne_eq]
  simp only [not_linearIndependent_iff, ne_eq]
  clear h1 h2 h3 -- wlog fails if there are `let` hyps in the goal.
  wlog hwlog_ne_zero : ∀ x ∈ s, f x ≠ 0 generalizing s
  · let σ : Finset ι :=
      letI : DecidablePred fun x => f x ≠ 0 := Classical.decPred _
      s.filter (fun x ↦ f x ≠ 0)
    have hmem : ∀ x ∈ σ, f x ≠ 0 := by simp only [ne_eq, Finset.mem_filter, and_imp,
      imp_self, implies_true, σ]
    have hi : i ∈ σ := by simp only [ne_eq, Finset.mem_filter, σ]; exact ⟨hi1, hi2⟩
    specialize this σ
      (by
        simp only [ne_eq, Finset.sum_filter, Classical.ite_not, σ, ← hf]
        apply Finset.sum_congr rfl
        intro x a
        simp_all only [ne_eq, not_forall, not_not, Finset.mem_filter, not_false_eq_true,
          implies_true,ite_eq_right_iff, zero_smul, σ])
    apply this hi hmem
  wlog hwlog : ∃ i ∈ s, ¬ (⟨y, self_mem_adjoin_singleton Fq y⟩ : Algebra.adjoin Fq {y}) ∣ f i
    generalizing f
  · /-
    This subproof is pretty bad. I struggled with constructing the function `f'`
    since it is based on exponentials. -/
    simp only [not_and, not_exists, not_not] at hwlog
    let y' := (⟨y, self_mem_adjoin_singleton Fq y⟩ : Algebra.adjoin Fq {y})
    have h0' : y' ≠ 0 := by simp [y', Subsemiring.mk_eq_zero y, h0]
    have hf' : ∃ (n : ℕ) (f' : ι → (Algebra.adjoin Fq {y})),
        (∀ i ∈ s, f i = y'^n * f' i) ∧ ∃ j ∈ s, ¬ (y' ∣ f' j) := by
      have candidate (x : ι) (hx : x ∈ s) :=
      letI : UniqueFactorizationMonoid (Algebra.adjoin Fq {y}) :=
        MulEquiv.uniqueFactorizationMonoid
          (Transcendental.EquivPolynomial_adjoin (R := Fq) y ht).toMulEquiv
          uniqueFactorizationMonoid
      WfDvdMonoid.max_power_factor (a₀ := f x)
        (x := y')
        (hwlog_ne_zero x hx)
        (by
          obtain irr_x := irreducible_X (R := Fq)
          rw [← MulEquiv.irreducible_iff (Transcendental.EquivPolynomial_adjoin
            (R := Fq) y ht).toMulEquiv] at irr_x
          simpa [MulEquiv.coe_mk, AlgEquiv.toEquiv_eq_coe, EquivLike.coe_coe,
            Transcendental.EquivPolynomial_adjoin_def', aeval_X, y'] using irr_x)
      replace candidate (x : ι) (hx : x ∈ s) : ∃ n, ¬y' ^ (n + 1) ∣ f x ∧ y' ^ n ∣ f x := by
        obtain ⟨n, a, hndiv, hdiv⟩ := candidate x hx
        use n
        constructor
        · dsimp [(· ∣ ·)] at ⊢ hndiv
          push_neg at ⊢ hndiv
          rw [hdiv]
          intro q
          specialize hndiv q
          contrapose! hndiv
          rw [pow_succ, mul_assoc] at hndiv
          apply mul_left_cancel₀ (pow_ne_zero n h0') (hndiv)
        · use a
      letI : DecidablePred (fun x => x ∈ s) := Classical.decPred _
      let N (x : ι) (hx : x ∈ s) := (candidate x hx).choose
      have hN (x : ι) (hx : x ∈ s) : ¬y' ^ ((N x hx) + 1) ∣ f x ∧ y' ^ (N x hx) ∣ f x :=
        (candidate x hx).choose_spec
      let σ : Finset ℕ := s.image (fun x ↦ if hx : x ∈ s then (N x hx) else 0)
      have hσ : σ.Nonempty := by
        unfold σ
        simp only [Finset.image_nonempty]
        use i
      have f'_exists (x : ι) (hx : x ∈ s) : ∃ (a : Algebra.adjoin Fq {(y)}),
          f x = y' ^ (σ.min' hσ) * a := by
        obtain ⟨A, hA2⟩ := (hN x hx).2
        use y' ^ ((N x hx) - (σ.min' hσ)) * A
        rw [hA2, ← mul_assoc, ← pow_add]
        suffices (σ.min' hσ + (N x hx - σ.min' hσ)) = N x hx by
          rw [this]
        apply Nat.add_sub_of_le (Finset.min'_le ..)
        simp only [Finset.mem_image, σ]
        use x, hx
        rw [dif_pos hx]
      let f'_res (x : ι) (hx : x ∈ s) := (f'_exists x hx).choose
      have hf'_res (x : ι) (hx : x ∈ s) : f x = y' ^ σ.min' hσ * (f'_res x hx) :=
        (f'_exists x hx).choose_spec
      have minmem : ∃ (j : ι) (hj : j ∈ s), N j hj = σ.min' hσ := by
        obtain σmem := Finset.min'_mem σ hσ
        simp only [Finset.mem_image, σ] at σmem ⊢
        obtain ⟨j, hj, heq⟩ := σmem
        use j, hj
        rw [← heq, dif_pos hj]
      have ndiv : ∃ (j : ι) (hj : j ∈ s), ¬ (y' ^ (σ.min' hσ + 1) ∣ (f j)) := by
        obtain ⟨j, hj1, hj2⟩ := minmem
        use j, hj1
        rw [← hj2]
        exact (hN j hj1).1
      have hf'2_res : ∃ (j : ι) (hj : j ∈ s), ¬ (y' ∣ f'_res j hj) := by
        by_contra!
        obtain ⟨j, hj, hjdiv⟩ := ndiv
        obtain ⟨q, hq⟩ := this j hj
        specialize hf'_res j hj
        rw [hq] at hf'_res
        apply hjdiv
        use q
        rw [hf'_res]
        ring
      let f' (x : ι) := if hx : x ∈ s then f'_res x hx else 0
      have hf' (x : ι) (hx : x ∈ s) : f x = y' ^ σ.min' hσ * (f' x) := by
        unfold f'
        rw [dif_pos hx, hf'_res x hx]
      use (σ.min' hσ), f'
      constructor
      · intro x hx
        rw [hf' x hx]
      obtain ⟨j, hj, hndiv⟩ := hf'2_res
      use j, hj
      convert hndiv
      simp only [dif_pos hj, f']
    obtain ⟨n, f', hfdiv, hf'⟩ := hf'
    have cancel_pow (x : ι) (hx : x ∈ s) : f x ≠ 0 → f' x ≠ 0 := by
      intro h
      simp only [hfdiv x hx, ne_eq, mul_eq_zero, pow_eq_zero_iff', not_or, not_and,
        Decidable.not_not] at h
      exact h.2
    have cancel_pow_sum : ∑ x ∈ s, f' x • Quotient.out (b x) = 0 := by
      have : ∀ i ∈ s, f i • Quotient.out (b i) = y' ^ n • f' i • Quotient.out (b i) := by
        intro i hi
        simp only [hfdiv i hi, ← mul_smul]
      simp only [Finset.sum_congr rfl this, ← Finset.smul_sum,
        smul_eq_zero, pow_eq_zero_iff', ne_eq] at hf
      obtain ⟨h, _⟩ | h := hf
      · contradiction
      exact h
    exact this f' (cancel_pow i hi1 hi2) cancel_pow_sum
      (fun x hx ↦ cancel_pow x hx (hwlog_ne_zero x hx)) hf'
  simp [Algebra.smul_def] at hf
  use s
  let p := Ideal.span {y}
  let yF := Ideal.comap (algebraMap (Algebra.adjoin Fq {y}) R) p
  have hIdealEq : Ideal.span {(⟨y, self_mem_adjoin_singleton Fq y⟩ : Algebra.adjoin Fq {y})}
      = Ideal.map ((RingEquiv.refl ↥(Algebra.adjoin Fq {y})) : _ →+* _) yF := by
    simp only [RingEquiv.coe_ringHom_refl, ← comap_span_singleton_eq_span_singleton (A := Fq) y hy,
      Ideal.map_id, yF, p]
  let mapEq : Algebra.adjoin Fq {y} ⧸ yF ≃+* Algebra.adjoin Fq {y} ⧸
      Ideal.span {(⟨y, self_mem_adjoin_singleton Fq y⟩ : Algebra.adjoin Fq {y})} :=
    Ideal.quotientEquiv _ _ (RingEquiv.refl ↥(Algebra.adjoin Fq {y})) hIdealEq
  use (mapEq.trans (Algebra.Equiv_adjoin_quotient_self ht)) ∘
    Ideal.Quotient.mk (Ideal.comap (algebraMap ↥(Algebra.adjoin Fq {y}) ↥R) p) ∘ f
  simp only [RingEquiv.coe_trans, comp_apply, EmbeddingLike.map_eq_zero_iff]
  constructor
  · convert congrArg (Ideal.Quotient.mk (maximalIdeal ↥R)) hf with e
    simp only [map_sum, map_mul, Ideal.Quotient.mk_algebraMap, Ideal.Quotient.mk_out]
    congr
    ext x
    simp only [Ideal.quotientEquiv_apply, RingEquiv.coe_ringHom_refl, RingHom.toMonoidHom_eq_coe,
      OneHom.toFun_eq_coe, MonoidHom.toOneHom_coe, MonoidHom.coe_coe, Algebra.smul_def,
      mul_eq_mul_right_iff, mapEq]
    left
    induction f x using Algebra.adjoin_singleton_induction with
    | f q =>
      rw [Subalgebra.algebraMap_apply (Algebra.adjoin Fq {y}),
        ← coincide_explicit_quot R q hy]
      congr
      rw [Ideal.quotientMap_mk]
      simp only [RingHom.id_apply, Quotient_mk_comp_Equiv_adjoin_quotient_self, coe_aeval_eq_eval]
  obtain ⟨w, hwmem, hw⟩ := hwlog
  use w
  constructor
  · exact hwmem
  · contrapose! hw
    rw [← Ideal.Quotient.eq_zero_iff_dvd]
    convert hw <;> apply comap_span_singleton_eq_span_singleton y hy

theorem FunctionField.residueField_finite_aux (y : R) (h0 : y ≠ 0)
    (hy : IsLocalRing.maximalIdeal R = Ideal.span {y})
    (hv : ∀ a : Fq, a ≠ 0 → (valuation R F) (algebraMap Fq F a) = 1)
    [FiniteDimensional Fq⟮(y : F)⟯ F] : FiniteDimensional Fq P := by
  obtain ⟨j, ⟨b'⟩⟩ := Basis.exists_basis Fq P
  have : Finite j := by
    obtain ⟨b₀, hb⟩ :=
      lift_LinearIndependent_family R y (ι := ↥j) h0 hy hv (⇑b') (Basis.linearIndependent b')
    apply LinearIndependent.finite hb
  apply FiniteDimensional.of_fintype_basis b'

variable [FunctionField Fq F] [IsDiscreteValuationRing R]

def FunctionField.residueField_finite (hv : ∀ a : Fq, a ≠ 0 → (valuation R F) (algebraMap Fq F a) = 1)
    : FiniteDimensional Fq P := by
  obtain ⟨y, hy⟩ := IsDiscreteValuationRing.toIsPrincipalIdealRing.principal
      (IsLocalRing.maximalIdeal R)
  letI := finiteDimensional_of_transcendental' (Fq := Fq) (K := F) (y := y)
  have h0 : y ≠ 0 := by
    simp only [ne_eq, ← Ideal.span_singleton_eq_bot, ← Ideal.submodule_span_eq, ← hy]
    exact IsDiscreteValuationRing.not_a_field R
  have hyt : Transcendental Fq y :=
    Prime.IsTranscendental _ hv y h0 (by rw [hy]; exact Ideal.mem_span_singleton_self y)
  replace hyt := (by simpa [← transcendental_algebraMap_iff
                        (algebraMap_injective_of_field_isFractionRing R F F F)] using hyt)
  specialize this hyt
  exact FunctionField.residueField_finite_aux _ y h0 hy hv

instance [Fintype Fq] : FiniteDimensional Fq P :=
  FunctionField.residueField_finite _ (valuation_algebraMap_eq_zero (valuation R F))


-- TODO: Move what follows to another file. (And rename the current file.)


-- theorem Valuation.degree_pos : (v).degree (Fq := Fq) > 0 := by
--   apply Module.finrank_pos

open Valuation WithZero

variable (v : Valuation F ℤᵐ⁰)

-- TODO : think about name
/- We could also encode general divisors with a function `P/∼ → ℕ` that represent
the coefficients of the divisors. -/
/- I think we can assume that it is discrete and prove and the case
* v (π) from it. -/
/-- This a characterization `L(nP)` in terms of valuations-/
def LSpace (n : ℤ) : Submodule Fq F where
  carrier := {x : F | (∀ (w : Valuation F ℤᵐ⁰) (_ : ¬ w.IsEquiv v), w x ≤ 1) ∧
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

/-
What are the lemmas we want on LSpace n?

Basic lemmas:
  - l(0) = 1
  - l((n+1)P) - l(nP) ≤ deg P
-/

/-
I am looking at the proof and if seems like we need the notion of a principal divisor.
Either with get rid of divisors in general - but we would need to think hard to get something equiv.
or we figure out the definition.
-/

section DiscreteValuationSubring

-- This is probably not ok, but why not?
structure DiscreteValuationSubring.{u} (F : Type u) [Field F] extends ValuationSubring F where
  isDiscrete : IsDiscreteValuationRing (toValuationSubring)

instance : SetLike (DiscreteValuationSubring F) F where
  coe A := A.toValuationSubring
  coe_injective' := by
    intro ⟨_, _⟩ ⟨_, _⟩ h
    replace h := SetLike.coe_injective' h
    congr

variable (D : DiscreteValuationSubring F)

theorem zero_mem : (0 : F) ∈ D := D.toSubring.zero_mem

theorem one_mem : (1 : F) ∈ D := D.toSubring.one_mem

theorem add_mem (x y : F) : x ∈ D → y ∈ D → x + y ∈ D := D.toSubring.add_mem

theorem mul_mem (x y : F) : x ∈ D → y ∈ D → x * y ∈ D := D.toSubring.mul_mem

theorem neg_mem (x : F) : x ∈ D → -x ∈ D := D.toSubring.neg_mem

theorem mem_or_inv_mem (x : F) : x ∈ D ∨ x⁻¹ ∈ D := D.mem_or_inv_mem' _

instance : SubringClass (DiscreteValuationSubring F) F where
  zero_mem := zero_mem
  add_mem {_} a b := add_mem _ a b
  one_mem := one_mem
  mul_mem {_} a b := mul_mem _ a b
  neg_mem {_} x := neg_mem _ x

variable (D : DiscreteValuationSubring F)

#check D.isDiscrete

instance : IsDiscreteValuationRing D := DiscreteValuationSubring.isDiscrete _

#check IsDiscreteValuationRing

def DiscreteValuationSubring.valuation (p : DiscreteValuationSubring F) : Valuation F ℤᵐ⁰ := sorry

example : D.valuation ≍ D.toValuationSubring.valuation := by sorry

#check D.valuation
#check D.toValuationSubring.valuation

open Finsupp
#check DiscreteValuationSubring F →₀ ℤ
#check Additive ℤᵐ⁰

def Divisor := DiscreteValuationSubring F →₀ WithTop ℤ

theorem discreteValuation_eq_zero_ae (a : F) : (fun (p : DiscreteValuationSubring F)
    ↦ (Valuation.toAddValuation p.valuation) a).support.Finite := sorry

/-
Do I need `Valuation.toAddValuation`? Why is it top?
-/
def PrincipalDivisor (a : F) : Divisor (F := F) :=
  Finsupp.ofSupportFinite (fun p ↦ (Valuation.toAddValuation p.valuation) a)
  (discreteValuation_eq_zero_ae a)



end DiscreteValuationSubring

section IsDiscreteValuationRing

structure Divisor' (F : Type u) [Field F] where
  toFun : ValuationSubring F →₀ WithTop ℤ
  isDiscrete (R : ValuationSubring F) (hR : ¬ IsDiscreteValuationRing R) :
    toFun R = 0

end IsDiscreteValuationRing


--def dim (n : ℤ) := Module.rank Fq (LSpace (Fq := Fq) v n)
