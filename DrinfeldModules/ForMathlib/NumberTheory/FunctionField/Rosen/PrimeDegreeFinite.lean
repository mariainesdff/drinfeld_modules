import DrinfeldModules.ForMathlib.NumberTheory.FunctionField.Rosen.FiniteOverAdjoinTranscendental
import DrinfeldModules.ForMathlib.RingTheory.Valuation.Basic
import Mathlib.RingTheory.DiscreteValuationRing.Basic

/-
Xavier Comments:

- Should `ResidueField` be an abbrev? I feel like it being a def just makes things annoying.
- Not sure what to do about the deciable instance stuff. Should we just say `classical` everywhere?
-/


noncomputable section

section Subring

-- See #27826
@[simp]
theorem Subsemiring.mk_eq_zero {R : Type*} [Semiring R] {S : Subsemiring R} (r : R)
    (hr : r ∈ S) :
  (⟨r, hr⟩ : S) = 0 ↔ r = 0 := Subtype.ext_iff

end Subring

open Function Multiplicative Set Valuation Algebra IsLocalRing

/-
## Notation
In what follows, `F` is a function field over `Fq`, a finite field.
-/

variable {Fq F : Type*} [Field Fq] [Field F]

open Polynomial

variable (R : ValuationSubring F)
variable [Algebra Fq F] [Algebra Fq R] [IsScalarTower Fq R F]

/- Xavier: I don't think this is needed (`Valuation.IsNontrivial.exists_lt_one` is enough.)
  MI: I renamed this. It is equivalent to `Valuation.IsNontrivial.exists_lt_one ` (for fields),
  but perhaps this version is sometimes useful. -/
theorem Valuation.IsNontrivial.exists_unit_valuation_lt_one {Γ₀ : Type*}
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation F Γ₀)
    [nt : v.IsNontrivial] : ∃ y : Fˣ, v y < 1 := by
  obtain ⟨x, hx⟩ := Valuation.IsNontrivial.exists_lt_one (v := v)
  exact ⟨(Units.mk0 x (by simp_all) : Fˣ) , hx.2⟩

open ValuationRing

section IsTrivialOn

variable [(valuation R F).IsTrivialOn Fq]

/-
Instead of showing that `¬ isUnit → Trans` one could show that
every (nonzero) algebraic element is a unit.

To do this, use the relation for `w` that says that `∃p, p(w) = 0` and thus
we can write `v(aₙwⁿ) = v(∑ aᵢwⁱ)` obtaining `v(aₙwⁿ) = maxᵢ v(aᵢwⁱ)` and so
`v(w)` has to be `1`.
-/
theorem Prime.IsTranscendental (y : R) (h0 : y ≠ 0) (hy : y ∈ maximalIdeal R) :
    Transcendental Fq y := by
  rw [← ValuationSubring.coe_mem_nonunits_iff, ValuationSubring.mem_nonunits_iff] at hy
  obtain ⟨y, property⟩ := y
  simp_all only [ne_eq, Transcendental]
  by_contra!
  rw [Valuation.val_lt_one_iff _ (by contrapose! h0; aesop)] at hy
  replace ha : IsAlgebraic Fq ((⟨y, property⟩ : R) : F) := IsAlgebraic.algebraMap this
  rw [← IsAlgebraic.inv_iff] at ha
  obtain ⟨p, hpnt, hp⟩ := ha
  suffices R.valuation (y⁻¹) ^ p.natDegree = 0 by simp_all
  sorry -- This will need #35979
  -- rw [← valuation_aeval_eq_valuation_X_pow_natDegree_of_one_lt_valuation_X
  --   (v := R.valuation) _ _ hv _ (by exact_mod_cast hy)] <;> simp_all

-- Note: This is never used/

-- attribute [simp ←] ValuationSubring.valuation_lt_one_iff

-- #check ValuationRing.valuation
-- #check ValuationSubring.valuation

-- open Ideal in
-- theorem Prime.IsTranscendental_exists [nt : Valuation.IsNontrivial (valuation R F)] :
--     ∃ y : R, y ∈ IsLocalRing.maximalIdeal R ∧ Transcendental Fq y := by
--   obtain ⟨a, ha1, ha2⟩ := Valuation.IsNontrivial.exists_lt_one (v := valuation R F)
--   obtain ⟨b, hb⟩ := (ValuationRing.mem_integer_iff R F a).mp
--     (by simp_all only [ne_eq, Valuation.mem_integer_iff]; order)
--   subst hb
--   simp_all only [ne_eq, ValuationSubring.algebraMap_apply, ZeroMemClass.coe_eq_zero,
--     ValuationSubring.valuation_lt_one_iff, Subtype.exists, exists_and_left]
--   obtain ⟨val, property⟩ := b
--   simp_all only
--   apply Exists.intro
--   · apply And.intro
--     · exact ha2
--     · simp_all only [exists_true_left]
--       apply Prime.IsTranscendental
--       · grind
--       · exact ValuationSubring.coe_mem_nonunits_iff.mp ha2

section Algebra

section CommRing

variable {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
variable [Algebra A B] [Algebra B C] [Algebra A C] [IsScalarTower A B C] (a : B)

open Algebra

def quotientSpanXAlgEquiv : (A[X] ⧸ Ideal.span {(X : A[X])}) ≃ₐ[A] A :=
  (Ideal.quotientEquivAlg _ _ (AlgEquiv.refl) (by simp)).trans (quotientSpanXSubCAlgEquiv (0 : A))

@[simp]
theorem quotientSpanXAlgEquiv_mk (p : A[X]) :
    quotientSpanXAlgEquiv (Ideal.Quotient.mk (Ideal.span {(X : A[X])}) p) = p.eval 0 :=
  rfl

variable {y : B}

/-
Should we do this instead:
```
def Algebra.adjoin.gen (R : Type*) {A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (a : A) : Algebra.adjoin R {a} := ⟨a, (self_mem_adjoin_singleton R a)⟩
open Algebra.adjoin
#check gen A y
```
-/

local notation "y'" => (Subtype.mk y (self_mem_adjoin_singleton A y) : adjoin A {(y)})

set_option profiler true in
def quotientSpanXadjoinTranscendentalAlgEquiv (ht : Transcendental A y) :
    (A[X] ⧸ Ideal.span {(X : A[X])}) ≃+* adjoin A {y} ⧸ Ideal.span {y'} :=
  Ideal.quotientEquiv _ _ (Transcendental.equivPolynomialAdjoin (R := A) y ht)
  (by simp [Ideal.map_span])
-- TODO : Fix with Mathlib's version.
def adjoinTranscendentalquotientSpanXAlgEquiv (ht : Transcendental A y) :
    (adjoin A {y} ⧸ Ideal.span {y'}) ≃+* (A[X] ⧸ Ideal.span {(X : A[X])}) :=
  Ideal.quotientEquiv _ _ (Transcendental.equivPolynomialAdjoin (R := A) y ht).symm
  (by
    simp only [AlgEquiv.symm_toRingEquiv, Ideal.map_coe, Ideal.map_symm]
    rw [← Ideal.comap_of_equiv (I := Ideal.span {(X : A[X])})
      (Transcendental.equivPolynomialAdjoin y ht).toRingEquiv]
    aesop (add norm [Ideal.comap_coe, Ideal.map_span]))

def _root_.Algebra.Equiv_adjoin_quotient_self (ht : Transcendental A y) :
    adjoin A {y} ⧸ Ideal.span {y'} ≃+* A :=
  (adjoinTranscendentalquotientSpanXAlgEquiv ht).trans quotientSpanXAlgEquiv.toRingEquiv

@[simp]
theorem adjoinTranscendentalquotientSpanXAlgEquiv_apply (ht : Transcendental A y)
    (p : A[X]) : (adjoinTranscendentalquotientSpanXAlgEquiv ht)
    ((Ideal.Quotient.mk (Ideal.span {y'}))
    (⟨(aeval y) p, aeval_mem_adjoin_singleton A y⟩ : adjoin A {y}))
    = (Ideal.Quotient.mk (Ideal.span {(X : A[X])}) p) := by
  simp only [adjoinTranscendentalquotientSpanXAlgEquiv, AlgEquiv.symm_toRingEquiv,
    Ideal.quotientEquiv_apply, RingHom.toMonoidHom_eq_coe, OneHom.toFun_eq_coe,
    MonoidHom.toOneHom_coe, MonoidHom.coe_coe, Ideal.quotientMap_mk, RingHom.coe_coe]
  congr
  exact RingEquiv.injective (Transcendental.equivPolynomialAdjoin y ht).toRingEquiv (by simp)

--set_option trace.profiler true in
theorem _root_.Algebra.Quotient_mk_comp_Equiv_adjoin_quotient_self
    (ht : Transcendental A y) (p : A[X]) :
    (Equiv_adjoin_quotient_self ht) ((Ideal.Quotient.mk (Ideal.span {y'}))
    (⟨(aeval y) p, aeval_mem_adjoin_singleton A y⟩ : adjoin A {y})) = p.eval 0 := by
  simp [Equiv_adjoin_quotient_self, (RingEquiv.trans_apply)]
  -- Update: It is now fast with both lemmas but only with `rw`!
  /- Update2: In Oxford we figured out this is due to the fact that the DiscTree key that
    `simp` creates is different for `(name)` vs `name` as one is an `Expr` and the other
    is an identifier. However, I don't know why the key that comes from the identifier
    creates such a slowdown.-/
  -- Used to be `RingEquiv.coe_trans` (from the simp set), but DefEq takes 17 seconds on my machine!

set_option linter.unusedDecidableInType false -- TODO fix.
theorem WfDvdMonoid.multiplicity_finset [IsDomain B] [WfDvdMonoid B] (b : B) (hbI : Irreducible b)
    {ι : Type*} (s : Finset ι) (hsNe : s.Nonempty) (f : ι → B) (hNe0 : ∀ x ∈ s, f x ≠ 0)
    [∀ x, Decidable (x ∈ s)] :
    ∃ (n : ℕ), (∀ i ∈ s, b ^ n ∣ f i) ∧ ∃ j ∈ s, ¬ (b ^ (n + 1) ∣ f j) := by
  let σ : Finset ℕ := s.image (fun x ↦ if hx : x ∈ s then multiplicity b (f x) else 0)
  have hσ : σ.Nonempty := by simp [σ, Finset.image_nonempty, hsNe]
  use (σ.min' hσ)
  constructor
  · intro i hi
    apply (pow_dvd_pow _ _).trans (_ : b ^ (multiplicity b (f i)) ∣ f i) <;>
      aesop (add safe Finset.min'_le) -- can unfold this aesop to make it fast
  obtain ⟨j, hmem, hj⟩ := by simpa [σ] using Finset.min'_mem σ hσ
  use j, hmem; simp only [dite_eq_ite, ← hj, σ]; clear hj
  aesop (add safe [FiniteMultiplicity.not_pow_dvd_of_multiplicity_lt,
    FiniteMultiplicity.of_not_isUnit, Irreducible.not_isUnit]) (erase Aesop.BuiltinRules.not_intro)

set_option linter.unusedDecidableInType false -- TODO fix.
theorem WfDvdMonoid.max_power_factor_of_family [IsDomain B] [WfDvdMonoid B]
    {ι : Type*} (b : B) (hbI : Irreducible b) (s : Finset ι) (hsNe : s.Nonempty) (f : ι → B)
    (hNe0 : ∀ x ∈ s, f x ≠ 0) [∀ x, Decidable (x ∈ s)] :
    ∃ (n : ℕ) (f' : ι → B), (∀ i ∈ s, f i = b ^ n * f' i) ∧ ∃ j ∈ s, ¬ (b ∣ f' j) := by
  obtain ⟨n, h1, ⟨j, hmem, hj⟩⟩ := WfDvdMonoid.multiplicity_finset b hbI s hsNe f hNe0
  replace h1 : ∀ (i : {x // x ∈ s}), b ^ n ∣ f i := by simp [h1]
  obtain ⟨f', hf⟩ := by simpa using Classical.skolem.mp h1
  use n, (fun x ↦ if hx : x ∈ s then (f' ⟨x, hx⟩) else 0)
  constructor
  · intro i hi; simpa [dif_pos hi] using hf i hi
  · use j, hmem
    contrapose! hj
    aesop (add norm [dvd_def], safe tactic (by ring_nf))

end CommRing

variable {A B : Type*} [Field A] [CommRing B] [IsLocalRing B]
variable [Algebra A B] (a : A) (b : B)

-- TODO: PR or inline.
theorem X_dvd_iff_eq_divX_mul_X (p : A[X]) : p = p.divX * X ↔ X ∣ p := by
  nth_rw 1 [← divX_mul_X_add p]
  simp [X_dvd_iff]

theorem comap_span_singleton_eq_span_singleton
    (hy : IsLocalRing.maximalIdeal B = Ideal.span {b}) :
    Ideal.span {(⟨b, self_mem_adjoin_singleton A b⟩ : Algebra.adjoin A {b})} =
    Ideal.comap (algebraMap (Algebra.adjoin A {b}) B) (Ideal.span {b}) := by
  ext x
  constructor
  · aesop (add norm Ideal.mem_span_singleton')
  · induction x using Algebra.adjoin_singleton_induction with
    | f p =>
      intro h
      simp_all only [Ideal.mem_comap, Subalgebra.algebraMap_mk, algebraMap_self, RingHom.id_apply,
        Ideal.mem_span_singleton]
      use ⟨p.divX.aeval b, aeval_mem_adjoin_singleton A b⟩
      simp only [MulMemClass.mk_mul_mk, Subtype.mk.injEq]
      suffices haeval : p = divX p * X by nth_rw 1 [haeval]; simp [mul_comm]
      simp only [X_dvd_iff_eq_divX_mul_X, X_dvd_iff]
      replace h : (aeval b) p ∈ Ideal.span {b} := by rwa [Ideal.mem_span_singleton]
      have : (aeval b) (p - C (p.coeff 0)) ∈ Ideal.span {b} := by
        nth_rw 1 [Ideal.mem_span_singleton, ← aeval_X (R := A) b]
        exact _root_.map_dvd _ X_dvd_sub_C
      suffices hmem : algebraMap A B (p.coeff 0) ∈ (maximalIdeal B) by
        rw [IsLocalRing.mem_maximalIdeal] at hmem; simp_all
      convert Ideal.sub_mem (Ideal.span {b}) h this
      simp

end Algebra

local notation "P" => (ResidueField R)

--omit [Algebra (RatFunc Fq) F] [IsScalarTower Fq (↥R) F] in
omit [Algebra Fq F] [IsScalarTower Fq (↥R) F] in
theorem coincide_explicit_quot (p : Fq[X]) {y : R} (hy : maximalIdeal R = Ideal.span {y}) :
    algebraMap Fq (R ⧸ (maximalIdeal R)) (p.aeval 0) =
    algebraMap R (R ⧸ (maximalIdeal R)) (p.aeval y) := by
  rw [show algebraMap Fq (R ⧸ (maximalIdeal R))
      = (Ideal.Quotient.mk (maximalIdeal R)).comp (algebraMap Fq R) by rfl]
  rw [show algebraMap R (R ⧸ (maximalIdeal R)) = (Ideal.Quotient.mk (maximalIdeal R)) by rfl]
  simp only [RingHom.coe_comp, comp_apply, Ideal.Quotient.eq, hy, Ideal.mem_span_singleton]
  obtain this := (_root_.map_dvd (aeval y) (X_dvd_sub_C (p := p))).neg_right
  simp only [_root_.map_sub, neg_sub] at this
  convert this <;> simp [coeff_zero_eq_eval_zero]

omit [Algebra Fq F] [IsScalarTower Fq (↥R) F] in
--omit [Algebra (RatFunc Fq) F] [IsScalarTower Fq (↥R) F] in
theorem coincide (p : Fq[X]) {y : R} (hy : IsLocalRing.maximalIdeal R = Ideal.span {y}) :
    algebraMap Fq P (p.aeval 0) = algebraMap R P (p.aeval y) :=
  coincide_explicit_quot R p hy

-- theorem Subalgebra.algebraMap_apply {α R A : Type*}
--   [CommSemiring R] [CommSemiring A] [Semiring α] [Algebra R A] [Algebra A α]
--   (S : Subalgebra R A) (a : A) (ha : a ∈ S) :
--   (algebraMap S α) (⟨a,ha⟩ : S) = (algebraMap A α) a := rfl

open IntermediateField


/-
Using some tricks and rearranging the proof, I managed to lower the time the proof takes
from 16 to about 10 seconds.
-/
set_option maxHeartbeats 500000 in
theorem lift_LinearIndependent_family {ι : Type*} (y : R) (h0 : y ≠ 0)
    (hy : IsLocalRing.maximalIdeal R = Ideal.span {y})
    (b : ι → P) (h : LinearIndependent Fq b) [∀ x (s : Finset ι), Decidable (x ∈ s)] :
    ∃ b' : ι → F, LinearIndependent Fq⟮(y : F)⟯ b' := by
  have ht : Transcendental Fq y := Prime.IsTranscendental _ y h0
    (by rw [hy]; exact Ideal.mem_span_singleton_self y)
  use Subtype.val ∘ (Quotient.out ∘ b)
  letI h1 := algebraAdjoinAdjoin.instAlgebraSubtypeMemSubalgebraAdjoinAdjoin Fq {(y : F)}
  letI h2 := algebraAdjoinAdjoin.instIsFractionRingSubtypeMemSubalgebraAdjoinAdjoin Fq {(y : F)}
  letI h3 := algebraAdjoinAdjoin.instIsScalarTowerSubtypeMemSubalgebraAdjoinAdjoin_1 Fq {(y : F)} F
  rw [← LinearIndependent.iff_fractionRing (Algebra.adjoin Fq {(y : F)}) Fq⟮(y : F)⟯]
  suffices LinearIndependent ((Algebra.adjoin Fq {y})) (Quotient.out ∘ b) by
    apply LinearIndependent.map_of_surjective_injective this (Algebra.RingHom.adjoinAlgebraMap y)
      (ValuationSubring.subtype R).toAddMonoidHom
        (Algebra.RingHom.adjoin_algebraMap_surjective y) -- TODO: fix name in Mathlib.
      (by simp)
    intro r m
    simp only [RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe,
      ValuationSubring.subtype_apply, ValuationSubring.algebraMap_apply]
    rfl -- X : It would be nice to remove this `rfl` but it looks like a bit work
  contrapose! h
  simp only [not_linearIndependent_iff, comp_apply, ne_eq] at h
  obtain ⟨s, f, hf, i, hi1, hi2⟩ := h
  simp only [not_linearIndependent_iff, ne_eq]
  wlog hwlog_ne_zero : ∀ x ∈ s, f x ≠ 0 generalizing s
  · classical
    let σ : Finset ι := s.filter (fun x ↦ f x ≠ 0)
    exact this σ (by
      simp only [ne_eq, Finset.sum_filter, Classical.ite_not, σ, ← hf]
      exact Finset.sum_congr rfl (by simp_all))
      (by simp only [ne_eq, Finset.mem_filter, σ]; exact ⟨hi1, hi2⟩) (by simp [σ])
  use s
  wlog hwlog : ∃ i ∈ s, ¬ (⟨y, self_mem_adjoin_singleton Fq y⟩ : Algebra.adjoin Fq {y}) ∣ f i
    generalizing f
  · simp only [not_and, not_exists, not_not] at hwlog
    let y' := (⟨y, self_mem_adjoin_singleton Fq y⟩ : Algebra.adjoin Fq {y})
    have h0' : y' ≠ 0 := by simp [y', Subsemiring.mk_eq_zero y, h0]
    letI instWfDvdMonoid : WfDvdMonoid (Algebra.adjoin Fq {y}) :=
        (MulEquiv.uniqueFactorizationMonoid
          (Transcendental.equivPolynomialAdjoin (R := Fq) y ht).toMulEquiv
          uniqueFactorizationMonoid).toIsWellFounded
    have hIrr : Irreducible y' := by
      simpa [y', ← MulEquiv.irreducible_iff (Transcendental.equivPolynomialAdjoin
        (R := Fq) y ht).toMulEquiv] using irreducible_X (R := Fq)
    obtain ⟨n, f', hfdiv, hf'⟩ := WfDvdMonoid.max_power_factor_of_family _ hIrr s
      (by use i) _ hwlog_ne_zero
    have cancel_pow (x : ι) (hx : x ∈ s) (hf0 : f x ≠ 0) :  f' x ≠ 0 := by
      simp only [hfdiv x hx, ne_eq, mul_eq_zero, pow_eq_zero_iff', not_or, not_and,
        Decidable.not_not] at hf0
      exact hf0.2
    have cancel_pow_sum : ∑ x ∈ s, f' x • Quotient.out (b x) = 0 := by
      have : ∀ i ∈ s, f i • Quotient.out (b i) = y' ^ n • f' i • Quotient.out (b i) :=
        (fun i hi ↦ by simp [hfdiv i hi, mul_smul])
      simp only [(Finset.sum_congr rfl this), ← Finset.smul_sum, smul_eq_zero (r := y' ^ n),
        pow_eq_zero_iff', ne_eq] at hf
      obtain ⟨h, _⟩ | h := hf <;> tauto
    exact this f' (cancel_pow i hi1 hi2) cancel_pow_sum
      (fun x hx ↦ cancel_pow x hx (hwlog_ne_zero x hx)) hf'
  apply Exists.intro (((Ideal.quotientEquivAlgOfEq Fq
    (comap_span_singleton_eq_span_singleton (A := Fq) y hy).symm).toRingEquiv.trans
    (Algebra.Equiv_adjoin_quotient_self ht)) ∘
    Ideal.Quotient.mk (Ideal.comap (algebraMap (Algebra.adjoin Fq {y}) R) (Ideal.span {y})) ∘ f)
  -- Used to be `EmbeddingLike.map_eq_zero_iff` but `RingEquiv.map_eq_zero_iff` is 1 sec faster.
  simp only [RingEquiv.coe_trans, comp_apply, RingEquiv.map_eq_zero_iff]
  constructor
  · convert congrArg (Ideal.Quotient.mk (maximalIdeal R)) hf with e
    -- for speed reasons
    simp only [@map_sum _ _ _ _ _ _ _ RingHom.instRingHomClass.toAddMonoidHomClass]
    congr; ext x
    induction f x using Algebra.adjoin_singleton_induction with
    | f q =>
    simp only [Algebra.smul_def, AlgEquiv.toRingEquiv_eq_coe, AlgEquiv.coe_ringEquiv,
      Ideal.quotientEquivAlgOfEq_mk, map_mul, Ideal.Quotient.mk_algebraMap,
      Ideal.Quotient.mk_out, mul_eq_mul_right_iff]
    left
    simpa [@Subalgebra.algebraMap_mk _, @Ideal.Quotient.algebraMap_eq _,
        Quotient_mk_comp_Equiv_adjoin_quotient_self] using coincide_explicit_quot R q hy
  obtain ⟨w, hwmem, hw⟩ := hwlog
  use w
  refine ⟨hwmem, ?_⟩
  contrapose! hw
  /-
  Note: the rewrite `rw [comap_span_singleton_eq_span_singleton y hy]` only
  works in one direction. -/
  rwa [← Ideal.Quotient.eq_zero_iff_dvd, comap_span_singleton_eq_span_singleton y hy]

theorem FunctionField.residueField_finite_aux (y : R) (h0 : y ≠ 0)
    (hy : IsLocalRing.maximalIdeal R = Ideal.span {y})
    [FiniteDimensional Fq⟮(y : F)⟯ F] :
    FiniteDimensional Fq P := by
  classical
  obtain ⟨j, ⟨b'⟩⟩ := Module.Basis.exists_basis Fq P
  have : Finite j :=
    have ⟨b₀, hb⟩ :=
      lift_LinearIndependent_family R y (ι := j) h0 hy b' (Module.Basis.linearIndependent b')
    LinearIndependent.finite hb
  exact Module.Basis.finiteDimensional_of_finite b'

variable [Algebra (RatFunc Fq) F] [IsScalarTower Fq (RatFunc Fq) F] [FunctionField Fq F]
  [IsDiscreteValuationRing R]

lemma FunctionField.residueField_finite :
    FiniteDimensional Fq P := by
  obtain ⟨y, hy⟩ := IsDiscreteValuationRing.toIsPrincipalIdealRing.principal
      (IsLocalRing.maximalIdeal R)
  have h0 : y ≠ 0 := by
    simp [← Ideal.span_singleton_eq_bot, ← Ideal.submodule_span_eq, ← hy,
      IsDiscreteValuationRing.not_a_field]
  have hyt : Transcendental Fq y :=
    Prime.IsTranscendental _ y h0 (by aesop (add safe Ideal.mem_span_singleton_self))
  replace hyt := (by simpa [← transcendental_algebraMap_iff
                        (algebraMap_injective_of_field_isFractionRing R F F F)] using hyt)
  letI := finiteDimensional_of_transcendental' (Fq := Fq) (K := F) (y := y) hyt
  exact FunctionField.residueField_finite_aux _ y h0 hy

end IsTrivialOn

section Finite

variable [Algebra (RatFunc Fq) F] [IsScalarTower Fq (RatFunc Fq) F] [FunctionField Fq F]
  [IsDiscreteValuationRing ↥R]

instance FunctionField.residueField_finite_of_fintype [Finite Fq] :
    FiniteDimensional Fq (ResidueField R) :=
  FunctionField.residueField_finite _

variable (Fq)

def _root_.Valuation.degree : ℕ := Module.finrank Fq (ResidueField R)

end Finite
