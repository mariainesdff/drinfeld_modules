import DrinfeldModules.ForMathlib.NumberTheory.FunctionField.Rosen.FiniteOverAdjoinTranscendental
import DrinfeldModules.ForMathlib.RingTheory.Valuation.Basic
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Valuation.FiniteField

/-
Xavier Comments:

- Should `ResidueField` be an abbrev? I feel like it being a def just makes things annoying.
- Not sure what to do about the deciable instance stuff. Should we just say `classical` everywhere?
-/

-- WIP!
-- TODO:
-- 1. Final clean up pass
-- 2. Rename and properly integrate `myAlgMap`.
-- 3. Finish `quotientSpanXAlgEquiv` PR.


section linearIndep

variable {ι R M R' M' : Type*}

end linearIndep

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
In what follows, `F` is a function field over `Fq`, a finite field. -/

variable {Fq F : Type*} [Field Fq] [Field F] (R : ValuationSubring F)
variable [Algebra Fq F] [Algebra Fq R] [IsScalarTower Fq R F]

open Polynomial

open ValuationRing

section IsTrivialOn


variable [R.valuation.IsTrivialOn Fq]

-- A version of this (in terms of `Valuation`) is in #37512.
/-
Instead of showing that `¬ isUnit → Trans` one could show that
every (nonzero) algebraic element is a unit.

To do this, use the relation for `w` that says that `∃p, p(w) = 0` and thus
we can write `v(aₙwⁿ) = v(∑ aᵢwⁱ)` obtaining `v(aₙwⁿ) = maxᵢ v(aᵢwⁱ)` and so
`v(w)` has to be `1`.
-/
variable {R} (Fq) in
theorem ValuationSubring.transcendental_of_mem_maximalIdeal (y : R) (h0 : y ≠ 0)
    (hy : y ∈ maximalIdeal R) : Transcendental Fq y := by
  rw [← ValuationSubring.coe_mem_nonunits_iff, ValuationSubring.mem_nonunits_iff] at hy
  obtain ⟨y, property⟩ := y
  simp_all only [ne_eq, Transcendental]
  by_contra!
  rw [Valuation.val_lt_one_iff _ (by contrapose! h0; aesop)] at hy
  replace ha : IsAlgebraic Fq ((⟨y, property⟩ : R) : F) := IsAlgebraic.algebraMap this
  rw [← IsAlgebraic.inv_iff] at ha
  obtain ⟨p, hpnt, hp⟩ := ha
  suffices R.valuation (y⁻¹) ^ p.natDegree = 0 by simp_all
  rw [← valuation_aeval_eq_valuation_X_pow_natDegree_of_one_lt_valuation_X
    (v := R.valuation) _ _ _ (by exact_mod_cast hy)] <;> simp_all

section Algebra

section CommRing

variable {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
variable [Algebra A B] [Algebra B C] [Algebra A C] [IsScalarTower A B C] (a : B)

open Algebra

variable {y : B}

/-
Should we do this instead? :
```
def Algebra.adjoin.gen (R : Type*) {A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (a : A) : Algebra.adjoin R {a} := ⟨a, (self_mem_adjoin_singleton R a)⟩
open Algebra.adjoin
#check gen A y
```
-/
local notation "y'" => (Subtype.mk y (self_mem_adjoin_singleton A y) : adjoin A {(y)})

-- in #36439
instance {A B : Type*} [CommSemiring A] [Semiring B] [Algebra A B] (x : B) :
    CoeT B x (Algebra.adjoin A {x}) where
  coe := ⟨x, (Algebra.self_mem_adjoin_singleton A x)⟩

instance {A B : Type*} [CommSemiring A] [Semiring B] [Algebra A B] (x : B) (p : Polynomial A) :
    CoeT B (p.aeval x) (Algebra.adjoin A {x}) where
  coe := ⟨(p.aeval x), (aeval_mem_adjoin_singleton A x)⟩

variable (x : A) (p : Polynomial A)

open Ideal

-- def quotientSpanXAlgEquiv : (A[X] ⧸ Ideal.span {(X : A[X])}) ≃ₐ[A] A :=
--   (Ideal.quotientEquivAlg _ _ (AlgEquiv.refl)
-- (by simp)).trans (quotientSpanXSubCAlgEquiv (0 : A))

-- @[simp]
-- theorem quotientSpanXAlgEquiv_mk (p : A[X]) :
--     quotientSpanXAlgEquiv (Ideal.Quotient.mk (Ideal.span {(X : A[X])}) p) = p.eval 0 :=
--   rfl

-- def algEquivQuotientXOfTranscendental (ht : Transcendental A y) :
--     (A[X] ⧸ span {(X : A[X])}) ≃ₐ[A] A[y] ⧸ span {(y : A[y])} :=
--   quotientEquivAlg _ _ (algEquivOfTranscendental A y ht)
--   (by simp [Ideal.map_span])

-- def _root_.Algebra.algEquiv_adjoin_quotient_self (ht : Transcendental A y) :
--     (A[y] ⧸ span {(y : A[y])}) ≃ₐ[A] A :=
--   (algEquivQuotientXOfTranscendental ht).symm.trans (quotientSpanXAlgEquiv)

@[simp]
theorem Polynomial.aeval_adjoin_gen_eq (R : Type*) {A : Type*} [CommSemiring R] [Semiring A]
    [Algebra R A] {p : Polynomial R} (x : A) :
    (aeval x p : R[x]) = aeval (x : R[x]) p := by
  ext; simp

-- @[simp]
-- theorem adjoinTranscendentalquotientSpanXAlgEquiv_apply (ht : Transcendental A y) (p : A[X]) :
--     (algEquivQuotientXOfTranscendental ht).symm ((p.aeval y : A[y]) : _ ⧸ span {(y : A[y])})
--     = (p : A[X] ⧸ (span {(X : A[X])})) :=
--   (algEquivQuotientXOfTranscendental ht).injective (by simp [algEquivQuotientXOfTranscendental])

-- TODO : PR these
theorem Algebra.adjoin_wfDvdMonoid_of_transcendental [UniqueFactorizationMonoid A]
    (ht : Transcendental A y) : WfDvdMonoid A[y] :=
  ((algEquivOfTranscendental (R := A) y ht).toMulEquiv.uniqueFactorizationMonoid
    uniqueFactorizationMonoid).toIsWellFounded

-- instance [UniqueFactorizationMonoid A] [ht : Fact (Transcendental A y)] :
--     WfDvdMonoid A[y] :=
--   Algebra.adjoin_wfDvdMonoid_of_transcendental ht.out

theorem Algebra.adjoin_irreducible_gen_of_transcendental (ht : Transcendental A y) [IsDomain A] :
    Irreducible (y : A[y]) := by
  simpa [← MulEquiv.irreducible_iff (algEquivOfTranscendental (R := A) y ht)]
    using irreducible_X (R := A)

-- def Algebra.adjoinQuotGen (ht : Transcendental A y) :=
--   (algEquiv_adjoin_quotient_self ht).toRingHom.comp (Ideal.Quotient.mk (span {(y : A[y])}))

def Algebra.adjoin.evalOfTranscendental (ht : Transcendental A y) (c : A) : A[y] →ₐ[A] A :=
  (aeval c).comp (algEquivOfTranscendental A y ht).symm

@[simp]
theorem Algebra.adjoin.evalOfTranscendental_aeval (ht : Transcendental A y) (c : A) :
    (evalOfTranscendental ht c) (p.aeval y : A[y]) = p.aeval c := by
  simp_all [evalOfTranscendental, algEquivOfTranscendental_symm_aeval A y ht p]

theorem Algebra.adjoin.evalOfTranscendental_eq_zero_iff (ht : Transcendental A y) (x : A[y])
    (c : A) : evalOfTranscendental ht c x = 0 ↔ ((y : A[y]) - algebraMap A A[y] c) ∣ x := by
  simp [evalOfTranscendental, ← map_dvd_iff (algEquivOfTranscendental A y ht).symm,
    Polynomial.dvd_iff_isRoot]

def myAlgMap (ht : Transcendental A y) : A[y] →ₐ[A] A :=
  (aeval 0).comp (algEquivOfTranscendental A y ht).symm

@[simp]
theorem myAlgMap_apply_polynomial (ht : Transcendental A y) :
    (myAlgMap ht) (p.aeval y : A[y]) = p.aeval 0 := by
  simp_all [myAlgMap, algEquivOfTranscendental_symm_aeval A y ht p]

-- @[simp]
-- theorem Algebra.adjoinQuotGen_apply_polynomial (ht : Transcendental A y) :
--     (adjoinQuotGen ht) (p.aeval y : A[y]) = p.aeval 0 := by
--   simp [Algebra.adjoinQuotGen, algEquiv_adjoin_quotient_self]

-- theorem Algebra.adjoinQuotGen_eq_zero_iff (ht : Transcendental A y) (x : A[y]) :
--     (adjoinQuotGen ht x = 0 ↔ (y : A[y]) ∣ x) := by
--   simp only [adjoinQuotGen, AlgEquiv.toRingEquiv_eq_coe, (RingEquiv.toRingHom_eq_coe),
--     (AlgEquiv.toRingEquiv_toRingHom), (RingHom.coe_comp), (RingHom.coe_coe), (comp_apply),
--     (EmbeddingLike.map_eq_zero_iff), (Quotient.eq_zero_iff_dvd)]

theorem myAlgMap_eq_zero_iff (ht : Transcendental A y) (x : A[y]) :
    myAlgMap ht x = 0 ↔ (y : A[y]) ∣ x := by
  simp [myAlgMap, ← map_dvd_iff (algEquivOfTranscendental A y ht).symm,
    Polynomial.X_dvd_iff, coeff_zero_eq_eval_zero]

-- theorem _root_.Algebra.Quotient_mk_comp_algEquiv_adjoin_quotient_self
--     (ht : Transcendental A y) (p : A[X]) :
--     (algEquiv_adjoin_quotient_self ht) ((p.aeval y : A[y]) : _ ⧸ ⟪(y : A[y])⟫) =
--       p.aeval 0 := by
--   simp [algEquiv_adjoin_quotient_self, (AlgEquiv.trans_apply)]
  -- Update: It is now fast with both lemmas but only with `rw`!
  /- Update2: In Oxford we figured out this is due to the fact that the DiscTree key that
    `simp` creates is different for `(name)` vs `name` as one is an `Expr` and the other
    is an identifier. However, I don't know why the key that comes from the identifier
    creates such a slowdown.-/
  -- Used to be `RingEquiv.coe_trans` (from the simp set), but DefEq takes 17 seconds on my machine!

theorem WfDvdMonoid.multiplicity_finset [IsDomain B] [WfDvdMonoid B] (b : B) (hbI : Irreducible b)
    {ι : Type*} (s : Finset ι) (hsNe : s.Nonempty) (f : ι → B) (hNe0 : ∀ x ∈ s, f x ≠ 0) :
    ∃ (n : ℕ), (∀ i ∈ s, b ^ n ∣ f i) ∧ ∃ j ∈ s, ¬ (b ^ (n + 1) ∣ f j) := by
  classical
  let σ : Finset ℕ := s.image (fun x ↦ multiplicity b (f x))
  have hσ : σ.Nonempty := by simp [σ, Finset.image_nonempty, hsNe]
  use (σ.min' hσ)
  constructor
  · intro i hi
    apply (pow_dvd_pow _ _).trans (_ : b ^ (multiplicity b (f i)) ∣ f i) <;>
      aesop (add safe Finset.min'_le) -- can unfold this aesop to make it fast
  obtain ⟨j, hmem, hj⟩ := by simpa [σ] using Finset.min'_mem σ hσ
  use j, hmem; simp only [← hj, σ]; clear hj
  aesop (add safe [FiniteMultiplicity.not_pow_dvd_of_multiplicity_lt,
    FiniteMultiplicity.of_not_isUnit, Irreducible.not_isUnit]) (erase Aesop.BuiltinRules.not_intro)

theorem WfDvdMonoid.multiplicity_finsupp [IsDomain B] [WfDvdMonoid B] (b : B) (hbI : Irreducible b)
    {ι : Type*} (f : ι →₀ B) (h0 : f ≠ 0) :
    ∃ (n : ℕ), (∀ i , b ^ n ∣ f i) ∧ ∃ j ∈ f.support, ¬ (b ^ (n + 1) ∣ f j) := by
  classical
  have ⟨n, h1, h2⟩ := multiplicity_finset b hbI f.support (by simp [*]) f (by simp)
  refine ⟨n, fun i ↦ ?_, h2⟩
  by_cases hi : i ∈ f.support <;> aesop

theorem WfDvdMonoid.max_power_factor_of_family [IsDomain B] [WfDvdMonoid B]
    {ι : Type*} (b : B) (hbI : Irreducible b) (s : Finset ι) (hsNe : s.Nonempty) (f : ι → B)
    (hNe0 : ∀ x ∈ s, f x ≠ 0) :
    ∃ (n : ℕ) (f' : ι → B), (∀ i ∈ s, f i = b ^ n * f' i) ∧ ∃ j ∈ s, ¬ (b ∣ f' j) := by
  obtain ⟨n, h1, ⟨j, hmem, hj⟩⟩ := WfDvdMonoid.multiplicity_finset b hbI s hsNe f hNe0
  choose! f' hf using h1
  use n, f', hf, j, hmem
  replace hf := hf j hmem
  contrapose! hj
  aesop (add norm [dvd_def], safe tactic (by ring_nf))

theorem WfDvdMonoid.max_power_factor_of_family_finsupp [IsDomain B] [WfDvdMonoid B]
    {ι : Type*} (b : B) (hbI : Irreducible b) (f : ι →₀ B) (h0 : f ≠ 0) :
    ∃ (n : ℕ) (f' : ι →₀ B), f' ≠ 0 ∧ f'.support = f.support
      ∧ (∀ i, f i = b ^ n * f' i) ∧ ∃ j ∈ f'.support, ¬ (b ∣ f' j) := by
  classical
  obtain ⟨n, h1, ⟨j, hmem, hj⟩⟩ := WfDvdMonoid.multiplicity_finsupp b hbI f h0
  choose! f' hf using h1
  let F : ι →₀ B:= ⟨f.support, f', by aesop⟩
  use n, F
  refine ⟨?_, ?_, ?_⟩
  · aesop (add norm Finsupp.ext_iff)
  · aesop
  · simp only [Finsupp.coe_mk, Finsupp.mem_support_iff, ne_eq, F]
    use hf, j
    refine ⟨by aesop, ?_⟩
    replace hf := hf j
    contrapose! hj
    aesop (add norm [dvd_def], safe tactic (by ring_nf))

end CommRing

variable {A B : Type*} [Field A] [CommRing B]
variable [Algebra A B] (a : A) (b : B)

end Algebra

local notation "P" => (ResidueField R)

omit [Algebra Fq F] [IsScalarTower Fq (↥R) F] in
theorem coincide_explicit_quot (p : Fq[X]) {y : R} (hy : maximalIdeal R = Ideal.span {y}) :
    algebraMap Fq (R ⧸ maximalIdeal R) (p.aeval 0) =
    algebraMap R (R ⧸ maximalIdeal R) (p.aeval y) := by
  rw [show algebraMap Fq (R ⧸ (maximalIdeal R))
      = (Ideal.Quotient.mk (maximalIdeal R)).comp (algebraMap Fq R) by rfl]
  rw [show algebraMap R (R ⧸ (maximalIdeal R)) = (Ideal.Quotient.mk (maximalIdeal R)) by rfl]
  simp only [RingHom.coe_comp, comp_apply, Ideal.Quotient.eq, hy, Ideal.mem_span_singleton]
  obtain this := (_root_.map_dvd (aeval y) (X_dvd_sub_C (p := p))).neg_right
  simp only [_root_.map_sub, neg_sub] at this
  convert this <;> simp [coeff_zero_eq_eval_zero]

omit [Algebra Fq F] [IsScalarTower Fq (↥R) F] in
theorem coincide (p : Fq[X]) {y : R} (hy : IsLocalRing.maximalIdeal R = Ideal.span {y}) :
    algebraMap Fq P (p.aeval 0) = algebraMap R P (p.aeval y) :=
  coincide_explicit_quot R p hy

omit [Algebra Fq F] [IsScalarTower Fq (↥R) F] [IsTrivialOn Fq R.valuation] in
theorem coincide' (p : Fq[X]) {y : R} (hy : IsLocalRing.maximalIdeal R = Ideal.span {y}) :
    algebraMap Fq P (p.eval 0) = (Ideal.Quotient.mk (maximalIdeal R)) (aeval y p) :=
  coincide_explicit_quot R p hy

open Algebra

open Ideal

open scoped Algebra in
theorem lift_LinearIndependent_family1 {ι : Type*} (y : R) (h0 : y ≠ 0) (b : ι → P)
    (hy : IsLocalRing.maximalIdeal R = span {y}) (h : LinearIndependent Fq b) :
    LinearIndependent Fq[y : F] ((algebraMap R F) ∘ Quotient.out ∘ b) := by
  have ht := ValuationSubring.transcendental_of_mem_maximalIdeal Fq y h0
    (hy ▸ mem_span_singleton_self y)
  suffices LinearIndependent Fq[y] (Quotient.out ∘ b) from
    LinearIndependent.map_of_surjective_injective this
      (algebraMap _ Fq[algebraMap R F y]) (algebraMap R F).toAddMonoidHom
      (RingHom.adjoinAlgebraMap_surjective y) (by simp) (fun _ _ ↦ rfl)
  contrapose! h
  simp only [not_linearIndependent_iff_linearCombination, Finsupp.linearCombination_apply] at h ⊢
  obtain ⟨f, hf, hf0⟩ := h
  wlog hwlog : ∃ i ∈ f.support, ¬ (y : Fq[y]) ∣ f i generalizing f
  · simp only [not_and, not_exists, not_not] at hwlog
    have h0' : (y : Fq[y]) ≠ 0 := by simp [Subsemiring.mk_eq_zero y, h0]
    letI instWfDvdMonoid : WfDvdMonoid Fq[y] := adjoin_wfDvdMonoid_of_transcendental ht
    have hIrr : Irreducible (y : Fq[y]) := adjoin_irreducible_gen_of_transcendental ht
    obtain ⟨n, f', h0f', hf'sup, hfdiv, hf'⟩ :=
      WfDvdMonoid.max_power_factor_of_family_finsupp _ hIrr f hf0
    apply this f' ?_ h0f' hf'
    have : ∀ i ∈ f'.support, f i • (Quotient.out ∘ b) i =
      (y : Fq[y]) ^ n • f' i • (Quotient.out ∘ b) i :=
      (fun i hi ↦ by simp [hfdiv i, mul_smul])
    simp only [Finsupp.sum, (Finset.sum_congr hf'sup.symm this), ← Finset.smul_sum,
      smul_eq_zero (r := (y : Fq[y]) ^ n), pow_eq_zero_iff', ne_eq] at hf
    obtain ⟨h, _⟩ | h := hf <;> tauto
  · let g := (Algebra.adjoin.evalOfTranscendental ht 0)
    use Finsupp.mapRange g (by simp) f
    constructor
    · rw [Finsupp.sum_mapRange_index (by simp)]
      convert congrArg (Ideal.Quotient.mk (maximalIdeal R)) hf
      simp only [Finsupp.sum, map_sum]
      apply (Finset.sum_congr (by simp) (fun a ha1 ↦ ?_))
      induction f a using adjoin_singleton_induction with
      | f q =>
        simp only [Algebra.adjoin.evalOfTranscendental, AlgHom.coe_comp,
          coe_aeval_eq_eval, AlgHom.coe_coe, comp_apply, Polynomial.aeval_adjoin_gen_eq,
          algEquivOfTranscendental_symm_aeval Fq y ht q, smul_def, Subalgebra.algebraMap_apply,
          coe_aeval_mk_apply, map_mul, Ideal.Quotient.mk_out, g]
        congr
        apply coincide_explicit_quot R _ hy
    · obtain ⟨w, hwmem, hw⟩ := hwlog
      simp_all only [ne_eq, comp_apply, Finsupp.ext_iff, Finsupp.coe_zero, Pi.ofNat_apply,
        not_forall, Finsupp.mem_support_iff, Finsupp.mapRange_apply,
        adjoin.evalOfTranscendental_eq_zero_iff, map_zero, sub_zero, g]
      use w

open scoped IntermediateField IntermediateField.algebraAdjoinAdjoin in
theorem lift_LinearIndependent_family {ι : Type*} (y : R) (h0 : y ≠ 0) (b : ι → P)
    (hy : IsLocalRing.maximalIdeal R = span {y}) (h : LinearIndependent Fq b) :
    ∃ b' : ι → F, LinearIndependent Fq⟮(y : F)⟯ b' := by
  use (algebraMap R F) ∘ (Quotient.out ∘ b)
  rw [← LinearIndependent.iff_fractionRing Fq[y : F] Fq⟮(y : F)⟯]
  apply lift_LinearIndependent_family1 R y h0 _ hy h

open IntermediateField

theorem FunctionField.residueField_finite_aux (y : R) (h0 : y ≠ 0)
    (hy : IsLocalRing.maximalIdeal R = Ideal.span {y})
    [FiniteDimensional Fq⟮(y : F)⟯ F] :
    FiniteDimensional Fq P := by
  classical
  obtain ⟨j, ⟨b'⟩⟩ := Module.Basis.exists_basis Fq P
  have : Finite j :=
    have ⟨b₀, hb⟩ :=
      lift_LinearIndependent_family R y (ι := j) h0 b' hy (Module.Basis.linearIndependent b')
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
  have hyt := ValuationSubring.transcendental_of_mem_maximalIdeal Fq y h0
    (hy ▸ Ideal.mem_span_singleton_self _)
  replace hyt := (by simpa [← transcendental_algebraMap_iff
                        (algebraMap_injective_of_field_isFractionRing R F F F)] using hyt)
  letI := finiteDimensional_of_transcendental' (Fq := Fq) (K := F) (y := y) hyt
  exact FunctionField.residueField_finite_aux _ y h0 hy

end IsTrivialOn

section Finite

variable [Algebra (RatFunc Fq) F] [IsScalarTower Fq (RatFunc Fq) F] [FunctionField Fq F]
  [IsDiscreteValuationRing R]

instance FunctionField.residueField_finite_of_fintype [Finite Fq] :
    FiniteDimensional Fq (ResidueField R) :=
  residueField_finite _

variable (Fq)

-- TODO: State in terms of ValuativeRel?
def _root_.Valuation.degree : ℕ := Module.finrank Fq (ResidueField R)

end Finite
