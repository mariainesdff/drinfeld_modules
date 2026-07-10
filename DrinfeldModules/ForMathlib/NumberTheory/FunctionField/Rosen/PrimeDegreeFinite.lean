import Mathlib.NumberTheory.FunctionField
import Mathlib.RingTheory.Valuation.Basic
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.FieldTheory.Finite.Valuation
import DrinfeldModules.Place.Basic

/-! # Place are finite -/

noncomputable section

open Function Multiplicative Set Valuation Algebra IsLocalRing

/-
## Notation
In what follows, `F` is a function field over the base field `k`. -/

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

open Polynomial

open ValuationRing

variable (k) in
theorem ValuationSubring.transcendental_of_mem_maximalIdeal (A : ValuationSubring F)
    [A.valuation.IsTrivialOn k] (y : A) (h0 : y ≠ 0)
    (hy : y ∈ maximalIdeal A) : Transcendental k y := by
  suffices Transcendental k (y : F) by
    unfold Transcendental at *
    contrapose! this
    apply IsAlgebraic.algebraMap (S := A) this
  apply Valuation.transcendental_of_ne_one (v := A.valuation) k y (by aesop) ?_
  simp_all [ValuationSubring.valuation_eq_one_iff]


section Algebra

section CommRing

variable {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
variable [Algebra A B] [Algebra B C] [Algebra A C] [IsScalarTower A B C]

open Algebra

variable {y : B}

-- TODO: Delete after updating mathlib
instance {A B : Type*} [CommSemiring A] [Semiring B] [Algebra A B] (x : B) :
    CoeDep B x (Algebra.adjoin A {x}) where
  coe := ⟨x, (Algebra.self_mem_adjoin_singleton A x)⟩

instance {A B : Type*} [CommSemiring A] [Semiring B] [Algebra A B] (x : B) (p : Polynomial A) :
    CoeDep B (p.aeval x) (Algebra.adjoin A {x}) where
  coe := ⟨(p.aeval x), (aeval_mem_adjoin_singleton A x)⟩

variable (p : Polynomial A)

open Ideal

-- See #37723 for this section

@[simp]
theorem Polynomial.aeval_adjoin_gen_eq (w : Type*) {A : Type*} [CommSemiring w] [Semiring A]
    [Algebra w A] {p : Polynomial w} (x : A) :
    (aeval x p : w[x]) = aeval (x : w[x]) p := by
  ext; simp

theorem Algebra.adjoin_wfDvdMonoid_of_transcendental [UniqueFactorizationMonoid A]
    (ht : Transcendental A y) : WfDvdMonoid A[y] :=
  ((algEquivOfTranscendental (R := A) y ht).toMulEquiv.uniqueFactorizationMonoid
    uniqueFactorizationMonoid).toIsWellFounded

theorem Algebra.adjoin_irreducible_gen_of_transcendental (ht : Transcendental A y) [IsDomain A] :
    Irreducible (y : A[y]) := by
  simpa [← MulEquiv.irreducible_iff (algEquivOfTranscendental (R := A) y ht)]
    using irreducible_X (R := A)

/-- Evaluation `A[y] →ₐ[A] A` sending the transcendental generator `y` to `c`, defined by
transporting `Polynomial.aeval c` along the isomorphism `A[X] ≃ₐ[A] A[y]`. -/
def Algebra.adjoin.evalOfTranscendental (ht : Transcendental A y) (c : A) : A[y] →ₐ[A] A :=
  (aeval c).comp (algEquivOfTranscendental A y ht).symm

theorem Algebra.adjoin.evalOfTranscendental_aeval (ht : Transcendental A y) (c : A) :
    (evalOfTranscendental ht c) (p.aeval y : A[y]) = p.aeval c := by
  simp_all [evalOfTranscendental, algEquivOfTranscendental_symm_aeval A y ht p]

theorem Algebra.adjoin.evalOfTranscendental_eq_zero_iff (ht : Transcendental A y) (x : A[y])
    (c : A) : evalOfTranscendental ht c x = 0 ↔ ((y : A[y]) - algebraMap A A[y] c) ∣ x := by
  simp [evalOfTranscendental, ← map_dvd_iff (algEquivOfTranscendental A y ht).symm,
    Polynomial.dvd_iff_isRoot]

-----

-- In #37724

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
  simp_all only [ne_eq, dvd_def]
  obtain ⟨w, h⟩ := hj
  simp_all only
  ring_nf
  simp_all only [mul_eq_mul_left_iff, mul_eq_zero, pow_eq_zero_iff', ne_eq, exists_or_eq_left']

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
    simp_all only [ne_eq, dvd_def]
    obtain ⟨w, h⟩ := hj
    simp_all only
    (ring_nf)
    simp_all only [mul_eq_mul_left_iff, mul_eq_zero, pow_eq_zero_iff', ne_eq, exists_or_eq_left']

end CommRing

end Algebra

/- The intermediate results below need only that the base field `k` maps into a
valuation subring `A` (the `Subalgebra` part of a `Place`); they do not need discreteness. -/
section ValuationSubring

variable (A : ValuationSubring F) [A.valuation.IsTrivialOn k]

local notation "P" => (ResidueField A)

theorem coincide_explicit_quot (p : k[X]) {y : A}
    (hy : maximalIdeal A = Ideal.span {y}) :
    algebraMap k (A ⧸ maximalIdeal A) (p.aeval 0) =
    algebraMap A (A ⧸ maximalIdeal A) (p.aeval y) := by
  rw [show algebraMap k (A ⧸ (maximalIdeal A))
      = (Ideal.Quotient.mk (maximalIdeal A)).comp (algebraMap k A) by rfl]
  rw [show algebraMap A (A ⧸ (maximalIdeal A)) = (Ideal.Quotient.mk (maximalIdeal A)) by rfl]
  simp only [RingHom.coe_comp, comp_apply, Ideal.Quotient.eq, hy, Ideal.mem_span_singleton]
  obtain this := (_root_.map_dvd (aeval y) (X_dvd_sub_C (p := p))).neg_right
  simp only [_root_.map_sub, neg_sub] at this
  convert this <;> simp [coeff_zero_eq_eval_zero]

theorem coincide (p : k[X]) {y : A}
    (hy : IsLocalRing.maximalIdeal A = Ideal.span {y}) :
    algebraMap k P (p.aeval 0) = algebraMap A P (p.aeval y) :=
  coincide_explicit_quot A p hy

theorem coincide' (p : k[X]) {y : A}
    (hy : IsLocalRing.maximalIdeal A = Ideal.span {y}) :
    algebraMap k P (p.eval 0) = (Ideal.Quotient.mk (maximalIdeal A)) (aeval y p) :=
  coincide_explicit_quot A p hy

open Algebra

open Ideal

open scoped Algebra in
theorem lift_LinearIndependent_family1 {ι : Type*} (y : A) (h0 : y ≠ 0)
    (b : ι → P) (hy : IsLocalRing.maximalIdeal A = span {y}) (h : LinearIndependent k b) :
    LinearIndependent k[y : F] ((algebraMap A F) ∘ Quotient.out ∘ b) := by
  have ht := ValuationSubring.transcendental_of_mem_maximalIdeal k A y h0
    (hy ▸ mem_span_singleton_self y)
  suffices LinearIndependent k[y] (Quotient.out ∘ b) from
    LinearIndependent.map_of_surjective_injective this
      (algebraMap _ k[algebraMap A F y]) (algebraMap A F).toAddMonoidHom
      (RingHom.adjoinAlgebraMap_surjective y) (by simp) (fun _ _ ↦ rfl)
  contrapose! h
  simp only [not_linearIndependent_iff_linearCombination, Finsupp.linearCombination_apply] at h ⊢
  obtain ⟨f, hf, hf0⟩ := h
  wlog hwlog : ∃ i ∈ f.support, ¬ (y : k[y]) ∣ f i generalizing f
  · simp only [not_and, not_exists, not_not] at hwlog
    have h0' : (y : k[y]) ≠ 0 := by simp [Subtype.ext_iff, h0]
    letI instWfDvdMonoid : WfDvdMonoid k[y] := adjoin_wfDvdMonoid_of_transcendental ht
    have hIrr : Irreducible (y : k[y]) := adjoin_irreducible_gen_of_transcendental ht
    obtain ⟨n, f', h0f', hf'sup, hfdiv, hf'⟩ :=
      WfDvdMonoid.max_power_factor_of_family_finsupp _ hIrr f hf0
    apply this f' ?_ h0f' hf'
    have : ∀ i ∈ f'.support, f i • (Quotient.out ∘ b) i =
      (y : k[y]) ^ n • f' i • (Quotient.out ∘ b) i :=
      (fun i hi ↦ by simp [hfdiv i, mul_smul])
    simp only [Finsupp.sum, (Finset.sum_congr hf'sup.symm this), ← Finset.smul_sum,
      smul_eq_zero (r := (y : k[y]) ^ n), pow_eq_zero_iff', ne_eq] at hf
    obtain ⟨h, _⟩ | h := hf <;> tauto
  · let g := (Algebra.adjoin.evalOfTranscendental ht 0)
    use Finsupp.mapRange g (by simp) f
    constructor
    · rw [Finsupp.sum_mapRange_index (by simp)]
      have heq : (f.sum fun a c ↦ g c • b a)
          = algebraMap A (ResidueField A) (f.sum fun i a ↦ a • (Quotient.out ∘ b) i) := by
        simp only [Finsupp.sum, map_sum]
        apply (Finset.sum_congr (by simp) (fun a ha1 ↦ ?_))
        induction f a using adjoin_singleton_induction with
        | f q =>
          simp only [smul_def, Subalgebra.algebraMap_apply, map_mul, g]
          refine congr_arg₂ (· * ·) ?_ (Quotient.out_eq (b a)).symm
          rw [Algebra.adjoin.evalOfTranscendental_aeval]
          exact coincide A q hy
      rw [heq, hf, map_zero]
    · obtain ⟨i, _, _⟩ := hwlog
      simp_all only [ne_eq, comp_apply, Finsupp.ext_iff, Finsupp.coe_zero, Pi.ofNat_apply,
        not_forall, Finsupp.mem_support_iff, Finsupp.mapRange_apply,
        adjoin.evalOfTranscendental_eq_zero_iff, map_zero, sub_zero, g]
      use i

open scoped IntermediateField IntermediateField.algebraAdjoinAdjoin in
theorem lift_LinearIndependent_family {ι : Type*} (y : A) (h0 : y ≠ 0)
    (b : ι → P) (hy : IsLocalRing.maximalIdeal A = span {y}) (h : LinearIndependent k b) :
    ∃ b' : ι → F, LinearIndependent k⟮(y : F)⟯ b' := by
  use (algebraMap A F) ∘ (Quotient.out ∘ b)
  rw [← LinearIndependent.iff_fractionRing k[y : F] k⟮(y : F)⟯]
  apply lift_LinearIndependent_family1 A y h0 _ hy h

open IntermediateField

theorem FunctionField.residueField_finite_aux (y : A) (h0 : y ≠ 0)
    (hy : IsLocalRing.maximalIdeal A = Ideal.span {y})
    [FiniteDimensional k⟮(y : F)⟯ F] :
    FiniteDimensional k P := by
  classical
  obtain ⟨j, ⟨b'⟩⟩ := Module.Basis.exists_basis k P
  have : Finite j :=
    have ⟨b₀, hb⟩ :=
      lift_LinearIndependent_family A y (ι := j) h0 b' hy (Module.Basis.linearIndependent b')
    LinearIndependent.finite hb
  exact Module.Basis.finiteDimensional_of_finite b'

end ValuationSubring

section Place

variable (w : Place k F) [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F]
  [FunctionField k F]

lemma FunctionField.residueField_finite :
    FiniteDimensional k (ResidueField w) := by
  obtain ⟨y, hy⟩ := IsDiscreteValuationRing.toIsPrincipalIdealRing.principal
      (IsLocalRing.maximalIdeal w)
  have h0 : y ≠ 0 := by
    simp [← Ideal.span_singleton_eq_bot, ← Ideal.submodule_span_eq, ← hy,
      IsDiscreteValuationRing.not_a_field]
  have hyt := w.toValuationSubring.transcendental_of_mem_maximalIdeal k y h0
    (hy ▸ Ideal.mem_span_singleton_self _)
  replace hyt := by simpa [← transcendental_algebraMap_iff
                        (algebraMap_injective_of_field_isFractionRing w F F F)] using hyt
  letI := finiteDimensional_of_adjoin_transcendental (F := k) (K := F) (y := y) hyt
  exact FunctionField.residueField_finite_aux w.toValuationSubring y h0 hy

/-- The degree of a place `w` of `F` over the base field `k`: the `k`-dimension of its residue
field. (Finite when `F` is a function field over `k`, see `FunctionField.residueField_finite`.) -/
def Place.degree : ℕ := Module.finrank k (ResidueField w)

lemma Place.degree_pos : 0 < w.degree :=
  have := FunctionField.residueField_finite w
  Module.finrank_pos

end Place

section Valuation

variable {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]

variable (k)

/-- The degree of a valuation `v` on `F` trivial on the base field `k`: the `k`-dimension of
the residue field of its valuation subring. -/
def _root_.Valuation.degree (v : Valuation F Γ₀) [v.IsTrivialOn k] : ℕ :=
  Module.finrank k (ResidueField v.valuationSubring)

open WithZero in
lemma Place.degree_ofValuation (v : Valuation F Γ₀) [v.IsRankOneDiscrete] [v.IsTrivialOn k] :
    (Place.ofValuation k v).degree = v.degree k := rfl

variable [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F] [FunctionField k F]


lemma _root_.Valuation.degree_pos (v : Valuation F Γ₀) [v.IsRankOneDiscrete]
    [v.IsTrivialOn k] : 0 < v.degree k :=
  (Place.ofValuationSubring k v.valuationSubring).degree_pos

end Valuation
