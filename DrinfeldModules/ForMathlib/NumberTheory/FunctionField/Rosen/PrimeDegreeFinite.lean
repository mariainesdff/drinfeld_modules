/-
Copyright (c) 2026 María Inés de Frutos-Fernández, Xavier Généreux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: María Inés de Frutos-Fernández, Xavier Généreux
-/
import Mathlib.NumberTheory.FunctionField
import Mathlib.RingTheory.Valuation.Basic
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.FieldTheory.Finite.Valuation
import DrinfeldModules.Place.Basic

/-! # Degree of places and valuations -/

noncomputable section

open Function Valuation Algebra IsLocalRing

/-
## Notation
In what follows, `F` is a function field over the base field `k`. -/

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

open Polynomial

variable (k) in
theorem ValuationSubring.transcendental_of_mem_maximalIdeal (A : ValuationSubring F)
    [A.valuation.IsTrivialOn k] (y : A) (h0 : y ≠ 0)
    (hy : y ∈ maximalIdeal A) : Transcendental k y := by
  suffices Transcendental k (y : F) from
    (transcendental_algebraMap_iff Subtype.val_injective).mp this
  apply Valuation.transcendental_of_ne_one (v := A.valuation) k y (by simpa using h0) ?_
  simp_all [ValuationSubring.valuation_eq_one_iff]


section Algebra

section CommRing

variable {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
variable [Algebra A B] [Algebra B C] [Algebra A C] [IsScalarTower A B C]

open Algebra

variable {y : B}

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
  obtain ⟨j, hjs, hj⟩ := s.exists_min_image (fun x ↦ multiplicity b (f x)) hsNe
  refine ⟨multiplicity b (f j),
    fun i hi ↦ (pow_dvd_pow b (hj i hi)).trans (pow_multiplicity_dvd b (f i)), j, hjs,
    (FiniteMultiplicity.of_not_isUnit hbI.not_isUnit (hNe0 j hjs)).not_pow_dvd_of_multiplicity_lt
      (lt_add_one _)⟩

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
  contrapose! hj
  rw [hf j hmem, pow_succ]
  exact mul_dvd_mul_left _ hj

theorem WfDvdMonoid.max_power_factor_of_family_finsupp [IsDomain B] [WfDvdMonoid B]
    {ι : Type*} (b : B) (hbI : Irreducible b) (f : ι →₀ B) (h0 : f ≠ 0) :
    ∃ (n : ℕ) (f' : ι →₀ B), f' ≠ 0 ∧ f'.support = f.support
      ∧ (∀ i, f i = b ^ n * f' i) ∧ ∃ j ∈ f'.support, ¬ (b ∣ f' j) := by
  classical
  obtain ⟨n, h1, ⟨j, hmem, hj⟩⟩ := WfDvdMonoid.multiplicity_finsupp b hbI f h0
  choose! f' hf using h1
  let f₀ : ι →₀ B := ⟨f.support, f', by aesop⟩
  use n, f₀
  refine ⟨?_, ?_, ?_⟩
  · aesop (add norm Finsupp.ext_iff)
  · aesop
  · simp only [Finsupp.coe_mk, Finsupp.mem_support_iff, ne_eq, f₀]
    use hf, j
    refine ⟨by aesop, ?_⟩
    contrapose! hj
    rw [hf j, pow_succ]
    exact mul_dvd_mul_left _ hj

end CommRing

end Algebra

/- The intermediate results below need only that the base field `k` maps into a
valuation subring `A` (the `Subalgebra` part of a `Place`); they do not need discreteness. -/
section ValuationSubring

variable (A : ValuationSubring F) [A.valuation.IsTrivialOn k]

local notation "P" => (ResidueField A)

theorem coincide (p : k[X]) {y : A}
    (hy : y ∈ maximalIdeal A) :
    algebraMap k P (p.aeval 0) = algebraMap A P (p.aeval y) := by
  rw [IsScalarTower.algebraMap_apply k A P, ResidueField.algebraMap_eq, ← sub_eq_zero,
    ← _root_.map_sub, residue_eq_zero_iff]
  refine Ideal.mem_of_dvd _ ?_ hy
  have this := (_root_.map_dvd (aeval y) (X_dvd_sub_C (p := p))).neg_right
  simp only [_root_.map_sub, neg_sub] at this
  convert this <;> simp [coeff_zero_eq_eval_zero]

open Algebra

open Ideal

open scoped Algebra in
/-- Given `y` transcendental over `k`, evaluation at `y` with `0` agrees with reduction modulo
the maximal ideal. -/
theorem coincide_evalOfTranscendental {y : A} (ht : Transcendental k y)
    (hy : y ∈ maximalIdeal A) (x : k[y]) :
    algebraMap k P (Algebra.adjoin.evalOfTranscendental ht 0 x) = algebraMap A P x := by
  induction x using adjoin_singleton_induction with
  | f q =>
    rw [Algebra.adjoin.evalOfTranscendental_aeval]
    simpa using coincide A q hy

open Quotient Finsupp in
open scoped Algebra in
theorem lift_LinearIndependent_family1 {ι : Type*} (y : A) (h0 : y ≠ 0)
    (b : ι → P) (hy : y ∈ maximalIdeal A) (h : LinearIndependent k b) :
    LinearIndependent k[y : F] ((algebraMap A F) ∘ out ∘ b) := by
  have ht := ValuationSubring.transcendental_of_mem_maximalIdeal k A y h0 hy
  suffices LinearIndependent k[y] (out ∘ b) from
    LinearIndependent.map_of_surjective_injective this
      (algebraMap _ k[algebraMap A F y]) (algebraMap A F).toAddMonoidHom
      (RingHom.adjoinAlgebraMap_surjective y) (by simp) (fun _ _ ↦ rfl)
  contrapose! h
  simp only [not_linearIndependent_iff_linearCombination, linearCombination_apply] at h ⊢
  obtain ⟨f, hf, hf0⟩ := h
  have hWf : WfDvdMonoid k[y] := adjoin_wfDvdMonoid_of_transcendental ht
  have hIrr : Irreducible (y : k[y]) := adjoin_irreducible_gen_of_transcendental ht
  obtain ⟨n, f', -, -, hfdiv, j, -, hj⟩ :=
    WfDvdMonoid.max_power_factor_of_family_finsupp _ hIrr f hf0
  rw [show f = (y : k[y]) ^ n • f' from ext fun i ↦ by simpa using hfdiv i,
    Finsupp.sum_smul_index' (by simp)] at hf
  replace hf : (f'.sum fun i a ↦ a • (out ∘ b) i) = 0 := by
    simp only [Finsupp.sum, smul_eq_mul, mul_smul, ← Finset.smul_sum, smul_eq_zero,
      pow_eq_zero_iff', ne_eq] at hf
    exact hf.resolve_left fun ⟨hy0, _⟩ ↦ (by aesop)
  let g := Algebra.adjoin.evalOfTranscendental ht 0
  refine ⟨mapRange g (by simp) f', ?_, ?_⟩
  · rw [sum_mapRange_index (by simp)]
    suffices (f'.sum fun a c ↦ g c • b a)
        = algebraMap A P (f'.sum fun i a ↦ a • (out ∘ b) i) by
      rw [this, hf, map_zero]
    simp only [Finsupp.sum, map_sum, smul_def, Subalgebra.algebraMap_apply, map_mul, g]
    refine Finset.sum_congr rfl fun a _ ↦
      congr_arg₂ (· * ·) (coincide_evalOfTranscendental A ht hy _)
      (Quotient.out_eq (b a)).symm
  · exact ne_iff.mpr
      ⟨j, by simpa [g, adjoin.evalOfTranscendental_eq_zero_iff] using hj⟩

open scoped IntermediateField IntermediateField.algebraAdjoinAdjoin in
theorem lift_LinearIndependent_family {ι : Type*} (y : A) (h0 : y ≠ 0)
    (b : ι → P) (hy : y ∈ maximalIdeal A) (h : LinearIndependent k b) :
    ∃ b' : ι → F, LinearIndependent k⟮(y : F)⟯ b' := by
  use (algebraMap A F) ∘ (Quotient.out ∘ b)
  rw [← LinearIndependent.iff_fractionRing k[y : F] k⟮(y : F)⟯]
  apply lift_LinearIndependent_family1 A y h0 _ hy h

open IntermediateField

theorem FunctionField.residueField_finite_aux (y : A) (h0 : y ≠ 0)
    (hy : y ∈ maximalIdeal A)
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

@[congr]
theorem ValuationSubring.finrank_residueField_congr {A B : ValuationSubring F}
    [A.valuation.IsTrivialOn k] [B.valuation.IsTrivialOn k] (h : A = B) :
    Module.finrank k (ResidueField A) = Module.finrank k (ResidueField B) := by
  subst h
  rfl

section Place

variable (w : Place k F) [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F]
  [FunctionField k F]

lemma FunctionField.residueField_finite :
    FiniteDimensional k (ResidueField w) := by
  obtain ⟨y, hy, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (IsDiscreteValuationRing.not_a_field w)
  have hyt : Transcendental k (y : F) :=
    (transcendental_algebraMap_iff (A := F) Subtype.val_injective).mpr
      (w.toValuationSubring.transcendental_of_mem_maximalIdeal k y h0 hy)
  have := finiteDimensional_of_adjoin_transcendental (F := k) (K := F) (y := y) hyt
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
