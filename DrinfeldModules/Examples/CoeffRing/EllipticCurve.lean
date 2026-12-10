/-
Copyright (c) 2026 María Inés de Frutos-Fernández, Xavier Généreux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: María Inés de Frutos-Fernández, Xavier Généreux
-/
import DrinfeldModules.CoeffRing.Defs
import DrinfeldModules.Examples.CoeffRing.Polynomial
import DrinfeldModules.ForMathlib.Algebra.Algebra.Operations
import DrinfeldModules.ForMathlib.RingTheory.AdjoinRoot
import DrinfeldModules.ForMathlib.RingTheory.DedekindDomain.ComapMaximalIdeal
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
import Mathlib.FieldTheory.Finite.Valuation
import Mathlib.FieldTheory.Galois.IsGaloisGroup
import Mathlib.NumberTheory.RatFunc.Ostrowski
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.Tactic.Polynomial.Basic

import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.NumberTheory.RamificationInertia.Valuation
import Mathlib.RingTheory.RamificationInertia.Basic
--TODO: replace previous after Mathlib update
--import Mathlib.RingTheory.DedekindDomain.AdicValuation.Ramification

/-! # The coefficient ring of the valuation at infinity on the function field of an elliptic curve

## Main results

* `Examples.EllipticCurve.isCoeffRing_A` : let `C` be the elliptic curve over `𝔽₂` defined by
  the Weierstrass equation `y ^ 2 + y = x ^ 3 + x + 1`. Let `F` be the function field of `C`, that
  is, the field obtained by adjoining a root of this equation to `𝔽₂⟮X⟯`, and let `v` be the unique
  valuation at infinity on `F`. Then the ring `A := 𝔽₂[x][y]/(y ^ 2 + y - x ^ 3 - x - 1)` is a
  coefficient ring for `v`.
-/

noncomputable section

open RatFunc Polynomial Valuation

namespace Examples

namespace EllipticCurve

/-! # Example over an elliptic curve

  In this section, we take `F` to be the function field of the elliptic curve over `𝔽₂`
  defined by the Weierstrass equation `y ^ 2 + y = x ^ 3 + x + 1` and study the
  coefficient ring associated to the unique place at infinity of `F`. -/

open NNReal

variable {Γ : Type*}

/-- `k` denotes the finite field with two elements. -/
abbrev k := ZMod 2
/-- `x` denotes the variable in the polynomial ring over `k`. -/
abbrev x := Polynomial.X (R := k)
/-- `y` denotes the variable in the polynomial ring over `k[X]`. -/
abbrev y := Polynomial.X (R := k[X])
/-- `f := y ^ 2 + y x ^ 3 + x + 1` is the polynomial defining the elliptic curve. -/
abbrev f := y ^ 2 + y + Polynomial.C (x ^ 3 + x + 1)

section DefiningPolynomial

lemma deg_cubic_eq_three : (x ^ 3 + x + 1).natDegree = 3 := by
  have : 1 + x.coeff 3 ≠ 0 := by simp [coeff_X]
  compute_degree!

lemma cubic_irred : Irreducible (x ^ 3 + x + 1) := by
  have : Fintype k := Fintype.ofFinite k
  have h3 : (x ^ 3 + x + 1).natDegree = 3 := deg_cubic_eq_three
  rw [irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega),
    roots_eq_zero_iff_isRoot_eq_bot]
  · ext c
    simp only [IsRoot.def, Polynomial.eval_add, eval_pow, Polynomial.eval_X, Polynomial.eval_one,
      Pi.bot_apply, «Prop».bot_eq_false, iff_false]
    have hc : c = 0 ∨ c = 1 := by
      rw [← ZMod.val_eq_one one_lt_two, ← ZMod.val_eq_zero]
      grind
    grind
  · exact Polynomial.ne_zero_of_natDegree_gt (n := 0) (by simp [h3])

lemma f_monic : f.Monic := by
  simp only [f, y, map_add, map_pow, map_one]
  monicity <;> grind

lemma degree_f_eq_two : f.degree = 2 := by
  simp only [f, y]
  compute_degree <;> simp

lemma f_ne_zero : f ≠ 0 := by
  have : f.degree = 2 := degree_f_eq_two
  aesop

lemma f_ne_one : f ≠ 1 := by
  have : f.degree = 2 := degree_f_eq_two
  aesop

lemma natDegree_f_eq_two : f.natDegree = 2 := by
  have hf := degree_f_eq_two
  rwa [degree_eq_natDegree f_ne_zero, show (2 : WithBot ℕ) = (2 : ℕ) by rfl, Nat.cast_inj] at hf

lemma Polynomial.isMonicOfDegreeOne_of_mul {R : Type*} [Semiring R] [Nontrivial R]
    [NoZeroDivisors R] {f g g' : R[X]} (hg : g.Monic) (hg' : g'.Monic)
    (hg1 : g ≠ 1) (hg'1 : g' ≠ 1) (hf : f.IsMonicOfDegree 2) (h : g * g' = f) :
    g.IsMonicOfDegree 1 ∧ g'.IsMonicOfDegree 1 := by
  have h2 : g.natDegree + g'.natDegree = 2 := by
    rw [← natDegree_mul (hg.ne_zero) (hg'.ne_zero), h, hf.1]
  obtain ⟨hgd, hg'd⟩ : g.natDegree = 1 ∧ g'.natDegree = 1 := by
    have h1 : g.natDegree = 1 := by
      have hle : g.natDegree ≤ 1 := by
        have : g.natDegree ≠ 2 := by aesop
        omega
      rw [Nat.le_one_iff_eq_zero_or_eq_one] at hle
      aesop
    grind
  exact ⟨⟨hgd, hg⟩, ⟨hg'd, hg'⟩⟩

open Polynomial in
lemma f_irred : Irreducible f := by
  rw [irreducible_of_monic f_monic f_ne_one]
  intro g g' hg hg'
  contrapose!
  intro h1 h
  have := Polynomial.isMonicOfDegreeOne_of_mul hg hg' h1.1 h1.2 ⟨natDegree_f_eq_two, f_monic⟩ h
  obtain ⟨a, rfl⟩ : ∃ a, g = y + .C a := isMonicOfDegree_one_iff.mp this.1
  obtain ⟨b, rfl⟩ : ∃ b, g' = y + .C b := isMonicOfDegree_one_iff.mp this.2
  ring_nf at h
  rw [Polynomial.ext_iff] at h
  have hadd : a + b = 1 := by
    specialize h 1
    simp only [X_mul_C, coeff_add, coeff_mul_X, coeff_C_zero, coeff_X_pow, OfNat.one_ne_ofNat,
      ↓reduceIte, add_zero, coeff_mul_C, coeff_C_succ, zero_mul, coeff_X_one] at h
    rw [← h]
  have hmul : x ^ 3 + x + 1 = a * b := by
    specialize h 0
    simp only [X_mul_C, coeff_add, mul_coeff_zero, coeff_C_zero, coeff_X_zero, mul_zero,
      coeff_X_pow, OfNat.zero_ne_ofNat, ↓reduceIte, add_zero, zero_add] at h
    rw [h]
    polynomial
  have hx : x ^ 3 + x + 1 ≠ 0 :=
    ne_zero_of_natDegree_gt (n := 0) (by simp only [deg_cubic_eq_three, Nat.ofNat_pos])
  rcases of_irreducible_mul (hmul ▸ cubic_irred) with hu | hu
  all_goals
  obtain ⟨c, hc, rfl⟩ := isUnit_iff.mp hu
  simp_all -- still slow, but better

end  DefiningPolynomial

open AdjoinRoot Module

section CoordinateRing

/-- `α` is a root of `f`. -/
abbrev α := AdjoinRoot.root f
/-- `A` is the affine coordinate ring of the elliptic curve defined by `f`. -/
abbrev A := AdjoinRoot f

instance : IsDomain A := AdjoinRoot.isDomain_of_prime (irreducible_iff_prime.mp f_irred)

/-- The power basis of `A` over `k[X]`. The lemmas below show that it is equal to `{1, α}`. -/
def powerBasisA : PowerBasis k[X] A := powerBasis' f_monic

theorem powerBasisA_gen : powerBasisA.gen = α := by simp [powerBasisA]

theorem powerBasisA_dim : powerBasisA.dim = 2 := by
  simp only [powerBasisA, powerBasis'_dim, natDegree_add_C, y]
  compute_degree
  exact one_ne_zero

lemma exists_linearComb_A (a : A) : ∃ (p q : k[X]), a = p + q * α := by
  obtain ⟨p, hp2, hp⟩ := powerBasisA.exists_eq_aeval a
  rw [powerBasisA_dim] at hp2
  use p.coeff 0, p.coeff 1
  simp only [hp, powerBasisA_gen, aeval_eq]
  nth_rw 1 [p.as_sum_range_C_mul_X_pow' hp2]
  simp [Finset.sum_range]

instance : Module.Finite k[X] A := Finite.of_basis powerBasisA.basis

lemma finrank_A : finrank k[X] A = 2 := by
  simp [finrank_eq_card_basis powerBasisA.basis, powerBasisA_dim]

instance : Algebra.IsAlgebraic k[X] A := inferInstance

lemma A.ext_iff (a b c d : k[X]) : a + b * α = c + d * α ↔ a = c ∧ b = d := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp_all⟩
  have hli : LinearIndependent k[X] ![1, α] := by
    have h : LinearIndependent k[X] powerBasisA.basis := powerBasisA.basis.linearIndependent
    simp only [PowerBasis.coe_basis, linearIndependent_iff, Nat.succ_eq_add_one,
      Nat.reduceAdd] at h ⊢
    intro l hl
    simp only [Finsupp.linearCombination_apply] at hl
    have h0 : (l.sum fun i a ↦ a • powerBasisA.gen ^ (i : ℕ)) = 0 := by
      rw [powerBasisA_gen]
      convert! hl with n x
      fin_cases n <;> simp
    specialize h (l.equivCongrLeft (finCongr powerBasisA_dim).symm)
    simp only [finCongr_symm, Finsupp.equivCongrLeft_apply,
      Finsupp.linearCombination_equivMapDomain] at h
    specialize h h0
    simp only [Finsupp.ext_iff, Finsupp.equivMapDomain_apply, finCongr_symm, finCongr_apply,
      Finsupp.coe_zero, Pi.zero_apply] at h
    simpa [Finsupp.ext_iff] using
      ⟨h ((finCongr powerBasisA_dim).symm 0), h ((finCongr powerBasisA_dim).symm 1)⟩
  exact LinearIndependent.pair_iffₛ.mp hli a b c d (by simpa [Algebra.smul_def])

instance : CharP A 2 := by
  refine CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero ?_
  have : (2 : A) = (2 : k[X]) := rfl
  simp [this, CharTwo.two_eq_zero]

lemma α_root : α ^ 2 + α = x ^ 3 + x + 1 := by
  have hf : f.aeval α = 0 := by
    rw [aeval_def, AdjoinRoot.algebraMap_eq, AdjoinRoot.eval₂_root]
  simp only [map_add, map_pow, aeval_X, map_one, aeval_C, AdjoinRoot.algebraMap_eq] at hf
  rw [← sub_eq_zero, ← hf, CharTwo.sub_eq_add]

instance : IsTorsionFree k[X] (AdjoinRoot f) :=
  isTorsionFree_of_prime_of_degree_ne_zero (irreducible_iff_prime.mp f_irred)
    (by simp [degree_f_eq_two])

end CoordinateRing

section FunctionField

/-- `g` is `f` viewed as a polynomial over `k⟮X⟯`. -/
abbrev g := (Polynomial.map (algebraMap k[X] k⟮X⟯) f)
/-- `β` is a root of `g`. -/
abbrev β := AdjoinRoot.root g
/-- `F` is the affine coordinate ring of the elliptic curve defined by `f`. -/
abbrev F := AdjoinRoot g
/-- The image of `x` in `F`. -/
abbrev x' := algebraMap k[X] F Polynomial.X

lemma x'_eq : x' = algebraMap k⟮X⟯ F X := by
  rw [x', IsScalarTower.algebraMap_apply k[X] k⟮X⟯, algebraMap_X]

lemma α_ne_zero : α ≠ 0 := by
  simp only [α, f, y, ← mk_X, ne_eq, mk_eq_zero, map_add, map_pow, map_one, x]
  intro h
  have hdeg : (Polynomial.X ^ 2 + Polynomial.X + (Polynomial.C Polynomial.X ^ 3 +
      Polynomial.C Polynomial.X + 1 : k[X][X])).degree = 2 := by compute_degree <;> simp
  have := Polynomial.degree_le_of_dvd h X_ne_zero
  simp [hdeg] at this

lemma β_ne_zero : β ≠ 0 := by
  simp only [β, ← mk_X, ne_eq, mk_eq_zero, Polynomial.map_add, Polynomial.map_pow, map_X, map_add,
    map_pow, map_one, map_C, algebraMap_X, Polynomial.map_one]
  intro h
  have hdeg : (Polynomial.X ^ 2 + Polynomial.X + (Polynomial.C RatFunc.X ^ 3 +
      Polynomial.C RatFunc.X + 1 : k⟮X⟯[X])).degree = 2 := by compute_degree <;> simp
  have := Polynomial.degree_le_of_dvd h X_ne_zero
  simp [hdeg] at this

instance : Fact (Irreducible g) := by
  rw [fact_iff, ← Polynomial.Monic.irreducible_iff_irreducible_map_fraction_map f_monic]
  exact f_irred

lemma degree_g_eq_two : g.degree = 2 := by
  simp only [g, f, y, map_add, map_pow, map_one, Polynomial.map_add, Polynomial.map_pow, map_X,
    map_C, algebraMap_X, Polynomial.map_one]
  compute_degree <;> simp

lemma g_ne_zero : g ≠ 0 := by
  apply g.ne_zero_of_degree_gt (n := ⊥)
  rw [degree_g_eq_two]
  exact compareOfLessAndEq_eq_lt.mp rfl

lemma natDegree_g_eq_two : g.natDegree = 2 := by
  have h2 : g.degree = 2 := degree_g_eq_two
  rw [degree_eq_natDegree g_ne_zero] at h2
  exact_mod_cast h2

/-- The power basis of `F` over `k⟮X⟯`. The lemmas below show that it is equal to `{1, β}`. -/
def powerBasisF : PowerBasis k⟮X⟯ F := powerBasis g_ne_zero

lemma powerBasisF_dim : powerBasisF.dim = 2 := by
  conv_rhs => rw [← natDegree_g_eq_two]
  rfl

lemma powerBasisF_gen : powerBasisF.gen = β := rfl

lemma finrank_F : finrank k⟮X⟯ F  = 2 := by
  simp [finrank_eq_card_basis powerBasisF.basis, powerBasisF_dim]

lemma exists_linearComb_F (f : F) : ∃ (a b : k⟮X⟯), f = a + b * β := by
  obtain ⟨p, hp2, hp⟩ :=  powerBasisF.exists_eq_aeval f
  rw [powerBasisF_dim] at hp2
  use p.coeff 0, p.coeff 1
  simp only [hp, powerBasisF_gen, aeval_eq]
  nth_rw 1 [p.as_sum_range_C_mul_X_pow' hp2]
  simp [Finset.sum_range]

lemma F.ext_iff (a b c d : k⟮X⟯) : a + b * β = c + d * β ↔ a = c ∧ b = d := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp_all⟩
  have hli : LinearIndependent k⟮X⟯ ![1, β] := by
    have h : LinearIndependent k⟮X⟯ powerBasisF.basis := powerBasisF.basis.linearIndependent
    simp only [PowerBasis.coe_basis, linearIndependent_iff, Nat.succ_eq_add_one,
      Nat.reduceAdd] at h ⊢
    intro l hl
    simp only [Finsupp.linearCombination_apply] at hl
    have h0 : (l.sum fun i a ↦ a • powerBasisF.gen ^ (i : ℕ)) = 0 := by
      rw [powerBasisF_gen]
      convert! hl with n x
      fin_cases n <;> simp
    specialize h (l.equivCongrLeft (finCongr powerBasisF_dim).symm)
    simp only [finCongr_symm, Finsupp.equivCongrLeft_apply,
      Finsupp.linearCombination_equivMapDomain] at h
    specialize h h0
    simp only [Finsupp.ext_iff, Finsupp.equivMapDomain_apply, finCongr_symm, finCongr_apply,
      Finsupp.coe_zero, Pi.zero_apply] at h
    simpa [Finsupp.ext_iff] using
      ⟨h ((finCongr powerBasisF_dim).symm 0), h ((finCongr powerBasisF_dim).symm 1)⟩
  exact LinearIndependent.pair_iffₛ.mp hli a b c d (by simpa [Algebra.smul_def])

instance : Algebra.IsQuadraticExtension k⟮X⟯ F where
  exists_basis    := Free.exists_basis k⟮X⟯ F
  finrank_eq_two' := by
    simp only [finrank_eq_card_basis powerBasisF.basis, Fintype.card_fin,
      powerBasisF, powerBasis_dim, natDegree_g_eq_two]

instance : IsSplittingField k⟮X⟯ F g := by
  refine isSplittingField_iff_intermediateField.mpr ⟨?_, ?_⟩
  · refine Splits.of_natDegree_eq_two ?_ ?_ (x := β)
    · rw [Polynomial.natDegree_map, natDegree_g_eq_two]
    rw [Polynomial.eval_map, AdjoinRoot.algebraMap_eq, AdjoinRoot.eval₂_root]
  · have hg : g = minpoly k⟮X⟯ β := by
      nth_rw 1 [← (AdjoinRoot.isAdjoinRootMonic g (f_monic.map _ )).minpoly_eq Fact.out]
      rw [AdjoinRoot.isAdjoinRootMonic_root_eq_root]
    have hβ : IsIntegral k⟮X⟯ β := by simp [isIntegral_root g_ne_zero]
    have := AdjoinRoot.algEquivOfEq k⟮X⟯ _ _ hg
    have := IntermediateField.adjoinRootEquivAdjoin k⟮X⟯ hβ
    rw [eq_top_iff]
    intro f _
    apply IntermediateField.adjoin.mono k⟮X⟯ {β}
    · rw [Set.singleton_subset_iff, mem_rootSet]
      exact ⟨g_ne_zero, by rw [aeval_def, AdjoinRoot.algebraMap_eq, eval₂_root]⟩
    · rw [IntermediateField.mem_adjoin_simple_iff]
      rw [← powerBasisF.basis.sum_equivFun f]
      use ∑ i, powerBasisF.basis.equivFun f i • Polynomial.X ^ i.val, 1
      simp only [Basis.equivFun_apply, PowerBasis.coe_basis, map_sum, map_smul, aeval_eq, map_pow,
        mk_X, map_one, div_one]
      rfl

instance : Algebra.IsSeparable k⟮X⟯ F := by
  apply Algebra.isSeparable_of_separable_splitting_field k⟮X⟯ F (p := g)
  have : (1 + 1) * (Polynomial.X : k⟮X⟯[X]) = 0 := by
    convert zero_mul (Polynomial.X : k⟮X⟯[X])
    ring_nf
    simp [CharTwo.two_eq_zero]
  rw [Polynomial.separable_iff_derivative_ne_zero Fact.out]
  simp only [g, Polynomial.map_add, Polynomial.map_pow, map_X, map_add, map_pow, map_one, map_C,
    algebraMap_X, Polynomial.map_one, derivative_X_pow_succ, Nat.cast_one, pow_one,
    derivative_X, derivative_C, add_zero, derivative_one, ne_eq]
  rw [← map_pow, derivative_C, this]
  grind

instance : IsGalois k⟮X⟯ F := inferInstance

instance : FunctionField k F where
  fg_top := finite_def.mp (Finite.of_basis powerBasisF.basis)

instance : Algebra k⟮X⟯ F := inferInstance

instance : FaithfulSMul k[X] F := FaithfulSMul.trans k[X] k⟮X⟯ F

instance : CharP F 2 := by
  refine CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero ?_
  have : (2 : F) = (2 : k⟮X⟯) := rfl
  simp [this, CharTwo.two_eq_zero]

lemma β_root : β ^ 2 + β = x' ^ 3 + x' + 1 := by
  have hg : g.aeval β = 0 := by
      rw [aeval_def, AdjoinRoot.algebraMap_eq, AdjoinRoot.eval₂_root]
  simp only [Polynomial.map_add, Polynomial.map_pow, map_X, map_add, map_pow, map_one, map_C,
    algebraMap_X, Polynomial.map_one, aeval_eq, mk_X, mk_C] at hg
  rw [← sub_eq_zero, ← hg, CharTwo.sub_eq_add]
  simp only [x', ← AdjoinRoot.algebraMap_eq, add_right_inj, add_left_inj]
  rw [IsScalarTower.algebraMap_apply k[X] k⟮X⟯]
  simp

lemma β_add_one_root : eval₂ (ofAlgHom k⟮X⟯ g) (β + 1) g = 0 := by
  set poly := x ^ 3 + x + 1
  have hg : g = Polynomial.X ^ 2 + Polynomial.X +
    (Polynomial.map (algebraMap k[X] k⟮X⟯) (Polynomial.C poly)) := by simp [poly]
  have :  eval₂ (of g) β g = 0 := eval₂_root g
  simp only [hg, map_C, eval₂_add, eval₂_X_pow, eval₂_X, eval₂_C, toRingHom_ofAlgHom] at *
  rw [← this]
  ring_nf
  simp [CharTwo.two_eq_zero, ← two_add_one_eq_three]

lemma valuation_β [LinearOrderedCommGroupWithZero Γ] {w : Valuation F Γ} (hw : 1 < w x') :
    w β ^ 2 = w x' ^ 3 := by
  have h3 : w x' ^ 3 = w (x' ^ 3 + x' + 1) := by
    have h : w x' < w (x' ^ 3) := by
      nth_rw 1 [← pow_one (w x'), map_pow]
      exact pow_lt_pow_right₀ hw (by omega)
    rw [← map_pow, w.map_add_eq_of_lt_left]
    · rw [w.map_add_eq_of_lt_left h]
    · rw [w.map_add_eq_of_lt_left h]
      grind
  have h2 : w β ^ 2 = w (β ^ 2 + β) := by
    have hlt : w β < w (β ^ 2) := by
      nth_rw 1 [map_pow, ← pow_one (w β), pow_lt_pow_iff_right₀]
      · omega
      by_contra! h
      have := one_lt_pow₀ hw three_ne_zero
      have : w x' ^ 3 ≤ 1 := by
        rw [h3, ← β_root]
        apply le_trans (w.map_add _ _)
        rw [map_pow]
        exact max_le (pow_le_one₀ zero_le h) h
      grind
    rw [w.map_add_eq_of_lt_left hlt, map_pow]
  rw [h3, h2, β_root]

end FunctionField

section Algebra

/-- The `k[X]`-algebra map from `A` to `F` sending `α` to `β`. -/
def algHomAF : A →ₐ[k[X]] F := by
  apply powerBasisA.lift β
  have hf : (minpoly k[X] powerBasisA.gen) = f := by
    conv_rhs => rw [← (AdjoinRoot.isAdjoinRootMonic f f_monic).minpoly_eq f_irred]
    simp only [powerBasisA_gen, α]
    rw [AdjoinRoot.isAdjoinRootMonic_root_eq_root]
  rw [hf, Polynomial.aeval_eq_aeval_map (φ := algebraMap k[X] k⟮X⟯)]
  · rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  · rw [IsScalarTower.algebraMap_eq k[X] k⟮X⟯ (AdjoinRoot g)]

instance : Algebra A F := algHomAF.toRingHom.toAlgebra

instance : FaithfulSMul A F := Algebra.IsAlgebraic.faithfulSMul_tower_top k[X] A F

lemma of_g_eq_algebraMap {p : k[X]} :
    (of g) (algebraMap k[X] k⟮X⟯ p) = algebraMap _ _ (of f p) := by
  simp [g, ← AdjoinRoot.algebraMap_eq, ← IsScalarTower.algebraMap_apply]

lemma algebraMap_A_F_apply (f : A) : algebraMap A F f = algHomAF f := rfl

@[simp]
lemma algebraMap_A_F_α : algebraMap A F α = β := by
  simp [algebraMap_A_F_apply, algHomAF, ← powerBasisA_gen]

lemma x'_eq_x : x' = algebraMap A F x := by
  rw [x', IsScalarTower.algebraMap_apply k[X] A, ← IsScalarTower.algebraMap_apply,
    ← AdjoinRoot.algebraMap_eq, x, ← IsScalarTower.algebraMap_apply]

instance : IsFractionRing A F where
  map_units c := by simp
  surj t := by
    obtain ⟨a, b, h⟩ := exists_linearComb_F t
    obtain ⟨p, q, rfl⟩ := IsLocalization.exists_mk'_eq (nonZeroDivisors k[X]) a
    obtain ⟨r, s, rfl⟩ := IsLocalization.exists_mk'_eq (nonZeroDivisors k[X]) b
    by_cases hq0 : (of f) ↑q = 0
    · by_cases hs0 : (of f) ↑s = 0
      · use ⟨0, ⟨1, by simp⟩⟩
        simp [h, of_g_eq_algebraMap, hq0, hs0]
      · use ⟨r * α, ⟨s, by simp [hs0]⟩⟩
        simp only [h, IsFractionRing.mk'_eq_div, map_div₀, of_g_eq_algebraMap, hq0, map_zero,
          div_zero, zero_add, mul_comm _ (algebraMap A F (of f s)), ← mul_assoc, map_mul,
          algebraMap_A_F_α, mul_eq_mul_right_iff]
        exact Or.inl <| mul_div_cancel₀ (algebraMap A F (of f r)) (by simp [hs0])
    · by_cases hs0 : (of f) ↑s = 0
      · use ⟨p, ⟨q, by simp [hq0]⟩⟩
        simp [h, of_g_eq_algebraMap, hq0, hs0]
      · use ⟨p * s + r * q * α, ⟨q * s, by simp [hq0, hs0]⟩⟩
        simp only [h, IsFractionRing.mk'_eq_div, map_div₀, of_g_eq_algebraMap, map_mul, map_add,
          algebraMap_A_F_α, add_mul]
        congr 1
        · rw [div_mul_eq_mul_div₀, mul_div_assoc]
          simp [hq0]
        · simp only [mul_comm _ (algebraMap A F (of f q) * algebraMap A F (of f s)), ← mul_assoc,
            mul_eq_mul_right_iff]
          left
          field_simp
          rw [mul_div_right_comm]
          simp [hs0]
  exists_of_eq {a b} h := by
    use 1
    simp [(FaithfulSMul.algebraMap_injective A F).eq_iff.mp h]

instance : IsScalarTower k A F where
  smul_assoc c a f := by
    rw [algebra_compatible_smul k[X] c a, smul_assoc, ← algebra_compatible_smul]

end Algebra

section Galois

private def σF' : F →ₐ[k⟮X⟯] F := AdjoinRoot.liftAlgHom g (ofAlgHom k⟮X⟯ g) (β + 1) β_add_one_root

private lemma σF'_β : σF' β = β + 1 := by simp [σF']

private lemma σF'_square : σF'.comp σF' = AlgHom.id k⟮X⟯ F:= by
  ext
  simp [σF'_β, add_assoc, one_add_one_eq_two, CharTwo.two_eq_zero]

/-- The `k⟮X⟯`-algebra automorphism of `F` sending `β` to `β + 1`. -/
abbrev σF : Gal(F/k⟮X⟯) where
  __          := AdjoinRoot.liftAlgHom g (ofAlgHom k⟮X⟯ g) (β + 1) β_add_one_root
  invFun      := AdjoinRoot.liftAlgHom g (ofAlgHom k⟮X⟯ g) (β + 1) β_add_one_root
  left_inv x  := AlgHom.ext_iff.mp σF'_square x
  right_inv x := AlgHom.ext_iff.mp σF'_square x

@[simp]
lemma σF_β : σF β = β + 1 := by simp

lemma g_aroots : g.aroots F = {β, β + 1} := by
  refine Eq.symm (Multiset.eq_of_le_of_card_le ?_ ?_)
  · refine (Multiset.le_iff_subset (by simp)).mpr ?_
    intro x hx
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
    rcases hx with hx | hx
    · simp only [hx, mem_aroots]
      exact ⟨g_ne_zero, by rw [aeval_def, AdjoinRoot.algebraMap_eq,  AdjoinRoot.eval₂_root]⟩
    · simp only [hx, mem_aroots]
      exact ⟨g_ne_zero, by
        rw [aeval_def, AdjoinRoot.algebraMap_eq, ← toRingHom_ofAlgHom (S := k⟮X⟯), β_add_one_root]⟩
  · simp only [Multiset.insert_eq_cons, Multiset.card_cons, Multiset.card_singleton, Nat.reduceAdd]
    conv_rhs => rw [← natDegree_g_eq_two]
    exact g.card_roots_map_le_natDegree

lemma g_rootSet : g.rootSet F = {β, β + 1} := by
  apply Eq.symm (Set.eq_of_subset_of_ncard_le ?_ ?_)
  · intro x hx
    rcases hx with hx | hx
    · simp only [hx, mem_rootSet]
      exact ⟨g_ne_zero, by rw [aeval_def, AdjoinRoot.algebraMap_eq,  AdjoinRoot.eval₂_root]⟩
    · rw [hx, mem_rootSet]
      exact ⟨g_ne_zero, by
        rw [aeval_def, AdjoinRoot.algebraMap_eq, ← toRingHom_ofAlgHom (S := k⟮X⟯), β_add_one_root]⟩
  · simp only [Set.mem_singleton_iff, left_eq_add, one_ne_zero, not_false_eq_true,
      Set.finite_singleton, Set.ncard_insert_of_notMem, Set.ncard_singleton, Nat.reduceAdd]
    simp only [rootSet_def, Set.ncard_coe_finset]
    conv_rhs => rw [← natDegree_g_eq_two]
    exact le_trans (Multiset.toFinset_card_le _) g.card_roots_map_le_natDegree

lemma σ_β_eq (σ : Gal(F/k⟮X⟯)) : σ β = β ∨ σ β = β + 1 := by
  have hmem : σ β ∈ g.rootSet F := by
    set poly := x ^ 3 + x + 1
    have hg : g = Polynomial.X ^ 2 + Polynomial.X +
    (Polynomial.map (algebraMap k[X] k⟮X⟯) (Polynomial.C poly)) := by simp [poly]
    have hgβ : aeval β g = 0 := by rw [aeval_def]; apply AdjoinRoot.eval₂_root g
    have heq : σ ((of g) (algebraMap k[X] k⟮X⟯ poly)) = (of g) (algebraMap k[X] k⟮X⟯ poly) := by
      simp [← AdjoinRoot.algebraMap_eq]
    simp only [mem_rootSet]
    use g_ne_zero
    simp only [hg, map_C, map_add, map_pow, aeval_X, aeval_C, AdjoinRoot.algebraMap_eq] at hgβ ⊢
    rwa [← map_pow, ← map_add, ← heq, ← map_add, map_eq_zero]
  rw [g_rootSet] at hmem
  tauto

open Classical in
lemma gal_F_eq : Finset.univ (α := Gal(F/k⟮X⟯)) = {AlgEquiv.id k⟮X⟯ F, σF} := by
  ext σ
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  rcases σ_β_eq σ with hσ | hσ
  · left
    apply AlgEquiv.coe_toAlgHom_injective; ext; simp [hσ]
  · right
    apply AlgEquiv.coe_toAlgHom_injective; ext; simp [hσ]

lemma id_ne_σF : AlgEquiv.id k⟮X⟯ F ≠ σF := by
  simp only [ne_eq, AlgEquiv.ext_iff, AlgEquiv.id_apply, AlgHom.toRingHom_eq_coe,
    AlgHom.id_toRingHom, RingHom.toMonoidHom_eq_coe, RingHom.coe_monoidHom_id, OneHom.toFun_eq_coe,
    MonoidHom.toOneHom_coe, MonoidHom.id_apply, not_forall]
  exact ⟨β, by simp [σF_β]⟩

lemma gal_F_card : Fintype.card Gal(F/k⟮X⟯) = 2 := by
  classical
  simp [Fintype.card, gal_F_eq, Finset.card_pair_eq_two_iff.mpr id_ne_σF]

lemma trace_eq (a b : k⟮X⟯) : Algebra.trace k⟮X⟯ F (a + b * β) = b := by
  classical
  obtain ⟨σ, hσ⟩ := exists_zpow_surjective Gal(F/k⟮X⟯)
  rw [← (FaithfulSMul.algebraMap_injective k⟮X⟯ F).eq_iff, trace_eq_sum_automorphisms,
    Finset.sum_congr gal_F_eq (fun _ _ ↦ by rfl), Finset.sum_insert (by simp [id_ne_σF])]
  simp only [← AdjoinRoot.algebraMap_eq, map_add, AlgEquiv.commutes, map_mul, AlgEquiv.id_apply,
    AlgHom.toRingHom_eq_coe, AlgHom.id_toRingHom, RingHom.toMonoidHom_eq_coe,
    RingHom.coe_monoidHom_id, OneHom.toFun_eq_coe, MonoidHom.toOneHom_coe, MonoidHom.id_apply,
    Finset.sum_singleton, σF_β]
  ring_nf
  simp [CharTwo.two_eq_zero]

private lemma norm_eq' (a b : k⟮X⟯) :
    Algebra.norm k⟮X⟯ (a + b * β) = (algebraMap k⟮X⟯ F a + algebraMap k⟮X⟯ F b * β) *
      (algebraMap k⟮X⟯ F a + algebraMap k⟮X⟯ F b * (β + 1)) := by
  classical
  obtain ⟨σ, hσ⟩ := exists_zpow_surjective Gal(F/k⟮X⟯)
  rw [← AdjoinRoot.algebraMap_eq, Algebra.norm_eq_prod_automorphisms,
    Finset.prod_congr gal_F_eq (fun _ _ ↦ by rfl), Finset.prod_insert (by simp [id_ne_σF])]
  conv_lhs => simp [← AdjoinRoot.algebraMap_eq, map_add, AlgEquiv.commutes, map_mul,
    AlgEquiv.id_apply, AlgHom.toRingHom_eq_coe, AlgHom.id_toRingHom, RingHom.toMonoidHom_eq_coe,
    RingHom.coe_monoidHom_id, OneHom.toFun_eq_coe, MonoidHom.toOneHom_coe, MonoidHom.id_apply,
    Finset.prod_singleton, σF_β]

lemma norm_eq (a b : k⟮X⟯) :
    Algebra.norm k⟮X⟯ (a + b * β) = a ^ 2 + a * b + b ^ 2 * (x ^ 3 + x + 1) := by
  classical
  obtain ⟨σ, hσ⟩ := exists_zpow_surjective Gal(F/k⟮X⟯)
  rw [← (FaithfulSMul.algebraMap_injective k⟮X⟯ F).eq_iff, Algebra.norm_eq_prod_automorphisms,
    Finset.prod_congr gal_F_eq (fun _ _ ↦ by rfl), Finset.prod_insert (by simp [id_ne_σF])]
  conv_lhs => simp [← AdjoinRoot.algebraMap_eq, map_add, AlgEquiv.commutes, map_mul,
    AlgEquiv.id_apply, AlgHom.toRingHom_eq_coe, AlgHom.id_toRingHom, RingHom.toMonoidHom_eq_coe,
    RingHom.coe_monoidHom_id, OneHom.toFun_eq_coe, MonoidHom.toOneHom_coe, MonoidHom.id_apply,
    Finset.prod_singleton, σF_β]
  have : algebraMap k⟮X⟯ F (a ^ 2 + a * b + b ^ 2 * (x ^ 3 + x + 1)) =
      algebraMap k⟮X⟯ F (a ^ 2) + algebraMap k⟮X⟯ F (a * b) + algebraMap k⟮X⟯ F (b ^ 2) *
        (x' ^ 3 + x' + 1) := by
    simp [x'_eq]
  rw [this, ← β_root]
  ring_nf
  simp only [AdjoinRoot.algebraMap_eq, CharTwo.two_eq_zero, mul_zero, add_zero, map_pow, map_mul]
  ring

end Galois

section IntegralClosure

instance : IsIntegralClosure A k[X] F where
  algebraMap_injective := FaithfulSMul.algebraMap_injective A F
  isIntegral_iff {t} := by
    refine ⟨fun ht ↦ ?_, fun ⟨a, ha⟩ ↦ ?_⟩
    · obtain ⟨a, b, rfl⟩ := exists_linearComb_F t
      have hb : IsIntegral k[X] b := by
        rw [← trace_eq a b]
        exact Algebra.isIntegral_trace ht
      have ha : IsIntegral k[X] a := by
        have : IsIntegral k[X] (a ^ 2 + a * b + b ^ 2 * (x ^ 3 + x + 1)) := by
          rw [← norm_eq a b]; exact Algebra.isIntegral_norm _ ht
        have : IsIntegral k[X] (a ^ 2 + a * b) := by
          have heq : a ^ 2 + a * b = (a ^ 2 + a * b + b ^ 2 * (x ^ 3 + x + 1)) -
            (b * b * (x ^ 3 + x + 1 : k[X])) := by simp; ring
          rw [heq]
          apply this.sub ((hb.mul hb).mul ?_)
          simp only [x, coePolynomial_eq_algebraMap, isIntegral_algebraMap]
        simp only [IsIntegrallyClosed.isIntegral_iff] at this hb ⊢
        obtain ⟨pb, rfl⟩ := hb
        obtain ⟨p, hp⟩ := this
        rw [← num_div_denom a] at hp
        have hdvd : a.denom ∣ a.num ^ 2 := by
          field_simp at hp
          rw [eq_div_iff_mul_eq (by simp [a.denom_ne_zero]), pow_two, ← mul_assoc,
            mul_add, mul_comm _ (algebraMap k[X] k⟮X⟯ pb), ← mul_assoc, eq_comm,
            ← eq_sub_iff_add_eq, ← sub_mul, ← pow_two] at hp
          rw [dvd_iff_exists_eq_mul_left]
          use (p *  a.denom - a.num * pb)
          simp [← (FaithfulSMul.algebraMap_injective k[X] k⟮X⟯).eq_iff, hp]
        have hd1 : a.denom = 1 := by
          have := a.isCoprime_num_denom
          rw [← IsCoprime.pow_left_iff zero_lt_two] at this
          have h := this.symm.isUnit_of_dvd hdvd
          simp [Polynomial.isUnit_iff] at h
          exact h.symm
        use a.num
        nth_rw 2 [← num_div_denom a]
        simp [hd1]
      obtain ⟨pa, hpa⟩ : ∃ (pa : k[X]), algebraMap _ _ pa = a :=
        IsIntegrallyClosed.algebraMap_eq_of_integral ha
      obtain ⟨pb, hpb⟩ : ∃ (pb : k[X]), algebraMap _ _ pb = b :=
        IsIntegrallyClosed.algebraMap_eq_of_integral hb
      use pa + pb * α
      simp [← of_g_eq_algebraMap, hpa, hpb]
    · rw [← ha, isIntegral_algebraMap_iff]
      exact Algebra.IsIntegral.isIntegral a

instance : IsDedekindDomain A := IsIntegralClosure.isDedekindDomain k[X] k⟮X⟯ F A

end IntegralClosure

section Infinity

/-! # Valuation at infinity
In this section we construct the unique normalized valuation `v` on `F` whose restriction
to `k⟮X⟯` is equivalent to the valuation at infinity.

For `f : F`, `v f` is defined as the valuation at infinity of the `k⟮X⟯`-algebra norm of `f`.
The difficulty in showing that `v` is a valuation resides in showing that it is
nonarchimedean; we do that by endowing `k⟮X⟯` with the `NormedField` instance induced by
the valuation at infinity and showing that (up to injecting `ℤᵐ⁰` into `ℝ≥0`), `v` is equal
to the square of the spectral norm on `F` (and therefore nonarchimedean). -/

open WithZero WithZeroMulInt

variable [DecidableEq k⟮X⟯]

attribute [-instance] valuedRatFunc

instance : Valued k⟮X⟯ ℤᵐ⁰ := Valued.mk' (inftyValuation k)

instance : (Valued.v (R := k⟮X⟯) (Γ₀ := ℤᵐ⁰)).IsRankOneDiscrete :=
  IsRankOneDiscrete.mk' (inftyValuation k)

instance : (Valued.v (R := k⟮X⟯) (Γ₀ := ℤᵐ⁰)).RankOne :=
  IsRankOneDiscrete.rankOne _ one_lt_two

instance : NormedField k⟮X⟯ := Valued.toNormedField k⟮X⟯ ℤᵐ⁰

lemma map_β {n : AlgebraNorm k⟮X⟯ F} (hpm : IsPowMul n)
    (hext : ∀ (x : k⟮X⟯), n (algebraMap k⟮X⟯ F x) = ‖x‖) (hnonarch : IsNonarchimedean n) :
    n β = sqrt (toNNReal two_ne_zero (exp 3)) := by
  have h3 : n (x' ^ 3 + x' + 1) = ↑(toNNReal two_ne_zero (exp 3)) := by
    have h3 : inftyValuation k (RatFunc.X ^ 3 + RatFunc.X + 1) = exp 3 := by
      simp [map_add_eq_of_lt_left]
    simp only [x'_eq, ← map_pow, ← map_add, ← map_one (algebraMap k⟮X⟯ F), hext,
      Valued.toNormedField.norm_def]
    simp only [IsRankOneDiscrete.rankOne_hom_eq,
      MonoidWithZeroHom.coe_comp, MonoidWithZeroHom.coe_ofClass, Function.comp_apply,
      IsRankOneDiscrete.valueGroup₀_equiv_withZeroMulInt_apply, NNReal.coe_inj]
    congr 1
    rw [← h3, ← normalized_eq_self (v := inftyValuation k) ⟨X⁻¹, by simp⟩]
    rfl
  rw [← pow_left_inj₀ (n := 2) (by simp) (by simp) (by simp)]
  simp only [Real.coe_sqrt, zero_le_coe, Real.sq_sqrt]
  calc n β ^ 2
    _ = n (β ^ 2 + β) := by
      rw [eq_comm, hnonarch.add_eq_left_of_lt (by simp), hpm _ one_le_two]
      rw [hpm _ one_le_two]
      refine lt_self_pow₀ ?_ one_lt_two
      by_contra! h1
      rw [← β_root] at h3
      have : n (β ^ 2 + β) ≤ 1 := by
        apply le_trans (hnonarch _ _)
        simp [hpm _ one_le_two, h1, abs_eq_self.mpr (apply_nonneg n β)]
      rw [h3, ← NNReal.coe_one, ← map_one (toNNReal two_ne_zero), NNReal.coe_le_coe] at this
      simp [(toNNReal_strictMono one_lt_two).le_iff_le, ← exp_zero] at this
    _ = n (x' ^ 3 + x' + 1) := by rw [β_root]
    _ = ↑(toNNReal two_ne_zero (exp 3)) := h3

lemma one_lt_map_β {n : AlgebraNorm k⟮X⟯ F} (hpm : IsPowMul n)
    (hext : ∀ (x : k⟮X⟯), n (algebraMap k⟮X⟯ F x) = ‖x‖) (hnonarch : IsNonarchimedean n) :
    1 < n β := by
  rw [map_β hpm hext hnonarch, ← NNReal.coe_one, NNReal.coe_lt_coe,
    ← pow_lt_pow_iff_left₀ zero_le_one zero_le two_ne_zero, one_pow, sq_sqrt,
    ← map_one (toNNReal two_ne_zero), (toNNReal_strictMono one_lt_two).lt_iff_lt]
  simp

lemma map_ne {a b : k⟮X⟯} (hb : b ≠ 0) {n : AlgebraNorm k⟮X⟯ F}
    (hpm : IsPowMul n) (hext : ∀ (x : k⟮X⟯), n (algebraMap k⟮X⟯ F x) = ‖x‖)
    (hnonarch : IsNonarchimedean n) : n a ≠ n (b * β) := by
  simp only [← AdjoinRoot.algebraMap_eq, hext, ← Algebra.smul_def, map_smul_eq_mul,
    map_β hpm hext hnonarch]
  rw [ne_eq, mul_comm, ← div_eq_iff (by simp [hb]), ← norm_div]
  simp only [Valued.toNormedField.norm_def, IsRankOneDiscrete.rankOne_hom_eq,
    MonoidWithZeroHom.coe_comp, MonoidWithZeroHom.coe_ofClass, Function.comp_apply,
    NNReal.coe_inj]
  rw [← pow_left_inj₀ (by simp) (by simp) two_ne_zero, ← map_pow, sq_sqrt,
    (toNNReal_strictMono one_lt_two).injective.eq_iff]
  by_contra h
  have := congr_arg log h
  grind [log_pow, log_exp]

lemma map_σF {f : F} {n : AlgebraNorm k⟮X⟯ F} (hpm : IsPowMul n)
    (hext : ∀ (x : k⟮X⟯), n (algebraMap k⟮X⟯ F x) = ‖x‖) (hnonarch : IsNonarchimedean n)
    {σ : Gal(F/k⟮X⟯)} : n (σ f) = n f := by
  obtain ⟨a, b, hab⟩ := exists_linearComb_F f
  have heq : σF f = f + b := by simp [hab, mul_add, add_assoc]
  have hσ : σ = AlgEquiv.id k⟮X⟯ F ∨ σ = σF := by simpa [gal_F_eq] using Finset.mem_univ σ
  rcases hσ with hσ | hσ
  · simp [hσ]
  by_cases hb0 : b = 0
  · simp [hσ, heq, hb0]
  have hmul : ‖b‖ < ‖b‖ * n β := by
    rw [map_β hpm hext hnonarch]
    nth_rw 1 [← mul_one ‖b‖]
    apply mul_lt_mul_of_le_of_lt_of_nonneg_of_pos (by simp) ?_ (by simp) ?_
    · rw [ NNReal.one_lt_coe, ← pow_lt_pow_iff_left₀ (by simp) (by simp) two_ne_zero, sq_sqrt,
       one_pow]
      simp [← map_one (toNNReal two_ne_zero), ← exp_zero,
        (toNNReal_strictMono one_lt_two).lt_iff_lt]
    · by_contra hb
      exact not_lt.mpr (norm_nonneg a) (by simp_all)
  simp only [hσ, heq]
  rw [hnonarch.add_eq_left_of_lt (by simp)]
  by_cases hlt : n a < n (b * β)
  · rw [hab, hnonarch.add_eq_right_of_lt (by simp) hlt]
    simp [← AdjoinRoot.algebraMap_eq, hext, ← Algebra.smul_def, map_smul_eq_mul, hmul]
  · have hlt : n ((of g) b * β) < n ((of g) a) :=
      lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm (map_ne hb0 hpm hext hnonarch))
    rw [hab, hnonarch.add_eq_left_of_lt (by simp) hlt]
    apply lt_of_le_of_lt _ hlt
    simp [← AdjoinRoot.algebraMap_eq, ← Algebra.smul_def, map_smul_eq_mul, hext, (le_of_lt hmul)]

lemma map_norm {f : F} {n : AlgebraNorm k⟮X⟯ F} (hpm : IsPowMul n)
    (hext : ∀ (x : k⟮X⟯), n (algebraMap k⟮X⟯ F x) = ‖x‖) (hnonarch : IsNonarchimedean n) :
    (∏ (σ : Gal(F/k⟮X⟯)), n (σ f)) = n (∏ (σ : Gal(F/k⟮X⟯)), σ f) := by
  classical
  simp only [gal_F_eq, Finset.prod_pair id_ne_σF]
  have hle := map_mul_le_mul n f (σF f)
  obtain ⟨a, b, hab⟩ := exists_linearComb_F f
  by_cases hb0 : b = 0
  · simp [hab, hb0, ← pow_two, hpm _ one_le_two]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.toMonoidHom_eq_coe, OneHom.toFun_eq_coe,
    MonoidHom.toOneHom_coe, AlgEquiv.id_apply, AlgHom.id_toRingHom, RingHom.coe_monoidHom_id,
    MonoidHom.id_apply, map_σF hpm hext hnonarch] at hle ⊢
  have heq : f * σF f = f ^ 2 + b * f := by simp [hab]; ring
  rw [heq, eq_comm]
  by_cases hnab : n a < n (of g b * β)
  · have hf : n f = n (of g b * β)  := by rw [hab, hnonarch.add_eq_right_of_lt (by simp) hnab]
    rw [hf, ← pow_two, ← hpm _ one_le_two, hnonarch.add_eq_left_of_lt (by simp)]
    · simp [hpm _ one_le_two, hf]
    · simp only [← AdjoinRoot.algebraMap_eq, ← Algebra.smul_def, map_smul_eq_mul, hf,
        hpm _ one_le_two, mul_pow]
      simp only [← mul_assoc, pow_two]
      nth_rw 1 [← mul_one (‖b‖ * ‖b‖ * n β)]
      apply mul_lt_mul_of_le_of_lt_of_nonneg_of_pos (by simp) ?_ (by simp) ?_
      · simp [one_lt_map_β hpm hext hnonarch]
      · exact mul_pos (by simp [hb0]) (lt_trans zero_lt_one (one_lt_map_β hpm hext hnonarch))
  · have : n f = n a := by
      rw [hab, hnonarch.add_eq_left_of_lt (by simp)]
      exact lt_of_le_of_ne (not_lt.mp hnab) (Ne.symm (map_ne hb0 hpm hext hnonarch))
    rw [← pow_two, ← hpm _ one_le_two, hnonarch.add_eq_left_of_lt (by simp)]
    simp only [← AdjoinRoot.algebraMap_eq, ← Algebra.smul_def, map_smul_eq_mul]
    rw [hpm _ one_le_two, pow_two]
    have hf0 : f ≠ 0 := by
      have h0 : (0 : F) = (0 : k⟮X⟯) + (0 : k⟮X⟯) * β := by simp
      by_contra hf
      rw [hab, h0, F.ext_iff] at hf
      tauto
    apply mul_lt_mul_of_lt_of_le_of_nonneg_of_pos _ le_rfl (norm_nonneg _)
      (map_pos_of_ne_zero n hf0)
    rw [this]
    apply lt_of_lt_of_le _ (not_lt.mp hnab)
    simp only [← AdjoinRoot.algebraMap_eq, ← Algebra.smul_def, map_smul_eq_mul]
    nth_rw 1 [← mul_one ‖b‖]
    exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos (by simp) (one_lt_map_β hpm hext hnonarch)
      (by simp) (by simp [hb0])

/-- The `ℝ≥0`-valued absolute value on `F` sending `f : F` to
`WithZeroMulInt.toNNReal two_ne_zero (inftyValuation k (Algebra.norm k⟮X⟯ f))`.
Note that the choice of two as the base for the exponent is irrelevant; any real number greater
than one could be used. -/
def abs (f : F) : ℝ≥0 := toNNReal two_ne_zero (inftyValuation k (Algebra.norm k⟮X⟯ f))

lemma abs_eq_sq_spectralNorm (f : F) : abs f = (spectralNorm k⟮X⟯ F f) ^ 2 := by
  have hfin : FiniteDimensional k⟮X⟯ F := inferInstance
  have hnonarch: IsNonarchimedean (norm (E := k⟮X⟯)) := IsUltrametricDist.isNonarchimedean_norm
  obtain ⟨g, hgpm, hgext, hgnonarch⟩ :=
    exists_nonarchimedean_pow_mul_seminorm_of_finiteDimensional hfin hnonarch
  rw [spectralNorm_eq_iSup_of_finiteDimensional_normal k⟮X⟯ F hgpm hgnonarch hgext]
  simp only [abs]
  have heq : (⨆ (σ : Gal(F/k⟮X⟯)), g (σ f)) ^ 2 = g (∏ (σ : Gal(F/k⟮X⟯)), (σ f)) := by
    simp [map_σF hgpm hgext hgnonarch, ← map_norm hgpm hgext hgnonarch, gal_F_card]
  rw [heq]
  rw [← Algebra.norm_eq_prod_automorphisms, hgext]
  simp only [Valued.toNormedField.norm_def, IsRankOneDiscrete.rankOne_hom_eq,
    MonoidWithZeroHom.coe_comp, MonoidWithZeroHom.coe_ofClass, Function.comp_apply,
    IsRankOneDiscrete.valueGroup₀_equiv_withZeroMulInt_apply, NNReal.coe_inj]
  congr 1
  rw [← normalized_eq_self (v := inftyValuation k) ⟨X⁻¹, by simp⟩]
  rfl -- TODO: Missing API?

/-- The valuation at infinity on `F`, that is, the unique normalized valuation on `F`
whose restriction to `k⟮X⟯` is equivalent to the valuation at infinity.
Given `f : F`, we have `v f = inftyValuation k (Algebra.norm k⟮X⟯ f)`. -/
abbrev v : Valuation F ℤᵐ⁰ where
  toFun f   := inftyValuation k (Algebra.norm k⟮X⟯ f)
  map_zero' := by simp
  map_one'  := by simp
  map_mul'  := by simp
  map_add_le_max' f g := by
    have : abs (f + g) ≤ max (abs f) (abs g) := by
      simp only [le_max_iff, ← NNReal.coe_le_coe, abs_eq_sq_spectralNorm]
      rw [pow_le_pow_iff_left₀ (spectralNorm_nonneg (f + g)) (spectralNorm_nonneg f) two_ne_zero,
        pow_le_pow_iff_left₀ (spectralNorm_nonneg (f + g)) (spectralNorm_nonneg g) two_ne_zero,
        ← le_max_iff]
      apply isNonarchimedean_spectralNorm
    simpa [abs, (toNNReal_strictMono one_lt_two).le_iff_le] using this

lemma v_algebraMap_le_one_iff (x : k⟮X⟯) :
    v (algebraMap _ _ x) ≤ 1 ↔ inftyValuation k x ≤ 1 := by
  simp only [v, Valuation.coe_mk, MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk]
  rw [Algebra.norm_algebraMap, map_pow, pow_le_one_iff (by simp [finrank_F])]

lemma v_x' : v x' = exp 2 := by
  have hX : algebraMap k[X] F X = algebraMap k⟮X⟯ F X := by
    rw [IsScalarTower.algebraMap_apply _ k⟮X⟯, algebraMap_X]
  simp only [v, x', hX, Valuation.coe_mk, MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk,
    Algebra.norm_algebraMap, map_pow, inftyValuation.X, ← exp_nsmul, Int.nsmul_eq_mul, mul_one,
    ← Nat.cast_two (R := ℤ), Algebra.IsQuadraticExtension.finrank_eq_two k⟮X⟯ F]

lemma one_lt_v_x' : 1 < v x' := by simp [v_x', ← exp_zero]

lemma v_β : v β = exp 3 := by
  have : v β ^ 2 = v x' ^ 3 := valuation_β (by simp [v_x', ← exp_zero])
  have hexp : exp (6 : ℤ) = exp 3 ^ 2 := by simp
  simp only [v_x', ← exp_nsmul,
    Int.nsmul_eq_mul, Nat.cast_ofNat, Int.reduceMul] at this
  rwa [hexp,  pow_left_inj two_ne_zero] at this

end Infinity

section CoeffRing

variable [LinearOrderedCommGroupWithZero Γ]

lemma one_lt_x'_iff {w : Valuation F Γ} :
    1 < w x' ↔ 1 < w.comap (algebraMap k⟮X⟯ F) X := by
  simp [x'_eq]

lemma x'_le_one_iff {w : Valuation F Γ} :
    w x' ≤ 1 ↔ w.comap (algebraMap k⟮X⟯ F) X ≤ 1 := by
  simp [x'_eq]

lemma one_lt_w_β {w : Valuation F Γ} (h : 1 < w x') :
    1 < w β := by
  have : 1 < w β ^ 2 := by rwa [valuation_β h, one_lt_pow_iff_of_nonneg zero_le three_ne_zero]
  rwa [one_lt_pow_iff_of_nonneg zero_le two_ne_zero] at this

lemma w_σ_β {w : Valuation F Γ} (h : 1 < w x') (σ : Gal(F/k⟮X⟯)) :
    w (σ β) = w β := by
  rcases σ_β_eq σ with hσ | hσ
  · simp [hσ]
  · have h1 : w (x' ^ 3 + x' + 1) = w β * w (σ β) := by
      rw [← map_mul, hσ, ← β_root]
      ring_nf
    have h2 : w (x' ^ 3 + x' + 1) = w β ^ 2 := by
      have hlt : w β < w (β ^ 2) := by
        rw [map_pow]
        exact lt_self_pow₀ (one_lt_w_β h) one_lt_two
      rw [← β_root, w.map_add_eq_of_lt_left hlt, map_pow]
    rw [h1, pow_two] at h2
    aesop

open WithZero in
lemma isEquiv_v_iff [DecidableEq k⟮X⟯] {w : Valuation F Γ} :
    w.IsEquiv v ↔ 1 < w x' := by
  refine ⟨fun h ↦ by simp [h.one_lt_iff_one_lt, v_x', ← exp_zero], fun h ↦ ?_⟩
  · rw [Valuation.isEquiv_iff_val_le_one]
    intro f
    obtain ⟨r, s, rfl⟩ := exists_linearComb_F f
    have hequiv : (w.comap (algebraMap k⟮X⟯ F)).IsEquiv (inftyValuation k) :=
      valuation_isEquiv_inftyValuation_of_one_lt_valuation_X h
    have : w ((of g) r + (of g) s * β) ≤ 1 ↔
        w (algebraMap _ _ ((Algebra.norm k⟮X⟯) ((of g) r + (of g) s * β))) ≤ 1 := by
      have : w (∏ (σ : Gal(F/k⟮X⟯)), σ ((of g) r + (of g) s * β)) =
           w ((of g) r + (of g) s * β) ^ 2 := by
        calc _
          _ = ∏ (σ : Gal(F/k⟮X⟯)), w (σ (of g r) + σ (of g s) * σ β) := by simp
          _ = ∏ (σ : Gal(F/k⟮X⟯)), w (of g r + of g s * β) := by
            apply Finset.prod_congr rfl
            intro σ _
            have hσ : w (σ β) = w β := w_σ_β h σ
            simp only [← AdjoinRoot.algebraMap_eq, AlgEquiv.commutes]
            by_cases hlt : w (algebraMap _ _ r) < w (algebraMap _ _ s * σ β)
            · rw [w.map_add_eq_of_lt_right hlt, eq_comm, w.map_add_eq_of_lt_right
                (by simpa [map_mul, hσ] using hlt), map_mul _ _ (σ _), hσ, map_mul]
            · simp only [AdjoinRoot.algebraMap_eq, map_mul, not_lt] at hlt
              rcases le_iff_eq_or_lt.mp hlt with heq | hlt
              · by_cases hs0 : s = 0
                · have hr0 : w ((of g) r) = 0 := by simpa [hs0] using heq.symm
                  simp [hr0, hs0]
                rw [hσ] at heq
                have heq' : w ((of g) s) ^ 2 * w β ^ 2 = w ((of g) r) ^ 2 := by
                  simp [← mul_pow, heq]
                rw [valuation_β h] at heq'
                rw [mul_comm _ ((w x') ^ 3), ← eq_div_iff_mul_eq (by simp [hs0])] at heq'
                · exfalso
                  rw [← w.map_pow _ 2, ← w.map_pow _ 2, ← w.map_pow _ 3, ← w.map_div] at heq'
                  simp only [x'_eq, ← map_pow, ← map_div₀, ← w.comap_apply,
                    ← AdjoinRoot.algebraMap_eq] at heq'
                  rw [hequiv.eq_iff] at heq'
                  simp only [map_pow, inftyValuation.X, ← exp_nsmul, Int.nsmul_eq_mul,
                    Nat.cast_ofNat, mul_one, ← div_pow] at heq'
                  have : (3 : ℤ) = 2 * log (inftyValuation k (r / s)) := by
                    rw [← log_exp 3, heq']
                    simp
                  omega
              · rw [w.map_add_eq_of_lt_left (by simp [hlt]),
                  w.map_add_eq_of_lt_left (by simp [← hσ, hlt])]
          _ = w ((of g) r + (of g) s * β) ^ 2 := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_eq_nat_card,
              IsGaloisGroup.card_eq_finrank _ k⟮X⟯ F,
              Algebra.IsQuadraticExtension.finrank_eq_two k⟮X⟯ F]
      rw [Algebra.norm_eq_prod_automorphisms, this, pow_le_one_iff two_ne_zero]
    simp only [v, Valuation.coe_mk, MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk, this]
    rw [← Valuation.comap_apply, Valuation.isEquiv_iff_val_le_one.mp hequiv]

open IsDedekindDomain HeightOneSpectrum MonoidWithZeroHom

theorem valuation_le_one_of_valuation_X_le_one (v : Valuation k⟮X⟯ Γ) [hv : v.IsTrivialOn k]
    (hle : v X ≤ 1) (p : k[X]) : v p ≤ 1 := by
  rw [as_sum_range p, coePolynomial, map_sum]
  apply map_sum_le v
  intro i
  by_cases h0 : p.coeff i = 0
  · simp_all
  · rw [← coePolynomial]
    simp_all [pow_le_one', ← algebraMap_eq_C, hv.eq_one _ h0]

lemma valuation_le_one_of_valuation_x'_le_one {w : Valuation F Γ} [hw : w.IsTrivialOn k]
    (hx : w x' ≤ 1) (p : k[X]) : w (of g p) ≤ 1 := by
  simp only [x'] at hx
  simp only [← AdjoinRoot.algebraMap_eq, coePolynomial_eq_algebraMap,
    ← IsScalarTower.algebraMap_apply]
  rw [as_sum_range p, map_sum]
  apply map_sum_le w
  intro i
  by_cases h0 : p.coeff i = 0
  · simp_all
  · simp_all [-Polynomial.algebraMap_apply, ← C_mul_X_pow_eq_monomial, ← Polynomial.algebraMap_eq,
       ← IsScalarTower.algebraMap_apply, hw.eq_one _ h0, pow_le_one']

lemma valuation_β_le_one_of_valuation_x'_le_one {w : Valuation F Γ} (hx : w x' ≤ 1) : w β ≤ 1 := by
  by_contra! h
  have hge : 1 < w (β ^ 2 + β) := by
    have h2 : w β < w (β ^ 2) := map_pow w β 2 ▸ lt_self_pow₀ h one_lt_two
    rw [w.map_add_eq_of_lt_left h2]
    exact h.trans h2
  have hle : w (β ^ 2 + β) ≤ 1 :=
    β_root ▸ map_add_le w (map_add_le w (map_pow w x' 3 ▸ Right.pow_le_one_of_le hx) hx) (by simp)
  grind

open ValuationSubring in
lemma not_isEquiv_v_iff_forall_mem_toValuationSubring [DecidableEq k⟮X⟯] (P : Place k F) :
    ¬ P.valuation.IsEquiv v ↔ ∀ (r : A), algebraMap A F r ∈ P.toValuationSubring := by
  simp only [isEquiv_v_iff, not_lt, ValuationSubring.valuation_le_one_iff,
    x'_eq_x]
  refine ⟨fun h ↦ ?_, fun h ↦ h _⟩
  intro a
  obtain ⟨p, q, rfl⟩ := exists_linearComb_A a
  have hpoly (p : k[X]) : of g p = algebraMap A F (of f p) := by
    simp only [← AdjoinRoot.algebraMap_eq, coePolynomial_eq_algebraMap,
      ← IsScalarTower.algebraMap_apply]
  rw [← ValuationSubring.valuation_le_one_iff] at h ⊢
  simp only [map_add, map_mul, algebraMap_A_F_α]
  apply le_trans (ValuationClass.map_add_le_max _ _ _)
  simp only [map_mul, sup_le_iff, ValuationSubring.valuation_le_one_iff]
  simp only [← hpoly] at h ⊢
  exact ⟨mem_of_valuation_le_one _ _ (valuation_le_one_of_valuation_x'_le_one h _),
    mul_le_one' (valuation_le_one_of_valuation_x'_le_one h _)
      (valuation_β_le_one_of_valuation_x'_le_one h)⟩

open ValuationSubring in
lemma valuation_isEquiv_adic_of_valuation_x'_le_one {w : Valuation F Γ} [hw : w.IsRankOneDiscrete]
     [w.IsTrivialOn k] (hle : w x' ≤ 1) :
    ∃ (u : HeightOneSpectrum A), w.IsEquiv (u.valuation _) := by
  classical
  let P := Place.ofValuation k w
  have hw : w.IsEquiv P.valuation := by exact isEquiv_valuation_valuationSubring w
  have hP : ∀ (r : A), algebraMap A F r ∈ P.toValuationSubring := by
    rwa [← not_isEquiv_v_iff_forall_mem_toValuationSubring, isEquiv_v_iff, not_lt,
      ← hw.le_one_iff_le_one]
  use Place.equivHeightOneSpectrum k (R := A) (F := F) ⟨P, hP⟩
  apply hw.trans
  rw [Place.equivHeightOneSpectrum_apply, isEquiv_iff_valuationSubring,
    valuationSubring_valuation_comapMaximalIdeal, valuationSubring_valuation]

lemma adicValuation_not_isEquiv_infty_valuation [DecidableEq k⟮X⟯] (p : HeightOneSpectrum A) :
    ¬ (p.valuation F).IsEquiv v := by
  simp only [Valuation.isEquiv_iff_val_le_one]
  push Not
  refine ⟨x', .inl ⟨?_, one_lt_v_x'⟩⟩
  have : x' = algebraMap A F x := by
    simp [x', x, IsScalarTower.algebraMap_apply k[X] A]
  rw [this]
  exact p.valuation_le_one (K := F) _

theorem ostrowski_F [DecidableEq k⟮X⟯] {w : Valuation F Γ} [w.IsRankOneDiscrete] [w.IsTrivialOn k] :
    Xor (w.IsEquiv v)
    (∃! u : IsDedekindDomain.HeightOneSpectrum A,
      w.IsEquiv (IsDedekindDomain.HeightOneSpectrum.valuation F u)) := by
  rcases lt_or_ge 1 (w x') with hlt | hge
  /- Infinity case -/
  · have hv : w.IsEquiv v := isEquiv_v_iff.mpr hlt
    refine .inl ⟨hv, ?_⟩
    simp only [ExistsUnique, not_exists, not_and, not_forall]
    intro pw hw
    exact absurd (hw.symm.trans hv) (adicValuation_not_isEquiv_infty_valuation pw)
  /- Prime case -/
  · obtain ⟨pw, hw⟩ := valuation_isEquiv_adic_of_valuation_x'_le_one hge
    exact .inr ⟨⟨pw, hw, fun pw' hw' ↦ eq_of_valuation_isEquiv_valuation (hw'.symm.trans hw)⟩,
      fun hv ↦ absurd (hw.symm.trans hv) (adicValuation_not_isEquiv_infty_valuation pw)⟩

theorem valuation_isEquiv_adic_of_not_isEquiv_infty [DecidableEq k⟮X⟯] {w : Valuation F Γ}
    [w.IsRankOneDiscrete] [w.IsTrivialOn k] (hni : ¬w.IsEquiv v) :
    ∃! u : IsDedekindDomain.HeightOneSpectrum A,
      w.IsEquiv (IsDedekindDomain.HeightOneSpectrum.valuation F u) :=
  ostrowski_F.or.resolve_left hni

/-- The ring homomorphism from `A` to `coeffRing k v` induced by `algebraMap A F`. -/
def ARingHomCoeffRing [DecidableEq k⟮X⟯] : A →+* ↥(coeffRing k v) where
  toFun a      := ⟨algebraMap A F a, by
    obtain ⟨r, s, rfl⟩ := exists_linearComb_A a
    rw [mem_coeffRing_iff]
    intro w hw
    obtain ⟨P, hP, _⟩ := valuation_isEquiv_adic_of_not_isEquiv_infty hw
    simp only [map_add, map_mul, algebraMap_A_F_α, ← ValuationSubring.valuation_le_one_iff]
    rw [hP.le_one_iff_le_one]
    apply (P.valuation F).map_add_le (valuation_le_one P ((of f) r))
    rw [map_mul]
    apply mul_le_one' (valuation_le_one P ((of f) s))
    refine valuation_β_le_one_of_valuation_x'_le_one ?_
    have hP' : ¬ (valuation F P).IsEquiv v := fun h ↦ hw (hP.trans h)
    rw [isEquiv_v_iff] at hP'
    exact not_lt.mp hP'⟩
  map_one'     := by ext; simp
  map_mul' x y := by ext; simp
  map_zero'    := by ext; simp
  map_add' x y := by ext; simp

/-- If `s : k⟮X⟯` belongs to `coeffRing k v`, then it is a polynomial. -/
lemma eq_num_of_mem_coeffRing' [DecidableEq k⟮X⟯] {s : k⟮X⟯} (hs : of g s ∈ coeffRing k v) :
    s = s.num := by
  have hs' : s ∈ coeffRing k (inftyValuation k) := by
    simp only [mem_coeffRing_iff] at *
    intro P hP
    obtain ⟨p, hp, _⟩ := RatFunc.valuation_isEquiv_adic_of_not_isEquiv_infty hP
    obtain ⟨q, hq, hqp⟩ := Ideal.exists_isPrime_liesOver_of_faithfullyFlat p.asIdeal (B := A)
    set q' : HeightOneSpectrum A := {
      asIdeal := q
      isPrime := hq
      ne_bot := Ideal.ne_bot_of_liesOver_of_ne_bot p.ne_bot q }
    set Q : Place k F := Place.ofHeightOneSpectrum k q'
    have hpow_le (s : k⟮X⟯) : valuation k⟮X⟯ p s ≤ 1 ↔
        (valuation k⟮X⟯ p s) ^ p.asIdeal.ramificationIdx' q'.asIdeal ≤ 1 := by
      rw [pow_le_one_iff]
      rw [Ideal.ramificationIdx'_eq_ramificationIdx  _ _ p.ne_bot]
      exact ne_of_gt (Ideal.ramificationIdx_pos _ _)
    have h_le (s : k⟮X⟯) : valuation k⟮X⟯ p s ≤ 1 ↔ valuation F q' s ≤ 1 := by
      simp [hpow_le, ← AdjoinRoot.algebraMap_eq,
        ← IsDedekindDomain.HeightOneSpectrum.valuation_liesOver (K := k⟮X⟯) F p q']
    specialize hs Q (by
      contrapose hP with hQ
      refine valuation_isEquiv_inftyValuation_of_one_lt_valuation_X ?_
      rw [← not_le, Valuation.isEquiv_iff_val_le_one.mp hp, h_le, not_le,
        ((isEquiv_valuation_valuationSubring _).trans hQ).one_lt_iff_one_lt,
        ← AdjoinRoot.algebraMap_eq, ← x'_eq, v_x']
      aesop)
    rwa [← ValuationSubring.valuation_le_one_iff, hp.le_one_iff_le_one, h_le]
  exact denom_eq_one_iff.mp (RatFunc.denom_eq_one_of_mem_coeffRing (B := k⟮X⟯) hs')

/-- Given `r s : k⟮X⟯` such that `of g r + of g s * β ∈ coeffRing k v`, we conclude that
both `r` and `s` are polynomials. -/
lemma eq_num_of_mem_coeffRing [DecidableEq k⟮X⟯] {r s : k⟮X⟯}
    (hrs : of g r + of g s * β ∈ coeffRing k v) :
    r = r.num ∧ s = s.num := by
  have hconj : σF (of g r + of g s * β) ∈ coeffRing k v := by
    simp only [mem_coeffRing_iff] at hrs ⊢
    intro Q hQ
    let vQ' : Valuation F Q.ValueGroup := Q.valuation.comap σF
    have : vQ'.IsRankOneDiscrete := by
      obtain ⟨γ, hγ, hγ1⟩ : Q.valuation.IsRankOneDiscrete := inferInstance
      simp only [vQ']
      refine ⟨γ, ?_, hγ1⟩
      rw [hγ]
      ext x
      simp only [mem_valueGroup_iff_exists_mk_of_comm]
      have (s : F) : (σF : F →+* F) (σF s) = s := (AlgEquiv.eq_symm_apply σF).mp rfl
      refine ⟨fun ⟨r, s, hr, hs, h⟩ ↦ ⟨σF r, σF s, by simpa using hr, by simpa using hs, ?_⟩,
        fun ⟨r, s, hr, hs, h⟩ ↦ ⟨σF r, σF s, by simpa using hr, by simpa using hs, ?_⟩⟩
      all_goals
        simp only [h]
        ext
        simp only [valueGroup.mk_eq_div, MonoidWithZeroHom.coe_ofClass, Valuation.comap_apply,
          this, RingHom.coe_coe]
    set Q' : Place k F := Place.ofValuation k vQ'
    specialize hrs Q' (by simpa [isEquiv_v_iff, Q', vQ', x'_eq] using hQ)
    simpa [Q', vQ'] using hrs
  have htrace : (of g r + of g s * β) + (σF (of g r + of g s * β)) ∈ coeffRing k v :=
    Subalgebra.add_mem (coeffRing k v) hrs hconj
  simp only [← AdjoinRoot.algebraMap_eq, map_add, AlgEquiv.commutes, map_mul, σF_β, mul_add,
    mul_one] at htrace
  ring_nf at htrace
  simp only [AdjoinRoot.algebraMap_eq, CharTwo.two_eq_zero, mul_zero, zero_add, add_zero] at htrace
  have hr : of g r ∈ coeffRing k v := by
    have : of g r  = of g r + of g s * β  - of g s * β := by simp
    rw [this]
    apply Subalgebra.sub_mem _ hrs _
    apply Subalgebra.mul_mem _ htrace
    rw [mem_coeffRing_iff]
    intro Q hQ
    rw [← ValuationSubring.valuation_le_one_iff]
    apply valuation_β_le_one_of_valuation_x'_le_one
    simpa [isEquiv_v_iff] using hQ
  nth_rw 1 [eq_num_of_mem_coeffRing' htrace, eq_num_of_mem_coeffRing' hr]
  simp

/-- The ring isomorphism between `A` and `coeffRing k v` induced by `algebraMap A F`. -/
def AEquivCoeffRing [DecidableEq k⟮X⟯] : A ≃+* coeffRing k v := by
  apply RingEquiv.ofBijective (ARingHomCoeffRing) ⟨(fun _ _ ↦ by simp [ARingHomCoeffRing]), ?_⟩
  rintro ⟨x, hx⟩
  obtain ⟨r, s, rfl⟩ := exists_linearComb_F x
  let a := r.num + s.num * α
  use r.num + s.num * α
  have h : r = algebraMap _ _ r.num ∧ s = algebraMap _ _ s.num := eq_num_of_mem_coeffRing hx
  ext
  simp only [ARingHomCoeffRing, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, map_add, map_mul,
    algebraMap_A_F_α]
  conv_rhs => rw [h.1, h.2]
  simp [← AdjoinRoot.algebraMap_eq, ← IsScalarTower.algebraMap_apply]

lemma AEquivCoeffRing_spec [DecidableEq k⟮X⟯] :
    (algebraMap A F).comp AEquivCoeffRing.symm = algebraMap (coeffRing k v) F := by
  suffices h : algebraMap A F = (algebraMap (coeffRing k v) F).comp AEquivCoeffRing by
    ext x; simp [h]
  simp [AEquivCoeffRing, ARingHomCoeffRing, RingHom.comp]
/- The ring `A := 𝔽₂[x][y]/(y ^ 2 + y - x ^ 3 - x - 1)` is a coefficient ring for the unique
  valuation at infinity on the function field of the elliptic curve over `𝔽₂` given by the
  Weierstrass equation `y ^ 2 + y = x ^ 3 + x + 1`. -/
instance isCoeffRing_A [DecidableEq k⟮X⟯] : IsCoeffRing k v A :=
  isCoeffRing_of_ringEquiv k v AEquivCoeffRing AEquivCoeffRing_spec

end CoeffRing

end EllipticCurve

end Examples
