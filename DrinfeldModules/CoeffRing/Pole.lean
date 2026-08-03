/-
Copyright (c) 2026 María Inés de Frutos-Fernández, Xavier Généreux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: María Inés de Frutos-Fernández, Xavier Généreux
-/
import DrinfeldModules.CoeffRing.Basic
import Mathlib.NumberTheory.FunctionField

import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
import Mathlib.Algebra.Polynomial.SpecificDegree

import Mathlib.RingTheory.IsAdjoinRoot
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.FieldTheory.Galois.IsGaloisGroup
import DrinfeldModules.FromFLT.DedekindDomain.IntegralClosure
import Mathlib.NumberTheory.RamificationInertia.Galois

/-! # Examples of poles -/

noncomputable section

open RatFunc Polynomial
section Polynomial

variable {k Γ : Type*} [Field k] [DecidableEq k⟮X⟯]

instance inftyValuation_pole : (inftyValuation k).ExistsPole k[X] where
  pole := X
  one_lt_valuation_pole := by
    simp only [algebraMap_X, inftyValuation.X]
    decide

instance coeffRing_inftyValuation_existsPole :
    (inftyValuation k).ExistsPole (coeffRing k (inftyValuation k)) :=
  have := polynomial_isCoeffRing k
  IsCoeffRing.existsPole_coeffRing k (inftyValuation k) k[X]

end Polynomial

section EllipticCurve

open NNReal

variable {Γ : Type*}

abbrev k := ZMod 2

abbrev x := Polynomial.X (R := k)
abbrev y := Polynomial.X (R := k[X])
abbrev f := y ^ 2 + y + Polynomial.C (x ^ 3 + x + 1)

lemma deg_cubic_eq_three : (x ^ 3 + x + 1).natDegree = 3 := by
  have : 1 + x.coeff 3 ≠ 0 := by simp [coeff_X]
  compute_degree!

lemma degree_f_eq_two : f.degree = 2 := by
  simp only [f, y]
  compute_degree <;> simp

lemma f_C0_irred : Irreducible (x ^ 3 + x + 1) := by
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

lemma f_ne_one : f ≠ 1 := by
  have hf : f.degree = 2 := degree_f_eq_two
  aesop

lemma f_irred' : Irreducible f := by
  rw [irreducible_of_monic f_monic f_ne_one]
  intro g g' hg hg' hf
  by_contra! h
  sorry

open Polynomial in
lemma f_irred : Irreducible f := by
  rw [irreducible_of_monic f_monic f_ne_one]
  intro g g' hg hg'
  contrapose!
  intro h1 h
  obtain ⟨a, rfl⟩ : ∃ a, g = y - .C a := sorry
  obtain ⟨b, rfl⟩ : ∃ b, g' = y - .C b := sorry
  ring_nf at h
  rw [Polynomial.ext_iff] at h
  have hadd : a + b = 1 := by
    specialize h 1
    simp only [X_mul_C, coeff_add, coeff_sub, coeff_neg, coeff_mul_X, coeff_C_zero, coeff_X_pow,
      OfNat.one_ne_ofNat, ↓reduceIte, add_zero, coeff_mul_C, coeff_C_succ, zero_mul, coeff_X_one]
      at h
    rw [← h]
    grind
  have hmul : x ^ 3 + x + 1 = a * b := by
    specialize h 0
    simp only [X_mul_C, coeff_add, coeff_sub, coeff_neg, mul_coeff_zero, coeff_C_zero, coeff_X_zero,
      mul_zero, neg_zero, sub_self, coeff_X_pow, OfNat.zero_ne_ofNat, ↓reduceIte, add_zero,
      zero_add] at h
    rw [h]
    polynomial
  rcases of_irreducible_mul (hmul ▸ f_C0_irred) with hu | hu
  all_goals
  have hx : x ^ 3 + x + 1 ≠ 0 := by
    apply Polynomial.ne_zero_of_natDegree_gt (n := 0)
    simp [deg_cubic_eq_three]
  obtain ⟨c, hc, rfl⟩ := Polynomial.isUnit_iff.mp hu
  sorry --simp_all --slow

abbrev α := AdjoinRoot.root f
abbrev A := AdjoinRoot f

instance : IsDomain A := AdjoinRoot.isDomain_of_prime (irreducible_iff_prime.mp f_irred)

open AdjoinRoot Module

def powerBasis_A : PowerBasis k[X] A := powerBasis' f_monic

theorem powerBasis_A_gen : powerBasis_A.gen = α := by simp [powerBasis_A]

theorem powerBasis_A_dim : powerBasis_A.dim = 2 := by
  simp only [powerBasis_A, powerBasis'_dim, natDegree_add_C, y]
  compute_degree
  exact one_ne_zero

lemma exists_linearComb_A (a : A) : ∃ (p q : k[X]), a = p + q * α := by
  obtain ⟨p, hp2, hp⟩ :=  powerBasis_A.exists_eq_aeval a
  rw [powerBasis_A_dim] at hp2
  use p.coeff 0, p.coeff 1
  simp only [hp, powerBasis_A_gen, aeval_eq]
  nth_rw 1 [p.as_sum_range_C_mul_X_pow' hp2]
  simp [Finset.sum_range]

instance : Module.Finite k[X] A := Finite.of_basis powerBasis_A.basis

lemma finrank_A : finrank k[X] A = 2 := sorry

instance : Algebra.IsAlgebraic k[X] A := inferInstance

abbrev g := (Polynomial.map (algebraMap k[X] k⟮X⟯) f)
abbrev β := AdjoinRoot.root g
abbrev F := AdjoinRoot g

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

instance : Field F := inferInstance

instance : Algebra k⟮X⟯ F := inferInstance

instance : Algebra k[X] F := inferInstance

instance : Algebra k[X] A := inferInstance

def powerBasis_F : PowerBasis k⟮X⟯ F := powerBasis g_ne_zero

lemma powerBasis_F_dim : powerBasis_F.dim = 2 := by
  conv_rhs => rw [← natDegree_g_eq_two]
  rfl

lemma powerBasis_F_gen : powerBasis_F.gen = β := rfl

lemma exists_linearComb_F (f : F) : ∃ (a b : k⟮X⟯), f = a + b * β := by
  obtain ⟨p, hp2, hp⟩ :=  powerBasis_F.exists_eq_aeval f
  rw [powerBasis_F_dim] at hp2
  use p.coeff 0, p.coeff 1
  simp only [hp, powerBasis_F_gen, aeval_eq]
  nth_rw 1 [p.as_sum_range_C_mul_X_pow' hp2]
  simp [Finset.sum_range]

instance : IsTorsionFree k[X] (AdjoinRoot f) :=
  noZeroSMulDivisors_of_prime_of_degree_ne_zero (irreducible_iff_prime.mp f_irred)
    (by simp [degree_f_eq_two])

--TODO: generalize, move
@[simp]
theorem _root_.AdjoinRoot.isAdjoinRootMonic_root_eq_root {R : Type*} [CommRing R]
    {f : Polynomial R} (hf : f.Monic) :
    (AdjoinRoot.isAdjoinRootMonic f hf).root = AdjoinRoot.root f := by
  simp [AdjoinRoot.isAdjoinRoot, IsAdjoinRoot.root]

def algHom_A_F : A →ₐ[k[X]] F := by
  apply powerBasis_A.lift β
  have hf : (minpoly k[X] powerBasis_A.gen) = f := by
    conv_rhs => rw [← (AdjoinRoot.isAdjoinRootMonic f f_monic).minpoly_eq f_irred]
    simp only [powerBasis_A_gen, α]
    rw [AdjoinRoot.isAdjoinRootMonic_root_eq_root]
  rw [hf, Polynomial.aeval_eq_aeval_map (φ := algebraMap k[X] k⟮X⟯)]
  · rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  · rw [IsScalarTower.algebraMap_eq k[X] k⟮X⟯ (AdjoinRoot g)]

instance : Algebra A F := algHom_A_F.toRingHom.toAlgebra

lemma bar (f : F) (a b : k⟮X⟯) (hfab : f = a + b * β) (hf : IsIntegral A f) :
    ∃ (p q : k[X]), algebraMap k[X] _ p = a ∧ algebraMap k[X] _ q = b := by sorry

lemma algebraMap_A_F_apply (f : A) : (algebraMap A F) f = algHom_A_F f := rfl

@[simp]
lemma algebraMap_A_F_α : algebraMap A F α = β := by
  simp [algebraMap_A_F_apply, algHom_A_F, ← powerBasis_A_gen]

instance : IsScalarTower k[X] A F := inferInstance

instance : FaithfulSMul k⟮X⟯ F := inferInstance

instance : FaithfulSMul k[X] F := FaithfulSMul.trans k[X] k⟮X⟯ F

instance : FaithfulSMul A F :=
  Algebra.IsAlgebraic.faithfulSMul_tower_top k[X] A F

instance : Algebra k⟮X⟯ F := inferInstance

instance : Algebra.IsQuadraticExtension k⟮X⟯ F where
  exists_basis    := Free.exists_basis k⟮X⟯ F
  finrank_eq_two' := by
    simp only [finrank_eq_card_basis powerBasis_F.basis, Fintype.card_fin,
      powerBasis_F, powerBasis_dim, natDegree_g_eq_two]

instance : Normal k⟮X⟯ F := inferInstance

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
      rw [← powerBasis_F.basis.sum_equivFun f]
      use ∑ i, powerBasis_F.basis.equivFun f i • Polynomial.X ^ i.val, 1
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
  fg_top := finite_def.mp (Finite.of_basis powerBasis_F.basis)

open WithZero

open Filter in
lemma _root_.AbsoluteValue.map_add_le_max_of_bounded {f : AbsoluteValue F ℝ}
    (bdd : ∀ n : ℕ, f n ≤ 1) {x y : F} : f (x + y) ≤ max (f x) (f y) := by
  let h : ℕ → ℝ := fun n ↦ (n + 1) ^ (1/(n : ℝ)) * (max (f x) (f y))
  have hle' (n : ℕ) : f (x + y) ^ n ≤ (n + 1) * (max (f x) (f y)) ^ n := by
    rw [← map_pow, add_pow]
    apply le_trans (AbsoluteValue.sum_le f _ _)
    simp only [map_mul, AbsoluteValue.map_pow]
    calc _
      _ ≤ ∑ x_1 ∈ Finset.range (n + 1), f x ^ x_1 * f y ^ (n - x_1) * 1 := by
        gcongr 2
        simp [bdd]
      _ ≤ ∑ x_1 ∈ Finset.range (n + 1), max (f x) (f y) ^ n := by
        gcongr with i hi
        have hn : n = i + (n - i) := by grind
        simp only [mul_one]
        rw [← Real.rpow_natCast _ n, Real.rpow_max (f.nonneg x) (f.nonneg y) n.cast_nonneg]
        simp only [Real.rpow_natCast]
        nth_rw 3 2 [hn]
        simp only [pow_add]
        by_cases hle : f x ≤ f y
        · exact le_max_of_le_right (by gcongr)
        · simp only [not_le] at hle
          exact le_max_of_le_left (by gcongr)
      _ = ((n : ℝ≥0) + 1) * max (f x) (f y) ^ n := by simp
  have hle {n : ℕ} (hn : 0 < n) : f (x + y) ≤ h n := by
    simp only [one_div, h]
    rw [← Real.rpow_le_rpow_iff (z := n) (f.nonneg (x + y)) (by positivity) (by simp [hn])]
    · convert hle' n
      · simp
      · simp only [Real.rpow_natCast, mul_pow, mul_eq_mul_right_iff, pow_eq_zero_iff', ne_eq]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        simp [hn.ne']
  have hlim : Tendsto h atTop (nhds (max (f x) (f y))) := by
    simp only [h]
    conv_rhs => rw [← one_mul (max (f x) (f y))]
    apply Tendsto.mul _ tendsto_const_nhds
    sorry
  exact ge_of_tendsto hlim (eventually_atTop.mpr ⟨1, fun _ hn ↦ hle hn⟩)

abbrev vF (v : Valuation k⟮X⟯ ℤᵐ⁰) : Valuation F ℤᵐ⁰ where
  toFun f   := v (Algebra.norm k⟮X⟯ f)
  map_zero' := by simp
  map_one'  := by simp
  map_mul'  := by simp
  map_add_le_max' f g := by
    sorry

lemma vF_algebraMap_le_one_iff (v : Valuation k⟮X⟯ ℤᵐ⁰) (x : k⟮X⟯) :
   vF v (algebraMap _ _ x) ≤ 1 ↔ v x ≤ 1 := sorry

variable [DecidableEq k⟮X⟯]

abbrev v := vF (RatFunc.inftyValuation k)

omit [DecidableEq k⟮X⟯] in
lemma of_g_eq_algebraMap {p : k[X]} :
    (of g) ((algebraMap k[X] k⟮X⟯) p) = algebraMap _ _ (of f p) := by
  simp [g, ← AdjoinRoot.algebraMap_eq, ← IsScalarTower.algebraMap_apply]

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
          div_zero, zero_add, mul_comm _ ((algebraMap A F) ((of f) ↑s)), ← mul_assoc, map_mul,
          algebraMap_A_F_α, mul_eq_mul_right_iff]
        exact Or.inl <| mul_div_cancel₀ ((algebraMap A F) ((of f) r)) (by simp [hs0])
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

omit [DecidableEq k⟮X⟯] in
instance : IsIntegrallyClosed A := by
  rw [isIntegrallyClosed_iff F]
  intro f hf
  obtain ⟨a, b, h⟩ := exists_linearComb_F f
  obtain ⟨p, q, rfl, rfl⟩ := bar f a b h hf
  use p + q • α
  simp [← AdjoinRoot.algebraMap_eq, h, Algebra.smul_def, algebraMap_A_F_α,
    ← IsScalarTower.algebraMap_apply k[X]]

instance : IsIntegralClosure A k[X] F := inferInstance

instance : IsDedekindDomain A := IsIntegralClosure.isDedekindDomain k[X] k⟮X⟯ F A

abbrev x' := algebraMap k[X] F Polynomial.X
abbrev u := x'/β

lemma v_x' : v x' = exp 2 := by
  have hX : (algebraMap k[X] F) Polynomial.X = (algebraMap k⟮X⟯ F) RatFunc.X := by
    rw [IsScalarTower.algebraMap_apply _ k⟮X⟯, algebraMap_X]
  simp only [v, x', hX, Valuation.coe_mk, MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk,
    Algebra.norm_algebraMap, map_pow, inftyValuation.X, ← exp_nsmul, Int.nsmul_eq_mul, mul_one,
    ← Nat.cast_two (R := ℤ), Algebra.IsQuadraticExtension.finrank_eq_two k⟮X⟯ F]

lemma one_lt_v_x' : 1 < v x' := by simp [v_x', ← exp_zero]

instance : CharP F 2 := by
  refine CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero ?_
  have : (2 : F) = (2 : k⟮X⟯) := rfl
  simp [this, CharTwo.two_eq_zero]

omit [DecidableEq k⟮X⟯] in
lemma valuation_β [LinearOrderedCommGroupWithZero Γ] {w : Valuation F Γ} (hw : 1 < w x') :
    w β ^ 2 = w x' ^ 3 := by
  have heq : β ^ 2 + β = x' ^ 3 + x' + 1 := by
    have hg : g.aeval β = 0 := by
      rw [aeval_def, AdjoinRoot.algebraMap_eq, AdjoinRoot.eval₂_root]
    simp only [Polynomial.map_add, Polynomial.map_pow, map_X, map_add, map_pow, map_one, map_C,
      algebraMap_X, Polynomial.map_one, aeval_eq, mk_X, mk_C] at hg
    rw [← sub_eq_zero, ← hg, CharTwo.sub_eq_add]
    simp only [x', ← AdjoinRoot.algebraMap_eq, add_right_inj, add_left_inj]
    rw [IsScalarTower.algebraMap_apply k[X] k⟮X⟯]
    simp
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
        rw [h3, ← heq]
        apply le_trans (w.map_add _ _)
        rw [map_pow]
        exact max_le (pow_le_one₀ zero_le h) h
      grind
    rw [w.map_add_eq_of_lt_left hlt, map_pow]
  rw [h3, h2, heq]

lemma v_β : v β = exp 3 := by
  have : v β ^ 2 = v x' ^ 3 := valuation_β (by simp [v_x', ← exp_zero])
  have hexp : exp (6 : ℤ) = exp 3 ^ 2 := by simp
  simp only [v_x', ← exp_nsmul,
    Int.nsmul_eq_mul, Nat.cast_ofNat, Int.reduceMul] at this
  rwa [hexp,  pow_left_inj two_ne_zero] at this

variable [LinearOrderedCommGroupWithZero Γ]

omit [DecidableEq k⟮X⟯] in
lemma x'_eq : x' = (algebraMap k⟮X⟯ F) RatFunc.X := by sorry

omit [DecidableEq k⟮X⟯] in
lemma one_lt_x'_iff {w : Valuation F Γ} :
    1 < w x' ↔ 1 < w.comap (algebraMap k⟮X⟯ F) RatFunc.X := by
  simp [x'_eq]

omit [DecidableEq k⟮X⟯] in
lemma x'_le_one_iff {w : Valuation F Γ} :
    w x' ≤ 1 ↔ w.comap (algebraMap k⟮X⟯ F) RatFunc.X ≤ 1 := by
  simp [x'_eq]

lemma isEquiv_v_iff {w : Valuation F Γ} :
    w.IsEquiv v ↔ 1 < w x' := by
  refine ⟨fun h ↦ by simp [h.one_lt_iff_one_lt, v_x', ← exp_zero], fun h ↦ ?_⟩
  · rw [Valuation.isEquiv_iff_val_le_one]
    intro f
    obtain ⟨r, s, rfl⟩ := exists_linearComb_F f
    have hequiv : (w.comap (algebraMap k⟮X⟯ F)).IsEquiv (RatFunc.inftyValuation k) :=
      valuation_isEquiv_inftyValuation_of_one_lt_valuation_X h
    have : w ((of g) r + (of g) s * β) ≤ 1 ↔
        w (algebraMap _ _ ((Algebra.norm k⟮X⟯) ((of g) r + (of g) s * β))) ≤ 1 := by
      have : w (∏ (σ : Gal(F/k⟮X⟯)), σ ((of g) r + (of g) s * β)) =
           w ((of g) r + (of g) s * β) ^ 2 := by
        calc _
          _ = ∏ (σ : Gal(F/k⟮X⟯)), w (σ (of g r) + σ (of g s) * σ β) := by simp
          _ = ∏ (σ : Gal(F/k⟮X⟯)), w (of g r + of g s * β) := by
            apply Finset.prod_congr rfl
            intro f _
            have hf : w (f β) = w β := sorry
            simp only [← AdjoinRoot.algebraMap_eq, AlgEquiv.commutes]
            by_cases hlt : w (algebraMap _ _ r) < w ((algebraMap _ _ s) * f β)
            · rw [w.map_add_eq_of_lt_right hlt, eq_comm, w.map_add_eq_of_lt_right
                (by simpa [map_mul, hf] using hlt), map_mul _ _ (f _), hf, map_mul]
            · simp only [AdjoinRoot.algebraMap_eq, map_mul, not_lt] at hlt
              rcases le_iff_eq_or_lt.mp hlt with heq | hlt
              · by_cases hs0 : s = 0
                · have hr0 : w ((of g) r) = 0 := by simpa [hs0] using heq.symm
                  simp [hr0, hs0]
                rw [hf] at heq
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
              sorry
          _ = w ((of g) r + (of g) s * β) ^ 2 := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_eq_nat_card,
              IsGaloisGroup.card_eq_finrank _ k⟮X⟯ F,
              Algebra.IsQuadraticExtension.finrank_eq_two k⟮X⟯ F]
      rw [Algebra.norm_eq_prod_automorphisms, this, pow_le_one_iff two_ne_zero]

    simp only [v, Valuation.coe_mk, MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk, this]
    rw [← Valuation.comap_apply, Valuation.isEquiv_iff_val_le_one.mp hequiv]

open IsDedekindDomain HeightOneSpectrum

instance Valuation.comap_isRankOneDiscrete {w : Valuation F Γ} [hw : w.IsRankOneDiscrete] :
    (Valuation.comap (algebraMap k⟮X⟯ F) w).IsRankOneDiscrete := by
  sorry

-- instance : MulSemiringAction Gal(F/k⟮X⟯) A where
--   smul σ a := by
--     have := σ (algebraMap A F a)
--     sorry
--   mul_smul := ?mul_smul
--   one_smul := ?one_smul
--   smul_zero := ?smul_zero
--   smul_add := ?smul_add
--   smul_one := ?smul_one
--   smul_mul := ?smul_mul

-- instance : SMulDistribClass Gal(F/k⟮X⟯) A F := sorry

-- instance : IsGaloisGroup (Gal(F/k⟮X⟯)) k[X] A := by
--   apply IsGaloisGroup.of_isFractionRing Gal(F/k⟮X⟯) k[X] A k⟮X⟯ F

-- instance : MulSemiringAction Gal(A/k[X]) F :=
--   IsFractionRing.mulSemiringAction Gal(A/k[X]) A F

-- instance : SMulDistribClass Gal(A/k[X]) A F :=
--   IsFractionRing.smulDistribClass Gal(A/k[X]) A F

-- instance : IsGaloisGroup Gal(A/k[X]) k⟮X⟯ F where
--   faithful := IsFractionRing.faithfulSMul _ A _
--   commutes := IsFractionRing.smulCommClass _ k[X] A _ _
--   isInvariant := by sorry

-- instance : IsGaloisGroup Gal(A/k[X]) k[X] A :=
--   IsGaloisGroup.of_isFractionRing Gal(A/k[X]) k[X] A k⟮X⟯ F

def AlgEquiv.id (R A : Type*) [CommSemiring R] [Semiring A] [Algebra R A] :
    A ≃ₐ[R] A where
  __ := AlgHom.id R A
  invFun := AlgHom.id R A

lemma card_aut_A : Nat.card Gal(A/k[X]) = 2 := sorry

lemma AlgEquiv.id_zpow (R A : Type*) [CommSemiring R] [Semiring A] [Algebra R A] (n : ℤ) :
  (AlgEquiv.id R A ^ n) = AlgEquiv.id R A := sorry

instance : IsGaloisGroup (A ≃ₐ[k[X]] A) k[X] A where
  faithful := AlgEquiv.apply_faithfulSMul
  commutes := AlgEquiv.apply_smulCommClass'
  isInvariant := by
    have hG : IsCyclic Gal(A/k[X]) := isCyclic_of_prime_card card_aut_A
    obtain ⟨σ, hσ⟩ := hG.exists_generator
    rw [Algebra.isInvariant_iff]
    intro a ha
    have : ¬ σ α = α := by
      by_contra h
      have hσ_eq : σ = AlgEquiv.id k[X] A := sorry
      have : Subsingleton Gal(A/k[X]) := by
        rw [subsingleton_iff_forall_eq (AlgEquiv.id k[X] A)]
        intro y
        obtain ⟨k, hk⟩ := hσ y
        rw [← hk, hσ_eq]
        ext x
        simp only [AlgEquiv.id_zpow _ _ k]
      have : Nat.card Gal(A/k[X]) ≤ 1 := Finite.card_le_one_iff_subsingleton.mpr this
      have := card_aut_A
      omega
    obtain ⟨p, q, rfl⟩ := exists_linearComb_A a
    specialize ha σ
    simp only [← AdjoinRoot.algebraMap_eq, smul_add, smul_algebraMap, smul_mul', AlgEquiv.smul_def,
      add_right_inj, mul_eq_mul_left_iff, FaithfulSMul.algebraMap_eq_zero_iff] at ha
    exact ⟨p, by aesop⟩

omit [DecidableEq k⟮X⟯] in
lemma valuation_isEquiv_adic_of_valuation_x'_le_one {w : Valuation F Γ} [hw : w.IsRankOneDiscrete]
    (hle : w x' ≤ 1) :
    ∃ (u : HeightOneSpectrum A), w.IsEquiv (u.valuation _) := by
  rw [x'_le_one_iff] at hle
  obtain ⟨⟨p, hpp, hpb⟩, hp⟩ := valuation_isEquiv_adic_of_valuation_X_le_one hle

  have : (p.primesOver A).ncard * (p.ramificationIdxIn A * p.inertiaDegIn A) = 2 := by
    rw [p.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn A Gal(A/k[X]),
      IsGaloisGroup.card_eq_finrank' _ k[X] A, finrank_A]

  sorry

lemma adicValuation_not_isEquiv_infty_valuation (p : HeightOneSpectrum A) :
    ¬ (p.valuation F).IsEquiv v := by
  simp only [Valuation.isEquiv_iff_val_le_one]
  push Not
  refine ⟨x', .inl ⟨?_, one_lt_v_x'⟩⟩
  have : x' = algebraMap A F x := by
    simp [x', x, IsScalarTower.algebraMap_apply k[X] A]
  rw [this]
  exact p.valuation_le_one (K := F) _

theorem ostrowski_F {w : Valuation F Γ} [w.IsRankOneDiscrete] [Valuation.IsTrivialOn k w] :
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

theorem valuation_isEquiv_adic_of_not_isEquiv_infty {w : Valuation F Γ} [w.IsRankOneDiscrete]
    [Valuation.IsTrivialOn k w] (hni : ¬w.IsEquiv v) :
    ∃! u : IsDedekindDomain.HeightOneSpectrum A,
      w.IsEquiv (IsDedekindDomain.HeightOneSpectrum.valuation F u) :=
  ostrowski_F.or.resolve_left hni

-- theorem polynomial_isCoeffRing : IsCoeffRing Fq (inftyValuation Fq) Fq[X] where
--   reg p S hne := by
--     obtain ⟨u, hu, _⟩ := valuation_isEquiv_adic_of_not_isEquiv_infty hne
--     rw [← S.valuation_le_one_iff, IsEquiv.le_one_iff_le_one hu]
--     exact valuation_le_one u p
--   univ B _ _ hB := by
--     have hdenom : ∀ (x : B), (algebraMap B (RatFunc Fq) x).denom = 1 :=
--       denom_eq_one_of_mem_coeffRing _ _ hB
--     have hnum (x : B) : (algebraMap B (RatFunc Fq) x).num = (algebraMap B (RatFunc Fq) x) := by
--       conv_rhs => rw [← num_div_denom (algebraMap B (RatFunc Fq) x)]
--       simp only [hdenom, map_one, div_one, coePolynomial]
--     set f : B →+* Fq[X] := {
--       toFun x       := (algebraMap B (RatFunc Fq) x).num
--       map_one'      := by simp only [map_one, num_one]
--       map_mul' x y  := by simpa using mul_num_of_denom_eq_one (hdenom x) (hdenom y)
--       map_zero'     := by simp only [map_zero, num_zero]
--       map_add' x y  := by simpa using add_num_of_denom_eq_one (hdenom x) (hdenom y)
--     } with hf
--     use f
--     ext x
--     simp only [hf, RingHom.coe_comp, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
--       Function.comp_apply]
--     rw [← coePolynomial, hnum x]

example : IsCoeffRing k v A where
  reg a w hw := by
    obtain ⟨u, hu, _⟩ := valuation_isEquiv_adic_of_not_isEquiv_infty hw
    rw [← ValuationSubring.valuation_le_one_iff]
    rw [hu.le_one_iff_le_one]
    exact valuation_le_one u a
  univ B _ _ hB := by
    have hB_eq (x : B) : ∃ (p q : k[X]),
        (algebraMap B F x) = (p : RatFunc k) + (q : RatFunc k) * β := by
      obtain ⟨r, s, h⟩ := exists_linearComb_F (algebraMap B F x)
      sorry
    set φ : B →+* A := {
      toFun x       := (hB_eq x).choose + (hB_eq x).choose_spec.choose * α
      map_one'      := by
        set p1 := (hB_eq 1).choose with hp1
        nth_rw 1 [← hp1]
        set q1 := (hB_eq 1).choose_spec.choose
        have : (algebraMap B F) 1 = (of g) p1 + (of g) q1 * β :=
          (hB_eq 1).choose_spec.choose_spec
        simp only [map_one, coePolynomial_eq_algebraMap, of_g_eq_algebraMap, ← algebraMap_A_F_α,
          ← map_mul, ← map_add] at this
        nth_rw 1 [← map_one (algebraMap A F)] at this
        rwa [(FaithfulSMul.algebraMap_injective A F).eq_iff, eq_comm] at this
      map_mul' x y  := by sorry
      map_zero'     := by sorry
      map_add' x y  := by sorry
    } with hφ
    use φ
    ext x
    rw [(hB_eq x).choose_spec.choose_spec]
    simp [hφ, of_g_eq_algebraMap]


end EllipticCurve
