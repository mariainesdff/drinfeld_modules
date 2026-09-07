/-
Copyright (c) 2026 María Inés de Frutos-Fernández, Xavier Généreux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: María Inés de Frutos-Fernández, Xavier Généreux
-/
import DrinfeldModules.CoeffRing.Defs
import DrinfeldModules.ForMathlib.FieldTheory.RatFunc.Basic
import DrinfeldModules.ForMathlib.RingTheory.DedekindDomain.ComapMaximalIdeal
import DrinfeldModules.ForMathlib.RingTheory.Valuation.Discrete.IsDiscreteValuationRing
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.NumberTheory.RatFunc.Ostrowski
import Mathlib.RingTheory.IsAdjoinRoot
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Polynomial.Basic

/-! # Examples of coefficient rings -/

noncomputable section

open RatFunc Polynomial Valuation

section Polynomial

open IsDedekindDomain.HeightOneSpectrum Polynomial WithZero RatFunc

variable (k F : Type*) [Field k] [Field F] [DecidableEq (RatFunc k)]

lemma RatFunc.denom_eq_one_of_mem_coeffRing (B : Type*) [CommRing B]
    [Algebra B (RatFunc k)] (hB : ∀ (x : B),
    algebraMap _ _ x ∈ coeffRing k (inftyValuation k)) :
    ∀ (x : B), (algebraMap B (RatFunc k) x).denom = 1 := by
  simp only [mem_coeffRing_iff] at hB
  revert hB
  contrapose!
  rintro ⟨b, hb1⟩
  have hb0 : ((algebraMap B (RatFunc k)) b).denom ≠ 0 :=
    denom_ne_zero ((algebraMap B (RatFunc k)) b)
  obtain ⟨p, hp_irred, hp_dvd⟩ :
      ∃ p, Irreducible p ∧ p ∣ ((algebraMap B (RatFunc k)) b).denom := by
    apply WfDvdMonoid.exists_irreducible_factor _ hb0
    rwa [(monic_denom _).isUnit_iff]
  set mp : IsDedekindDomain.HeightOneSpectrum k[X] :=
    ofPrime (Ideal.prime_span_singleton_iff.mpr hp_irred.prime)
  have hmp : mp.asIdeal = Ideal.span {p} := rfl
  use b, mp.toPlace k
  refine ⟨?_, ?_⟩
  · exact fun h ↦ adicValuation_not_isEquiv_infty_valuation mp
      ((Valuation.isEquiv_valuation_valuationSubring _).trans h)
  · rw [Place.ofValuationSubring_valuationSubring, mem_valuationSubring_iff, not_le]
    rw [← num_div_denom ((algebraMap B (RatFunc k)) b), div_eq_mul_inv]
    have hnum : 1 ≤ mp.valuation _
        ((algebraMap _ (RatFunc k)) ((algebraMap B (RatFunc k)) b).num) := by
      rw [← not_lt, valuation_lt_one_iff_dvd, hmp, Ideal.span_singleton_dvd_span_singleton_iff_dvd]
      exact fun this ↦ Irreducible.not_isUnit hp_irred
        (IsCoprime.isUnit_of_dvd' (isCoprime_num_denom _) this hp_dvd)
    simp only [map_mul, map_inv₀]
    rw [eq_of_le_of_ge (valuation_le_one mp _) hnum, one_mul,
      one_lt_inv₀ (by simp [pos_iff, hb0]), valuation_lt_one_iff_dvd, hmp,
      Ideal.span_singleton_dvd_span_singleton_iff_dvd]
    exact hp_dvd

theorem polynomial_isCoeffRing : IsCoeffRing k (inftyValuation k) k[X] where
  reg p S hne := by
    obtain ⟨u, hu, _⟩ := valuation_isEquiv_adic_of_not_isEquiv_infty hne
    rw [← S.valuation_le_one_iff, IsEquiv.le_one_iff_le_one hu]
    exact valuation_le_one u p
  univ B _ _ hB := by
    have hdenom : ∀ (x : B), (algebraMap B (RatFunc k) x).denom = 1 :=
      denom_eq_one_of_mem_coeffRing _ _ hB
    have hnum (x : B) : (algebraMap B (RatFunc k) x).num = (algebraMap B (RatFunc k) x) := by
      conv_rhs => rw [← num_div_denom (algebraMap B (RatFunc k) x)]
      simp only [hdenom, map_one, div_one, coePolynomial]
    set f : B →+* k[X] := {
      toFun x       := (algebraMap B (RatFunc k) x).num
      map_one'      := by simp only [map_one, num_one]
      map_mul' x y  := by simpa using mul_num_of_denom_eq_one (hdenom x) (hdenom y)
      map_zero'     := by simp only [map_zero, num_zero]
      map_add' x y  := by simpa using add_num_of_denom_eq_one (hdenom x) (hdenom y)
    } with hf
    use f
    ext x
    simp only [hf, RingHom.coe_comp, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
      Function.comp_apply]
    rw [← coePolynomial, hnum x]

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

lemma f_monic : f.Monic := by
  simp only [f, y, map_add, map_pow, map_one]
  monicity <;> grind

lemma degree_f_eq_two : f.degree = 2 := by
  simp only [f, y]
  compute_degree <;> simp

lemma f_ne_zero : f ≠ 0 := by
  have hf : f.degree = 2 := degree_f_eq_two
  aesop

lemma f_ne_one : f ≠ 1 := by
  have hf : f.degree = 2 := degree_f_eq_two
  aesop

lemma natDegree_f_eq_two : f.natDegree = 2 := by
  have hf := degree_f_eq_two
  rwa [degree_eq_natDegree f_ne_zero, show (2 : WithBot ℕ) = (2 : ℕ) by rfl, Nat.cast_inj] at hf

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

private lemma Polynomial.isMonicOfDegreeOne_of_mul {R : Type*} [Semiring R] [Nontrivial R]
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
    ne_zero_of_natDegree_gt (n := 0) (by simp /-[deg_cubic_eq_three]-/; sorry)
  rcases of_irreducible_mul (hmul ▸ f_C0_irred) with hu | hu
  all_goals
  obtain ⟨c, hc, rfl⟩ := isUnit_iff.mp hu
  simp_all -- still slow, but better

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
  obtain ⟨p, hp2, hp⟩ := powerBasis_A.exists_eq_aeval a
  rw [powerBasis_A_dim] at hp2
  use p.coeff 0, p.coeff 1
  simp only [hp, powerBasis_A_gen, aeval_eq]
  nth_rw 1 [p.as_sum_range_C_mul_X_pow' hp2]
  simp [Finset.sum_range]

instance : Module.Finite k[X] A := Finite.of_basis powerBasis_A.basis

lemma finrank_A : finrank k[X] A = 2 := by
  simp [finrank_eq_card_basis powerBasis_A.basis, powerBasis_A_dim]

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

lemma finrank_F : finrank k⟮X⟯ F  = 2 := by
  simp [finrank_eq_card_basis powerBasis_F.basis, powerBasis_F_dim]

lemma exists_linearComb_F (f : F) : ∃ (a b : k⟮X⟯), f = a + b * β := by
  obtain ⟨p, hp2, hp⟩ :=  powerBasis_F.exists_eq_aeval f
  rw [powerBasis_F_dim] at hp2
  use p.coeff 0, p.coeff 1
  simp only [hp, powerBasis_F_gen, aeval_eq]
  nth_rw 1 [p.as_sum_range_C_mul_X_pow' hp2]
  simp [Finset.sum_range]

instance : IsTorsionFree k[X] (AdjoinRoot f) :=
  isTorsionFree_of_prime_of_degree_ne_zero (irreducible_iff_prime.mp f_irred)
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

instance : IsScalarTower k[X] A F := inferInstance

instance : FaithfulSMul k⟮X⟯ F := inferInstance

instance : FaithfulSMul k[X] F := FaithfulSMul.trans k[X] k⟮X⟯ F

instance : FaithfulSMul A F :=
  Algebra.IsAlgebraic.faithfulSMul_tower_top k[X] A F

instance : Algebra k⟮X⟯ F := inferInstance

lemma of_g_eq_algebraMap {p : k[X]} :
    (of g) ((algebraMap k[X] k⟮X⟯) p) = algebraMap _ _ (of f p) := by
  simp [g, ← AdjoinRoot.algebraMap_eq, ← IsScalarTower.algebraMap_apply]

lemma algebraMap_A_F_apply (f : A) : (algebraMap A F) f = algHom_A_F f := rfl

@[simp]
lemma algebraMap_A_F_α : algebraMap A F α = β := by
  simp [algebraMap_A_F_apply, algHom_A_F, ← powerBasis_A_gen]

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
    vF v (algebraMap _ _ x) ≤ 1 ↔ v x ≤ 1 := by
  simp only [vF, Valuation.coe_mk, MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk]
  rw [Algebra.norm_algebraMap, map_pow, pow_le_one_iff (by simp [finrank_F])]

variable [DecidableEq k⟮X⟯]

abbrev v := vF (RatFunc.inftyValuation k)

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

@[simps]
def AlgEquiv.id (R A : Type*) [CommSemiring R] [Semiring A] [Algebra R A] :
    A ≃ₐ[R] A where
  __ := AlgHom.id R A
  invFun := AlgHom.id R A

omit [DecidableEq k⟮X⟯] in
lemma card_aut_A : Nat.card Gal(A/k[X]) = 2 := by

  sorry

omit [DecidableEq k⟮X⟯] in
lemma AlgEquiv.id_zpow (R A : Type*) [CommSemiring R] [Semiring A] [Algebra R A] (n : ℤ) :
    (AlgEquiv.id R A ^ n) = AlgEquiv.id R A := by
  ext x
  simp only [id_apply, AlgHom.toRingHom_eq_coe, AlgHom.id_toRingHom, RingHom.toMonoidHom_eq_coe,
    RingHom.coe_monoidHom_id, OneHom.toFun_eq_coe, MonoidHom.toOneHom_coe, MonoidHom.id_apply]

  sorry

instance : CharP F 2 := by
  refine CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero ?_
  have : (2 : F) = (2 : k⟮X⟯) := rfl
  simp [this, CharTwo.two_eq_zero]

omit [DecidableEq k⟮X⟯] in
abbrev σ_F : Gal(F/k⟮X⟯) := (IsCyclic.exists_generator (α := Gal(F/k⟮X⟯))).choose

omit [DecidableEq k⟮X⟯] in
lemma σ_F_spec : ∀ (x : Gal(F/k⟮X⟯)), x ∈ Subgroup.zpowers σ_F :=
  (IsCyclic.exists_generator (α := Gal(F/k⟮X⟯))).choose_spec

open Classical in
omit [DecidableEq k⟮X⟯] in
lemma gal_F_eq : Finset.univ (α := Gal(F/k⟮X⟯)) = {AlgEquiv.id k⟮X⟯ F, σ_F} := by
  ext x
  obtain ⟨k, hk⟩ := σ_F_spec x
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff] at hk ⊢
  rw [← hk]
  by_cases heven : Even k
  · left

    sorry
  · right
    sorry

omit [DecidableEq k⟮X⟯] in
@[simp]
lemma σ_F_β : σ_F β = β + 1 := by
  have hβ := Algebra.norm_eq_prod_automorphisms k⟮X⟯ β
  sorry

omit [DecidableEq k⟮X⟯] in
lemma σ_F_ne_id : σ_F ≠ AlgEquiv.id k⟮X⟯ F := by
  simp only [ne_eq, AlgEquiv.ext_iff, AlgEquiv.id_apply, AlgHom.toRingHom_eq_coe,
    AlgHom.id_toRingHom, RingHom.toMonoidHom_eq_coe, RingHom.coe_monoidHom_id, OneHom.toFun_eq_coe,
    MonoidHom.toOneHom_coe, MonoidHom.id_apply, not_forall]
  exact ⟨β, by simp [σ_F_β]⟩

omit [DecidableEq k⟮X⟯] in
lemma trace_eq (a b : k⟮X⟯) : Algebra.trace k⟮X⟯ F (a + b * β) = b := by
  classical
  obtain ⟨σ, hσ⟩ := exists_zpow_surjective Gal(F/k⟮X⟯)
  rw [← (FaithfulSMul.algebraMap_injective k⟮X⟯ F).eq_iff, trace_eq_sum_automorphisms,
    Finset.sum_congr gal_F_eq (fun _ _ ↦ by rfl), Finset.sum_insert (by simp [σ_F_ne_id.symm])]
  simp only [← AdjoinRoot.algebraMap_eq, map_add, AlgEquiv.commutes, map_mul, AlgEquiv.id_apply,
    AlgHom.toRingHom_eq_coe, AlgHom.id_toRingHom, RingHom.toMonoidHom_eq_coe,
    RingHom.coe_monoidHom_id, OneHom.toFun_eq_coe, MonoidHom.toOneHom_coe, MonoidHom.id_apply,
    Finset.sum_singleton, σ_F_β]
  ring_nf
  simp [CharTwo.two_eq_zero]

abbrev x' := algebraMap k[X] F Polynomial.X
abbrev u := x'/β

omit [DecidableEq k⟮X⟯] in
lemma x'_eq : x' = (algebraMap k⟮X⟯ F) RatFunc.X := by
  rw [x', IsScalarTower.algebraMap_apply k[X] k⟮X⟯, algebraMap_X]

omit [DecidableEq k⟮X⟯] in
lemma x'_eq_x : x' = (algebraMap A F) x := by
  rw [x', IsScalarTower.algebraMap_apply k[X] A, ← IsScalarTower.algebraMap_apply,
    ← AdjoinRoot.algebraMap_eq, x, ← IsScalarTower.algebraMap_apply]

omit [DecidableEq k⟮X⟯] in
lemma β_root : β ^ 2 + β = x' ^ 3 + x' + 1 := by
  have hg : g.aeval β = 0 := by
      rw [aeval_def, AdjoinRoot.algebraMap_eq, AdjoinRoot.eval₂_root]
  simp only [Polynomial.map_add, Polynomial.map_pow, map_X, map_add, map_pow, map_one, map_C,
    algebraMap_X, Polynomial.map_one, aeval_eq, mk_X, mk_C] at hg
  rw [← sub_eq_zero, ← hg, CharTwo.sub_eq_add]
  simp only [x', ← AdjoinRoot.algebraMap_eq, add_right_inj, add_left_inj]
  rw [IsScalarTower.algebraMap_apply k[X] k⟮X⟯]
  simp

omit [DecidableEq k⟮X⟯] in
lemma β_ne_zero : β ≠ 0 := by
  simp only [β, ← mk_X, ne_eq, mk_eq_zero, Polynomial.map_add, Polynomial.map_pow, map_X, map_add,
    map_pow, map_one, map_C, algebraMap_X, Polynomial.map_one]
  intro h
  have hdeg : (Polynomial.X ^ 2 + Polynomial.X + (Polynomial.C RatFunc.X ^ 3 +
      Polynomial.C RatFunc.X + 1 : k⟮X⟯[X])).degree = 2 := by compute_degree <;> simp
  have := Polynomial.degree_le_of_dvd h X_ne_zero
  simp [hdeg] at this

omit [DecidableEq k⟮X⟯] in
lemma norm_eq (a b : k⟮X⟯) :
    Algebra.norm k⟮X⟯ (a + b * β) = a ^ 2 + a * b + b ^ 2 * (x ^ 3 + x + 1) := by
  classical
  obtain ⟨σ, hσ⟩ := exists_zpow_surjective Gal(F/k⟮X⟯)
  rw [← (FaithfulSMul.algebraMap_injective k⟮X⟯ F).eq_iff, Algebra.norm_eq_prod_automorphisms,
    Finset.prod_congr gal_F_eq (fun _ _ ↦ by rfl), Finset.prod_insert (by simp [σ_F_ne_id.symm])]
  conv_lhs => simp [← AdjoinRoot.algebraMap_eq, map_add, AlgEquiv.commutes, map_mul,
    AlgEquiv.id_apply, AlgHom.toRingHom_eq_coe, AlgHom.id_toRingHom, RingHom.toMonoidHom_eq_coe,
    RingHom.coe_monoidHom_id, OneHom.toFun_eq_coe, MonoidHom.toOneHom_coe, MonoidHom.id_apply,
    Finset.prod_singleton, σ_F_β]
  have : (algebraMap k⟮X⟯ F) (a ^ 2 + a * b + b ^ 2 * (↑x ^ 3 + ↑x + 1)) =
      (algebraMap k⟮X⟯ F) (a ^ 2) + (algebraMap k⟮X⟯ F) (a * b) + (algebraMap k⟮X⟯ F (b ^ 2)) *
      (x' ^ 3 + x' + 1) := by
    simp [x'_eq]
  rw [this, ← β_root]
  ring_nf
  simp only [AdjoinRoot.algebraMap_eq, CharTwo.two_eq_zero, mul_zero, add_zero, map_pow, map_mul]
  ring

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
        rw [← RatFunc.num_div_denom a] at hp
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
        nth_rw 2 [← RatFunc.num_div_denom a]
        simp [hd1]
      obtain ⟨pa, hpa⟩ : ∃ (pa : k[X]), algebraMap _ _ pa = a :=
        IsIntegrallyClosed.algebraMap_eq_of_integral ha
      obtain ⟨pb, hpb⟩ : ∃ (pb : k[X]), algebraMap _ _ pb = b :=
        IsIntegrallyClosed.algebraMap_eq_of_integral hb
      use pa + pb * α
      simp [← of_g_eq_algebraMap, hpa, hpb]
    · sorry
    -- · rw [← ha, isIntegral_algebraMap_iff  (FaithfulSMul.algebraMap_injective A _)]
    --   exact Algebra.IsIntegral.isIntegral a

instance : IsDedekindDomain A := IsIntegralClosure.isDedekindDomain k[X] k⟮X⟯ F A

lemma v_x' : v x' = exp 2 := by
  have hX : (algebraMap k[X] F) Polynomial.X = (algebraMap k⟮X⟯ F) RatFunc.X := by
    rw [IsScalarTower.algebraMap_apply _ k⟮X⟯, algebraMap_X]
  simp only [v, x', hX, Valuation.coe_mk, MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk,
    Algebra.norm_algebraMap, map_pow, inftyValuation.X, ← exp_nsmul, Int.nsmul_eq_mul, mul_one,
    ← Nat.cast_two (R := ℤ), Algebra.IsQuadraticExtension.finrank_eq_two k⟮X⟯ F]

lemma one_lt_v_x' : 1 < v x' := by simp [v_x', ← exp_zero]

omit [DecidableEq k⟮X⟯] in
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

lemma v_β : v β = exp 3 := by
  have : v β ^ 2 = v x' ^ 3 := valuation_β (by simp [v_x', ← exp_zero])
  have hexp : exp (6 : ℤ) = exp 3 ^ 2 := by simp
  simp only [v_x', ← exp_nsmul,
    Int.nsmul_eq_mul, Nat.cast_ofNat, Int.reduceMul] at this
  rwa [hexp,  pow_left_inj two_ne_zero] at this

variable [LinearOrderedCommGroupWithZero Γ]

omit [DecidableEq k⟮X⟯] in
lemma one_lt_x'_iff {w : Valuation F Γ} :
    1 < w x' ↔ 1 < w.comap (algebraMap k⟮X⟯ F) RatFunc.X := by
  simp [x'_eq]

omit [DecidableEq k⟮X⟯] in
lemma x'_le_one_iff {w : Valuation F Γ} :
    w x' ≤ 1 ↔ w.comap (algebraMap k⟮X⟯ F) RatFunc.X ≤ 1 := by
  simp [x'_eq]

omit [DecidableEq k⟮X⟯] in
lemma σ_β_eq (σ : Gal(F/k⟮X⟯)) :
    σ β = β ∨ σ β = β + 1 := by

  sorry

omit [DecidableEq k⟮X⟯] in
lemma w_σ_β {w : Valuation F Γ} (h : 1 < w x') (σ : Gal(F/k⟮X⟯)) :
    w (σ β) = w β := by
  rcases σ_β_eq σ with h | h
  · simp [h]
  · have h1 : w (x' ^ 3 + x' + 1) = w β * w (σ β) := by
      rw [← map_mul, h, ← β_root]
      ring_nf
    have h2 : w (x' ^ 3 + x' + 1) = w β ^ 2 := by
      rw [← β_root]
      rw [w.map_add_eq_of_lt_left, map_pow]
      sorry
    rw [h1, pow_two] at h2
    simp only [mul_eq_mul_left_iff, map_eq_zero] at h2
    have : ¬ β = 0 := by sorry
    tauto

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
            intro σ _
            have hσ : w (σ β) = w β := by
              extract_goal
              sorry
            simp only [← AdjoinRoot.algebraMap_eq, AlgEquiv.commutes]
            by_cases hlt : w (algebraMap _ _ r) < w ((algebraMap _ _ s) * σ β)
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

open IsDedekindDomain HeightOneSpectrum

open MonoidWithZeroHom

def Valuation.valueGroupComapHom (w : Valuation F Γ) :
    (ofClass (comap (algebraMap k⟮X⟯ F) w)).valueGroup →* (ofClass w).valueGroup := by
  apply MonoidHom.codRestrict (Subgroup.subtype _)
  intro γ
  obtain ⟨r, s, hr, hs, rfl⟩ := (MonoidWithZeroHom.exists_mk _ γ)
  simp only [AdjoinRoot.algebraMap_eq, mem_valueGroup_iff_exists_mk_of_comm,
    MonoidWithZeroHom.coe_ofClass, ne_eq, map_eq_zero]
  exact ⟨r, s, by simpa using hr, by simpa using hs, rfl⟩

omit [DecidableEq k⟮X⟯] in
lemma Valuation.valueGroupComapHom_injective {w : Valuation F Γ} :
    Function.Injective w.valueGroupComapHom := by
  intro g g' h
  ext
  simp only [valueGroupComapHom, MonoidHom.codRestrict_apply, Subtype.ext_iff,
    Subgroup.subtype_apply] at h
  rw [h]

instance Valuation.comap_isRankOneDiscrete {w : Valuation F Γ} [hw : w.IsRankOneDiscrete] :
    (w.comap (algebraMap k⟮X⟯ F)).IsRankOneDiscrete := by
  obtain ⟨⟨u, hu_mem⟩, hu⟩ := w.exists_isUniformizer_of_isCyclic_of_nontrivial
  set wu := w.comap (algebraMap k⟮X⟯ F) (Algebra.norm k⟮X⟯ u)
  have hwu : IsUnit wu := sorry
  have hwu_mem : hwu.unit ∈ (ofClass (comap (of g) w)).valueGroup := sorry
  have : Nontrivial (ofClass (comap (algebraMap k⟮X⟯ F) w)).valueGroup := {
    exists_pair_ne := by
      use 1, ⟨hwu.unit, hwu_mem⟩
      rw [ne_eq, Subtype.ext_iff, ← Units.val_inj]
      simp only [OneMemClass.coe_one, Units.val_one, IsUnit.unit_spec, comap_apply, wu]
      rw [Algebra.norm_eq_prod_automorphisms]
      sorry
  }
  have : IsCyclic (ofClass (comap (algebraMap k⟮X⟯ F) w)).valueGroup :=
    isCyclic_of_injective _ w.valueGroupComapHom_injective
  exact Valuation.IsRankOneDiscrete.mk' _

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

-- theorem polynomial_isCoeffRing : IsCoeffRing k (inftyValuation k) k[X] where
--   reg p S hne := by
--     obtain ⟨u, hu, _⟩ := valuation_isEquiv_adic_of_not_isEquiv_infty hne
--     rw [← S.valuation_le_one_iff, IsEquiv.le_one_iff_le_one hu]
--     exact valuation_le_one u p
--   univ B _ _ hB := by
--     have hdenom : ∀ (x : B), (algebraMap B (RatFunc k) x).denom = 1 :=
--       denom_eq_one_of_mem_coeffRing _ _ hB
--     have hnum (x : B) : (algebraMap B (RatFunc k) x).num = (algebraMap B (RatFunc k) x) := by
--       conv_rhs => rw [← num_div_denom (algebraMap B (RatFunc k) x)]
--       simp only [hdenom, map_one, div_one, coePolynomial]
--     set f : B →+* k[X] := {
--       toFun x       := (algebraMap B (RatFunc k) x).num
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

instance isCoeffRing_A : IsCoeffRing k v A where
  reg a w hw := by
    obtain ⟨u, hu, _⟩ := valuation_isEquiv_adic_of_not_isEquiv_infty hw
    rw [← ValuationSubring.valuation_le_one_iff, hu.le_one_iff_le_one]
    exact valuation_le_one u a
  univ B _ _ hB := by
    have hB_eq (x : B) : ∃ (p q : k[X]),
        (algebraMap B F x) = (p : RatFunc k) + (q : RatFunc k) * β := by
      obtain ⟨r, s, h⟩ := exists_linearComb_F (algebraMap B F x)
      sorry
    set φ : B →+* A := {
      toFun x := (hB_eq x).choose + (hB_eq x).choose_spec.choose * α
      map_one' := by
        set p1 := (hB_eq 1).choose with hp1
        nth_rw 1 [← hp1]
        set q1 := (hB_eq 1).choose_spec.choose
        have : (algebraMap B F) 1 = (of g) p1 + (of g) q1 * β :=
          (hB_eq 1).choose_spec.choose_spec
        simp only [map_one, coePolynomial_eq_algebraMap, of_g_eq_algebraMap, ← algebraMap_A_F_α,
          ← map_mul, ← map_add] at this
        nth_rw 1 [← map_one (algebraMap A F)] at this
        rwa [(FaithfulSMul.algebraMap_injective A F).eq_iff, eq_comm] at this
      map_mul' x y := by
        set px := (hB_eq x).choose with hpx
        set qx := (hB_eq x).choose_spec.choose
        have hx : (algebraMap B F) x = (of g) px + (of g) qx * β :=
          (hB_eq x).choose_spec.choose_spec
        set py := (hB_eq y).choose with hpy
        set qy := (hB_eq y).choose_spec.choose
        have hy : (algebraMap B F) y = (of g) py + (of g) qy * β :=
          (hB_eq y).choose_spec.choose_spec
        set pxy := (hB_eq (x * y)).choose with hpxy
        set qxy := (hB_eq (x * y)).choose_spec.choose
        have hxy : (algebraMap B F) (x * y) = (of g) pxy + (of g) qxy * β :=
          (hB_eq (x * y)).choose_spec.choose_spec
        nth_rw 1 [← hpx, ← hpy, ← hpxy]
        simp only [coePolynomial_eq_algebraMap, of_g_eq_algebraMap, ← algebraMap_A_F_α,
          map_mul] at hx hy hxy
        simp only [hx, hy, ← map_mul, ← map_add] at hxy
        rwa [(FaithfulSMul.algebraMap_injective A F).eq_iff, eq_comm] at hxy
      map_zero' := by
        set p0 := (hB_eq 0).choose with hp1
        nth_rw 1 [← hp1]
        set q0 := (hB_eq 0).choose_spec.choose
        have : (algebraMap B F) 0 = (of g) p0 + (of g) q0 * β :=
          (hB_eq 0).choose_spec.choose_spec
        simp only [map_zero, coePolynomial_eq_algebraMap, of_g_eq_algebraMap, ← algebraMap_A_F_α,
          ← map_mul, ← map_add] at this
        nth_rw 1 [← map_zero (algebraMap A F)] at this
        rwa [(FaithfulSMul.algebraMap_injective A F).eq_iff, eq_comm] at this
      map_add' x y := by
        set px := (hB_eq x).choose with hpx
        set qx := (hB_eq x).choose_spec.choose
        have hx : (algebraMap B F) x = (of g) px + (of g) qx * β :=
          (hB_eq x).choose_spec.choose_spec
        set py := (hB_eq y).choose with hpy
        set qy := (hB_eq y).choose_spec.choose
        have hy : (algebraMap B F) y = (of g) py + (of g) qy * β :=
          (hB_eq y).choose_spec.choose_spec
        set pxy := (hB_eq (x + y)).choose with hpxy
        set qxy := (hB_eq (x + y)).choose_spec.choose
        have hxy : (algebraMap B F) (x + y) = (of g) pxy + (of g) qxy * β :=
          (hB_eq (x + y)).choose_spec.choose_spec
        nth_rw 1 [← hpx, ← hpy, ← hpxy]
        simp only [coePolynomial_eq_algebraMap, of_g_eq_algebraMap, ← algebraMap_A_F_α,
          map_add] at hx hy hxy
        simp only [hx, hy, ← map_mul, ← map_add] at hxy
        rwa [(FaithfulSMul.algebraMap_injective A F).eq_iff, eq_comm] at hxy
    } with hφ
    use φ
    ext x
    rw [(hB_eq x).choose_spec.choose_spec]
    simp [hφ, of_g_eq_algebraMap]

end EllipticCurve
