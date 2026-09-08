/-
Copyright (c) 2026 María Inés de Frutos-Fernández, Xavier Généreux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: María Inés de Frutos-Fernández, Xavier Généreux
-/
import DrinfeldModules.CoeffRing.Pole
import DrinfeldModules.ForMathlib.Algebra.SkewPolynomial.AlgebraMap
import DrinfeldModules.ForMathlib.Algebra.SkewPolynomial.Degree.Aeval
import DrinfeldModules.Rank
import DrinfeldModules.Tactic.SkewPoly.SkewNF

/-! # Examples of Drinfeld Modules

- Currently contains the Carlitz module.

-TODO: add examples of higher rank and or genus.
-/

namespace DrinfeldModule

universe u

open Polynomial RatFunc Valuation

section RatFunc

variable {F : Type*} [Field F] [DecidableEq (RatFunc F)]

--TODO: PR?
lemma RatFunc.inftyValuation.mem_valuationSubring_iff {f : RatFunc F} :
    f ∈ (inftyValuation F).valuationSubring ↔ f.intDegree ≤ 0 := by
  rw [Valuation.mem_valuationSubring_iff]
  by_cases hf : f = 0
  · simp_all
  · rw [inftyValuation_apply, inftyValuation_of_nonzero F hf, ← WithZero.exp_zero,
      WithZero.exp_le_exp]

@[simp]
lemma normalized_inftyValuation : (inftyValuation F).normalized = inftyValuation F :=
  normalized_eq_self ⟨(algebraMap F[X] (RatFunc F) X)⁻¹, by simp⟩

/-
Note:

At the moment we are using the product formula to get this pretty much for free.
TODO also consider:

1. A direct proof using `finrank_eq_one_iff'`.
2. We could use the machinery we have with the center of a `ValuationSubring` in a Dedekind domain
   and get the degree from the isomorphic residue fields in Dedekind domain.
   The advantage is that this strategy also work for finding the degree of the
   other places of Fq(X).
3. Using the rank formula. (Not a good idea but we could)

-/

open Algebra in
lemma degree_inftyValuation_eq_one [Finite F]
    [∀ y : F⟮X⟯, Module.Finite F[y] (integralClosure F[y] F⟮X⟯)] :
    (inftyValuation F).degree F = 1 := by
  have hcr : IsCoeffRing F (inftyValuation F) F[X] := polynomial_isCoeffRing F
  have htr : Fact (Transcendental F (algebraMap F[X] F⟮X⟯ X)) :=
    ⟨(transcendental_algebraMap_iff (IsFractionRing.injective F[X] F⟮X⟯)).mpr
      (transcendental_X F)⟩
  have h := IsCoeffRing.log_normalized_mul_degree_eq_finrank_quotient
    (Fq := F) (v := inftyValuation F) (a := (X : F[X])) (by simp [RatFunc.X_ne_zero])
  -- Maybe it would be worth it to specialize `Polynomial.quotientSpanXSubCAlgEquiv` to `x = 0`
  -- after all?
  rw [show Ideal.span {(X : F[X])} = Ideal.span {Polynomial.X - Polynomial.C 0} by simp,
    (quotientSpanXSubCAlgEquiv (0 : F)).toLinearEquiv.finrank_eq,
    Module.finrank_self] at h
  aesop

end RatFunc

section AdicPlaceRank

open Algebra IsDedekindDomain HeightOneSpectrum WithZero

variable {R Fq : Type u} {p k : ℕ} [CommRing R] [RingFrobData R p k]
  [CharP R p] [Fact (Nat.Prime p)] [Field Fq] [Finite Fq] [h_card : Fact (Nat.card Fq = p ^ k)]
  [Algebra Fq R] [∀ x : Fq⟮X⟯, Module.Finite Fq[x] (integralClosure Fq[x] Fq⟮X⟯)]
  [DecidableEq (SkewPolynomial R)] [IsDomain R]

lemma natDegree_apply_adicPole (P : HeightOneSpectrum Fq[X]) {f : Fq[X]}
    (hf : Ideal.span {f} = P.asIdeal)
    [Algebra (coeffRing Fq (P.valuation (RatFunc Fq))) R]
    (ϕ : DrinfeldModule (coeffRing Fq (P.valuation (RatFunc Fq))) R Fq
      (P.valuation (RatFunc Fq))) :
    (ϕ (adicPole P hf)).natDegree = ϕ.rank * (P.valuation (RatFunc Fq)).degree Fq := by
  have h := ϕ.deg_tau_valuation_eq_valuation_pow_rank (adicPole P hf)
  have hne : ϕ (adicPole P hf) ≠ 0 :=
    fun h0 ↦ adicPole_ne_zero P hf (ϕ.injective (by rw [h0, map_zero]))
  simp_all [adicValuation_inv_algebraMap P hf]
  norm_cast at h

/--
Let `f` be an irreducible polynomial in `Fq[X]`. A Drinfeld module over the coefficient ring
with the valuation associated to `f` as infinity is such that
`(ϕ (1 / f)).natDegree = ϕ.rank * f.natDegree`.

Note: Compare with `rank_eq_natDegree` -/
lemma natDegree_apply_adicPole_of_span_eq (P : HeightOneSpectrum Fq[X]) {f : Fq[X]}
    (hf : Ideal.span {f} = P.asIdeal)
    [Algebra (coeffRing Fq (P.valuation (RatFunc Fq))) R]
    (ϕ : DrinfeldModule (coeffRing Fq (P.valuation (RatFunc Fq))) R Fq
      (P.valuation (RatFunc Fq))) :
    (ϕ (adicPole P hf)).natDegree = ϕ.rank * f.natDegree := by
  rw [natDegree_apply_adicPole P hf, (finrank_quotient_eq_degree P).symm, ← hf,
    finrank_quotient_span_eq_natDegree]

end AdicPlaceRank

section Polynomial

variable (R Fq : Type u) {p k : ℕ} [CommRing R] [RingFrobData R p k]
  [CharP R p] [Fact (Nat.Prime p)] [Field Fq] [Finite Fq] [h_card : Fact (Nat.card Fq = p ^ k)]
  [Algebra Fq R] [Algebra Fq[X] R] [DecidableEq (RatFunc Fq)]

instance : IsCoeffRing Fq (inftyValuation Fq) Fq[X] := polynomial_isCoeffRing Fq

open Algebra

/-- **Papikian, Remark 3.2.4**
The rank of a Drinfeld module `ϕ` over `Fq[X]` is the `τ`-degree of `ϕ_X`. -/
lemma rank_eq_natDegree [∀ x : Fq⟮X⟯, Module.Finite ↥Fq[x] ↥(integralClosure (↥Fq[x]) Fq⟮X⟯)]
    [DecidableEq (SkewPolynomial R)] [IsDomain R]
    (ϕ : DrinfeldModule Fq[X] R Fq (inftyValuation Fq)) :
    ϕ.rank = (ϕ X).natDegree := by
  have h := ϕ.deg_tau_valuation_eq_valuation_pow_rank X
  have hX : ϕ X ≠ 0 := fun h0 ↦ Polynomial.X_ne_zero (ϕ.injective (by rw [h0, map_zero]))
  simp_all [degree_inftyValuation_eq_one]

variable [IsScalarTower Fq Fq[X] R]

noncomputable abbrev xx := SkewPolynomial.C (algebraMap Fq[X] R Polynomial.X)

section Carlitz

noncomputable def carlitz [Nontrivial R] : DrinfeldModule Fq[X] R Fq (inftyValuation Fq) where
  toAlgHom := Polynomial.aeval (SkewPolynomial.X + (xx R Fq))
  coeff_zero' := by
    ext p
    induction p using Polynomial.induction_on with
    | C =>
      simp_all [C_eq_algebraMap, ← IsScalarTower.algebraMap_apply]
    | add p q hp hq => simp [← hp, ← hq]
    | monomial n a h =>
        simp_all [pow_succ, ← mul_assoc]
  nontrivial  := by
    have hX : ¬ (aeval (SkewPolynomial.X + xx R Fq)) (X : Fq[X]) =
        (SkewPolynomial.C ∘ (algebraMap Fq[X] R)) X := by
      simp [xx, SkewPolynomial.X_ne_zero]
    rw [Ne, funext_iff]
    contrapose! hX
    aesop

@[simp]
theorem carlitz_apply [Nontrivial R] (f : Fq[X]) : carlitz R Fq f =
    f.aeval (SkewPolynomial.X + (xx R Fq)) := rfl

lemma carlitz_natDegree [Nontrivial R] [NoZeroDivisors R] (f : Fq[X]) :
    (carlitz R Fq f).natDegree = f.natDegree := by
  simp

lemma rank_carlitz_eq_one [∀ x : Fq⟮X⟯, Module.Finite ↥Fq[x] ↥(integralClosure (↥Fq[x]) Fq⟮X⟯)]
    [DecidableEq (SkewPolynomial R)] [IsDomain R] :
    (carlitz R Fq).rank = 1 := by
  rw [rank_eq_natDegree, carlitz_natDegree, natDegree_X]

end Carlitz

section RankThree

private lemma natDegree_ex [Nontrivial R] :
    (SkewPolynomial.X (R := R) ^ 3 + 2 * SkewPolynomial.X).natDegree = 3 := by
  have h3 : (SkewPolynomial.X (R := R) ^ 3).natDegree = 3 := by
    apply SkewPolynomial.natDegree_X_pow 3
  have hlt : (2 * SkewPolynomial.X (R := R)).natDegree <
      (SkewPolynomial.X (R := R) ^ 3).natDegree := by
    calc _
      _ ≤ (2 : SkewPolynomial R).natDegree + (SkewPolynomial.X (R := R)).natDegree :=
          SkewPolynomial.natDegree_mul_le
      _ = 0 + 1 := by simp [SkewPolynomial.natDegree_X]
      _ < (SkewPolynomial.X ^ 3).natDegree := by omega
  rw [SkewPolynomial.natDegree_add_eq_left_of_natDegree_lt hlt, h3]

noncomputable def rankThreeEx [Nontrivial R] : DrinfeldModule Fq[X] R Fq (inftyValuation Fq) where
  toAlgHom := Polynomial.aeval (SkewPolynomial.X ^ 3 + 2 * SkewPolynomial.X + (xx R Fq))
  coeff_zero' := by
    ext p
    induction p using Polynomial.induction_on with
    | C =>
      simp_all [C_eq_algebraMap, ← IsScalarTower.algebraMap_apply]
    | add p q hp hq => simp [← hp, ← hq]
    | monomial n a h =>
        simp_all [pow_succ, ← mul_assoc]
  nontrivial  := by
    have hX : ¬ (aeval (SkewPolynomial.X ^ 3 + 2 * SkewPolynomial.X + (xx R Fq))) (X : Fq[X]) =
        (SkewPolynomial.C ∘ (algebraMap Fq[X] R)) X := by
      have h3 := natDegree_ex R
      simp only [xx, aeval_X, Function.comp_apply, add_eq_right]
      exact SkewPolynomial.ne_zero_of_natDegree_gt (n := 0) (by omega)
    rw [Ne, funext_iff]
    contrapose! hX
    aesop

@[simp]
theorem rankThreeEx_apply [Nontrivial R] (f : Fq[X]) : rankThreeEx R Fq f =
    f.aeval (SkewPolynomial.X ^ 3 + 2 * SkewPolynomial.X + (xx R Fq)) :=
  rfl

lemma rankThreeEx_natDegree [Nontrivial R] [NoZeroDivisors R] (f : Fq[X]) :
    (rankThreeEx R Fq f).natDegree = 3 * f.natDegree := by
  simp [natDegree_ex, mul_comm 3]

lemma rank_rankThreeEx_eq_three
    [∀ x : Fq⟮X⟯, Module.Finite ↥Fq[x] ↥(integralClosure (↥Fq[x]) Fq⟮X⟯)]
    [DecidableEq (SkewPolynomial R)] [IsDomain R] :
    (rankThreeEx R Fq).rank = 3 := by
  rw [rank_eq_natDegree, rankThreeEx_natDegree, natDegree_X]

end RankThree

end Polynomial

section EllipticCurve

noncomputable section

-- TODO: move this part to `CoeffRing.Examples`.

lemma _root_.A.ext_iff' (a b c d : k[X]) : a + b * α = c + d * α ↔ a = c ∧ b = d := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp_all⟩
  sorry

def a' (z : A) : k[X] := (exists_linearComb_A z).choose
def b' (z : A) : k[X] := (exists_linearComb_A z).choose_spec.choose
lemma hab' (z : A) : z = (a' z) + (b' z) * α := (exists_linearComb_A z).choose_spec.choose_spec

def a : A →ₗ[k] k[X] where
  toFun z := a' z
  map_add' z z' := by
    have h := hab' (z + z')
    nth_rw 1 [hab' z, hab' z', add_add_add_comm, ← add_mul, ← map_add, ← map_add, A.ext_iff'] at h
    exact h.1.symm
  map_smul' c z := by
    have h := hab' (c • z)
    nth_rw 1 [hab' z, _root_.smul_add] at h
    simp only [← AdjoinRoot.algebraMap_eq, Algebra.smul_def, IsScalarTower.algebraMap_apply k k[X],
      algebraMap_eq] at h ⊢
    simp only [AdjoinRoot.algebraMap_eq, ← map_mul, ← mul_assoc] at h
    rw [A.ext_iff'] at h
    exact h.1.symm

def b : A →ₗ[k] k[X] where
  toFun z := (exists_linearComb_A z).choose_spec.choose
  map_add' z z' := by
    have h := hab' (z + z')
    nth_rw 1 [hab' z, hab' z', add_add_add_comm, ← add_mul, ← map_add, ← map_add, A.ext_iff'] at h
    exact h.2.symm
  map_smul' c z := by
    have h := hab' (c • z)
    nth_rw 1 [hab' z, _root_.smul_add] at h
    simp only [← AdjoinRoot.algebraMap_eq, Algebra.smul_def, IsScalarTower.algebraMap_apply k k[X],
      algebraMap_eq] at h ⊢
    simp only [AdjoinRoot.algebraMap_eq, ← map_mul, ← mul_assoc] at h
    rw [A.ext_iff'] at h
    exact h.2.symm

lemma hab (z : A) : z = (a z) + (b z) * α := (exists_linearComb_A z).choose_spec.choose_spec

lemma A.ext_iff (z z' : A) : z = z' ↔ a z = a z' ∧ b z = b z' := by
  nth_rw 1 [hab z, hab z', A.ext_iff']

@[simp]
lemma a_one : a 1 = 1 := by
  have h1 : (1 : A) = (1 : k[X]) + (0 : k[X]) * α := by simp
  have := hab 1
  nth_rw 1 [h1, A.ext_iff'] at this
  exact this.1.symm

@[simp]
lemma b_one : b 1 = 0 := by
  have h1 : (1 : A) = (1 : k[X]) + (0 : k[X]) * α := by simp
  have := hab 1
  nth_rw 1 [h1, A.ext_iff'] at this
  exact this.2.symm

lemma a_algebraMap (c : k) : a (algebraMap k A c) = Polynomial.C c := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, C_eq_algebraMap, Algebra.smul_def, a_one, mul_one]

lemma b_algebraMap (c : k) : b (algebraMap k A c) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, Algebra.smul_def, b_one, mul_zero]

@[simp]
lemma a_linearComb (c d : k[X]) : a (c + d * α) = c := by
  have := hab (c + d * α)
  rw [A.ext_iff'] at this
  exact this.1.symm

@[simp]
lemma a_of (c : k[X]) : a c = c := by
  have hc : (c : A) = c + (0 : k[X]) * α := by simp
  nth_rw 1 [hc, a_linearComb]

@[simp]
lemma b_linearComb (c d : k[X]) : b (c + d * α) = d := by
  have := hab (c + d * α)
  rw [A.ext_iff'] at this
  exact this.2.symm

@[simp]
lemma b_of (c : k[X]) : b c = 0 := by
  have hc : (c : A) = c + (0 : k[X]) * α := by simp
  nth_rw 1 [hc, b_linearComb]

lemma a_mul (z z' : A) : a (z * z') = a z * a z' + b z * b z' * (x ^3 + x + 1) := by
  nth_rw 1 [hab z, hab z']
  conv_lhs =>
    simp only [mul_add, add_mul, add_assoc]
  set px := x ^ 3 + x + 1
  have : α * α = α + px := sorry --TODO: lemma
  rw [mul_assoc _ α, mul_comm α, ← mul_assoc, ← mul_assoc, mul_mul_mul_comm, this, mul_add]
  simp only [← add_assoc]
  nth_rw 1 [add_comm, map_add]
  simp only [add_assoc, ← add_mul _ _ α, ← map_mul, ← map_add, a_linearComb, a_of]
  rw [add_comm]

lemma b_mul (z z' : A) : b (z * z') = a z * b z' + b z * a z' + b z * b z' := by
  nth_rw 1 [hab z, hab z']
  conv_lhs =>
    simp only [mul_add, add_mul, add_assoc]
  set px := x ^ 3 + x + 1
  have : α * α = α + px := sorry --TODO: lemma
  rw [mul_assoc _ α, mul_comm α, ← mul_assoc, ← mul_assoc, mul_mul_mul_comm, this, mul_add]
  simp only [← add_assoc]
  nth_rw 1 [add_comm, map_add]
  simp only [add_assoc, ← add_mul _ _ α, ← map_mul, ← map_add, b_linearComb, b_of]
  ring

variable [DecidableEq k⟮X⟯] [RingFrobData F 2 1]

instance : Fact (Nat.card k = 2 ^ 1) := ⟨by simp⟩

abbrev τ := SkewPolynomial.X (R := F)

def φ_x' : SkewPolynomial F := τ ^ 2 + (x' ^ 2 + x') • τ + SkewPolynomial.C x'

def φ_β : SkewPolynomial F :=
  τ ^ 3 + (x' ^ 4 + x' ^ 2 + x') • τ ^ 2 + (x' ^ 3 + x' + 1) • τ + SkewPolynomial.C β

omit [DecidableEq k⟮X⟯] in
lemma φ_β_ne_zero : φ_β ≠ 0 := sorry

omit [DecidableEq k⟮X⟯] in
def φ' : k[X] →ₐ[k] SkewPolynomial F :=
  Polynomial.aeval (τ ^ 2 + (x' ^ 2 + x') • τ + SkewPolynomial.C x')

omit [DecidableEq k⟮X⟯] in
lemma φ'_x : φ' x = (τ ^ 2 + (x' ^ 2 + x') • τ + SkewPolynomial.C x') := by
  simp [φ']

omit [DecidableEq k⟮X⟯] in
lemma φ'_poly : φ' (x ^ 3 + x + 1) = φ_β ^ 2 + φ_β := by
  simp only [map_add, map_pow, φ'_x, map_one, φ_β]
  skew_poly [β_root]
  -- This will be very painful. It suggests that to work with concrete examples, we will
  -- need automation for SkewPolynomial (e.g., analogues of `polynomial`, `monicity`,
  --`compute_degree`, and a tactic to move all `τ` to the right in a product).

omit [DecidableEq k⟮X⟯] in
lemma φ'_x_commute : Commute (φ' x) φ_β := by
  rw [φ'_x, φ_β]
  skew_poly [β_root]

def φ : A →ₐ[k] SkewPolynomial F where
  toFun z   := φ' (a z) + φ' (b z) • φ_β
  map_one'  := by simp
  map_mul' z z' := by
    set pz := x ^ 3 + x + 1 with hpz
    simp only [a_mul z z', ← hpz, map_add, map_mul, b_mul z z', smul_eq_mul]
    rw [hpz, φ'_poly]
    simp only [mul_add, add_mul, pow_two, add_assoc, add_right_inj]
    rw [add_comm]

    sorry
  map_zero' := by simp
  map_add' z z'  := by
    simp only [map_add, _root_.add_smul]
    rw [add_add_add_comm]
  commutes' c := by
    simp [SkewPolynomial.algebraMap_apply, a_algebraMap, b_algebraMap, Polynomial.C_eq_algebraMap]

def φDM : DrinfeldModule A F k v where
    toAlgHom    := φ
    coeff_zero' := by
      ext z
      conv_rhs => rw [hab z]
      simp [φ, φ', φ_β, ← AdjoinRoot.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
      congr
      · simp [aeval_def, eval₂_eq_sum]
        sorry
      · sorry
    nontrivial  := by
      -- have hα : α = (0 : k[X]) + (1 : k[X]) * α := by simp
      -- have ha : a α = 0 := by rw [hα, a_linearComb]
      -- have hb : b α = 1 := by rw [hα, b_linearComb]
      -- simp only [φ, AlgHom.toRingHom_eq_coe, AlgHom.coe_ringHom_mk, RingHom.toMonoidHom_eq_coe,
      --   RingHom.coe_monoidHom_mk, OneHom.toFun_eq_coe, OneHom.coe_mk, AddMonoidHom.coe_comp,
      --   AddMonoidHom.coe_coe, ne_eq, funext_iff, Function.comp_apply, not_forall]
      -- use α
      -- simp only [φ', ha, map_zero, hb, map_one, φ_β, smul_eq_mul, one_mul, zero_add,
      --   algebraMap_A_F_α, add_eq_right]
      -- apply SkewPolynomial.Monic.ne_zero
      sorry

@[simp]
theorem φDM_apply (z : A) : φDM z = φ' (a z) + φ' (b z) • φ_β := rfl

lemma φDM_α_natDegree : (φDM α).natDegree = 3 := sorry

instance : IsScalarTower k A F := by
  apply IsScalarTower.of_algebraMap_eq (fun c ↦ ?_)
  rw [IsScalarTower.algebraMap_apply k k[X], IsScalarTower.algebraMap_apply k k[X] A,
    ← IsScalarTower.algebraMap_apply k[X] A F]

open Algebra WithZero

omit [RingFrobData F 2 1] in
lemma v_u : v (x'/β) = exp (-1) := by
  simp [v_x', v_β]
  field_simp
  simp [← WithZero.exp_add]

omit [RingFrobData F 2 1] in
instance : v.IsRankOneDiscrete := by
  have : v.IsNontrivial := ⟨β, by simp [v_β]⟩
  infer_instance

omit [RingFrobData F 2 1] in
lemma v_normalized : v.normalized = v := normalized_eq_self ⟨x'/β, v_u⟩

omit [DecidableEq k⟮X⟯] in
lemma span_le_comap : Ideal.span {x ^ 3 + x + 1} ≤
    Ideal.comap (↑(AdjoinRoot.ofAlgHom k f)) (Ideal.span {α}) := by
  intro p hp
  simp only [Ideal.mem_span_singleton, dvd_iff_exists_eq_mul_left, Ideal.mem_comap,
    AdjoinRoot.coe_ofAlgHom] at hp ⊢
  obtain ⟨q, rfl⟩ := hp
  use q * (α + 1)
  have : (α + 1) * α = x ^ 3 + x + 1 := sorry
  simp [mul_assoc, this]

def bar : (k[X] ⧸ Ideal.span {x ^ 3 + x + 1}) →ₐ[k] A ⧸ Ideal.span {α} :=
  Ideal.quotientMapₐ (Ideal.span {α}) (AdjoinRoot.ofAlgHom k f) span_le_comap

def foo : (k[X] ⧸ Ideal.span {x ^ 3 + x + 1}) ≃ₐ[k] (A ⧸ Ideal.span {α}) := by
  refine AlgEquiv.ofBijective bar ⟨?_, ?_⟩
  · intro p q hpq
    simp only [bar] at hpq
    rwa [Function.Injective.eq_iff] at hpq
    apply Ideal.quotientMap_injective'
    · exact span_le_comap
    · intro p hp
      simp only [AdjoinRoot.toRingHom_ofAlgHom, Ideal.mem_comap, Ideal.mem_span_singleton,
        dvd_iff_exists_eq_mul_left] at hp ⊢
      obtain ⟨c, hc⟩ := hp
      have hp' : (p : A) = p + (0 : k[X]) * α := by simp
      rw [hab c] at hc
      have : α * α = α + (x ^ 3 + x + 1 : k[X]) := sorry
      rw [add_mul, mul_assoc, this] at hc
      rw [mul_add, ← add_assoc, ← add_mul, add_comm, hp'] at hc
      simp only [← map_add, ← map_mul, A.ext_iff'] at hc
      exact ⟨b c, hc.1⟩
  · intro s
    obtain ⟨as, rfl⟩ := Ideal.Quotient.mk_surjective s
    use a as
    conv_rhs => rw [hab as]
    simp [bar]

omit [DecidableEq k⟮X⟯] [RingFrobData F 2 1] in
lemma fooo : Module.finrank k (k[X] ⧸ Ideal.span {x ^ 3 + x + 1}) = 3 := by
  simp only [finrank_quotient_span_eq_natDegree, x]
  compute_degree
  exact one_ne_zero

open Algebra in
lemma v_degree [∀ (t : F), Module.Finite k[t] (integralClosure (k[t]) F)] : v.degree k = 1 := by
  have hα0 : ((algebraMap (AdjoinRoot f) F) α) ≠ 0 := by simp [β_ne_zero]
  have h := IsCoeffRing.log_normalized_mul_degree_eq_finrank_quotient (Fq := k) (v := v) hα0
  have hr : Module.finrank k (A⧸ Ideal.span {α}) = 3 := by
    rw [← fooo]
    exact LinearEquiv.finrank_eq (foo.symm)
  simpa [v_normalized, algebraMap_A_F_α, v_β, hr] using h

lemma rank_φDM_eq_one [∀ (t : F), Module.Finite k[t] (integralClosure (k[t]) F)] :
    φDM.rank = 1 := by
  have hdegv : v.degree k = 1 := v_degree
  have hvα : v.normalized ((algebraMap A F) α) = exp 3 := by
    rw [algebraMap_A_F_α, v_normalized, v_β ]
  have hφα : φDM.deg_tau_valuation' α = exp 3 := by
    rw [φDM.deg_tau_valuation'_apply_of_ne_zero]
    · simp only [φDM_α_natDegree, Nat.cast_ofNat]
    · have hα : α = (0 : k[X]) + (1 : k[X]) * α := by simp
      have ha : a α = 0 := by rw [hα, a_linearComb]
      have hb : b α = 1 := by rw [hα, b_linearComb]
      simp [φDM_apply, φ', ha, hb, φ_β_ne_zero]
  have := deg_tau_valuation_eq_valuation_pow_rank φDM α
  aesop

end

end EllipticCurve

namespace Example

instance : RingFrobData F3 3 1 where

instance : RingFrobData F3⟮X⟯ 3 1 where

instance : Fact (Nat.card F3 = 3 ^ 1) := ⟨by simp⟩

--TODO: move
noncomputable def _root_.AdjoinRoot.lift' {R S : Type*} [CommRing R] {f : Polynomial R} [Ring S]
    (i : R →+* S) (x : S) (hc : ∀ r, Commute (i r) x)
    (h : f.eval₂ i x = 0) : AdjoinRoot f →+* S := by
  apply Ideal.Quotient.lift _ (eval₂RingHom' i x hc)
  intro g hg
  rcases Ideal.mem_span_singleton.1 hg with ⟨y, hy⟩
  simp_all [map_mul]

theorem _root_.AdjoinRoot.lift'_mk {R S : Type*} [CommRing R] {f : Polynomial R} [Ring S]
    {i : R →+* S} {a : S} (hc : ∀ r, Commute (i r) a) (h : Polynomial.eval₂ i a f = 0)
    (g : Polynomial R) :
    (AdjoinRoot.lift' i a hc h) ((AdjoinRoot.mk f) g) = Polynomial.eval₂ i a g := rfl

theorem _root_.AdjoinRoot.lift'_of {R S : Type*} [CommRing R] {f : Polynomial R} [Ring S]
    {i : R →+* S} {a : S} (hc : ∀ r, Commute (i r) a)
    (h : f.eval₂ i a = 0) {x : R} : AdjoinRoot.lift' i a hc h x = i x := by
  rw [← AdjoinRoot.mk_C x, AdjoinRoot.lift'_mk, eval₂_C]

@[simps!]
noncomputable def _root_.AdjoinRoot.liftAlgHom' {R S T : Type*} [CommRing R] [CommRing S] [Ring T]
    [Algebra R S] [Algebra R T] (p : Polynomial S) (i : S →ₐ[R] T) (x : T)
    (hc : ∀ r, Commute (i r) x) (h : p.eval₂ i x = 0) : AdjoinRoot p →ₐ[R] T where
  __ :=  _root_.AdjoinRoot.lift' i _ hc h
  commutes' r := by
    simp only [AdjoinRoot.algebraMap_eq', OneHom.toFun_eq_coe, RingHom.coe_comp]
    erw [AdjoinRoot.lift'_of hc h] --TODO: remove erw
    simp

-- TODO: move
open Algebra in
@[simps!]
noncomputable def _root_.Algebra.adjoin.liftSingleton' (F : Type*) [Field F] {S T : Type*}
    [CommRing S] [Ring T] [Algebra F S] [Algebra F T] (i : F →ₐ[F] T) (x : S) (y : T)
    (hc : ∀ r, Commute (i r) y) (h : eval₂ i y (minpoly F x) = 0) :
    F[x] →ₐ[F] T :=
  (AdjoinRoot.liftAlgHom' (minpoly F x) i y hc h).comp
    (AlgEquiv.adjoinSingletonEquivAdjoinRootMinpoly F x).toAlgHom

noncomputable def foo' : F3 →ₐ[F3] SkewPolynomial F3⟮X⟯ where
  __ := algebraMap F3 (SkewPolynomial F3⟮X⟯)
  commutes' r := by simp

noncomputable def foo : A →ₐ[F3] SkewPolynomial F3⟮X⟯ := by
  apply Algebra.adjoin.liftSingleton' _ foo' _ (-SkewPolynomial.X + SkewPolynomial.C poly_inv)
  · intro r
    sorry
    -- simp only [foo', AlgHom.coe_mk, SkewPolynomial.algebraMap_apply, algebraMap_eq_C,
    --   commute_iff_eq, mul_add, ← SkewPolynomial.C_mul, add_mul, mul_comm poly_inv, add_left_inj,
    --   mul_neg, neg_mul, SkewPolynomial.X_mul, map_zero, SkewPolynomial.sum_C_index,
    --   SkewPolynomial.monomial_zero_left, neg_inj, mul_eq_mul_right_iff, SkewPolynomial.C_inj]
    -- have : SkewPolynomial.φ (RatFunc.C r) = (RatFunc.C r) ^ 3 := rfl -- Do we have a lemma?
    -- have h3 : RatFunc.C r ^ 3 = RatFunc.C (r ^ 3) := by simp [pow_three]
    -- simp [this, h3, ZMod.pow_card]
  · --simp only [foo', AlgHom.coe_ringHom_mk, poly_inv, coePolynomial_eq_algebraMap, algebraMap_X]
    sorry

open Algebra in
noncomputable def φDM : DrinfeldModule A (RatFunc F3) F3 (p.valuation F3⟮X⟯) where
  toAlgHom    := foo
  coeff_zero' := by
    ext a
    obtain ⟨p, hp⟩ := Algebra.adjoin_eq_exists_aeval F3 poly_inv a
    have ha : a = ⟨(aeval poly_inv) p, Polynomial.aeval_mem_adjoin_singleton F3 _⟩ := by simp [hp]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.toMonoidHom_eq_coe, AlgHom.toRingHom_toMonoidHom,
      OneHom.toFun_eq_coe, MonoidHom.toOneHom_coe, MonoidHom.coe_coe, ha, Function.comp_apply,
      Subalgebra.algebraMap_apply]
    induction p using Polynomial.induction_on with
    | C =>
      simp only [aeval_C, algebraMap_eq_C]
      simp [foo, foo', adjoin.liftSingleton']
      sorry
    | add => sorry
    | monomial => sorry
  nontrivial  := by
    -- simp only [foo, coePolynomial_eq_algebraMap, algebraMap_X, AlgHom.toRingHom_eq_coe,
    --   RingHom.toMonoidHom_eq_coe, OneHom.toFun_eq_coe, MonoidHom.toOneHom_coe, MonoidHom.coe_coe,
    --   RingHom.coe_coe, AddMonoidHom.coe_comp, AddMonoidHom.coe_coe, ne_eq, funext_iff,
    --   Function.comp_apply, Subalgebra.algebraMap_apply, Subtype.forall, not_forall]
    -- refine ⟨poly_inv, by sorry, ?_⟩
    -- simp only [foo']
    sorry

end Example

end DrinfeldModule
