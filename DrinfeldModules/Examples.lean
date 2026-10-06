/-
Copyright (c) 2026 María Inés de Frutos-Fernández, Xavier Généreux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: María Inés de Frutos-Fernández, Xavier Généreux
-/
import DrinfeldModules.CoeffRing.Pole
import DrinfeldModules.ForMathlib.Algebra.SkewPolynomial.AlgebraMap
import DrinfeldModules.ForMathlib.Algebra.SkewPolynomial.Degree.Aeval
import DrinfeldModules.Rank
import DrinfeldModules.Tactic.ComputeDegree
import DrinfeldModules.Tactic.SkewPoly.SkewNF

/-! # Examples of Drinfeld Modules

- Currently contains the Carlitz module.

-TODO: add examples of higher rank and or genus.
-/

namespace DrinfeldModule

universe u

open RatFunc Valuation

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

open Polynomial in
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

open Algebra Polynomial in
lemma degree_inftyValuation_eq_one [Finite F]
    [∀ y : F⟮X⟯, Module.Finite F[y] (integralClosure F[y] F⟮X⟯)] :
    (inftyValuation F).degree F = 1 := by
  have hcr : IsCoeffRing F (inftyValuation F) F[X] := isCoeffRing_polynomial F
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

open Algebra IsDedekindDomain HeightOneSpectrum Polynomial WithZero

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

open Polynomial

variable (R Fq : Type u) {p k : ℕ} [CommRing R] [RingFrobData R p k]
  [CharP R p] [Fact (Nat.Prime p)] [Field Fq] [Finite Fq] [h_card : Fact (Nat.card Fq = p ^ k)]
  [Algebra Fq R] [Algebra Fq[X] R] [DecidableEq (RatFunc Fq)]

instance : IsCoeffRing Fq (inftyValuation Fq) Fq[X] := isCoeffRing_polynomial Fq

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

section EllipticCurve -- TODO: namespace

noncomputable section

open _root_.Examples EllipticCurve Polynomial

variable [RingFrobData F 2 1]

instance : Fact (Nat.card k = 2 ^ 1) := ⟨by simp⟩

abbrev τ := SkewPolynomial.X (R := F)

def φ_x' : SkewPolynomial F := τ ^ 2 + (x' ^ 2 + x') • τ + SkewPolynomial.C x'

def φ_β : SkewPolynomial F :=
  τ ^ 3 + (x' ^ 4 + x' ^ 2 + x') • τ ^ 2 + (x' ^ 3 + x' + 1) • τ + SkewPolynomial.C β

lemma natDegree_φ_β : SkewPolynomial.natDegree φ_β = 3  := by
  simp only [φ_β, τ]
  compute_skew_degree!
  simp [SkewPolynomial.coeff_X]

lemma φ_β_ne_zero : φ_β ≠ 0 := by
  by_contra h
  have h3 := natDegree_φ_β
  aesop

lemma degree_φ_β : SkewPolynomial.degree φ_β = 3  := by
  simp [SkewPolynomial.degree_eq_natDegree φ_β_ne_zero, natDegree_φ_β]

def φ' : k[X] →ₐ[k] SkewPolynomial F :=
  Polynomial.aeval (τ ^ 2 + (x' ^ 2 + x') • τ + SkewPolynomial.C x')

lemma φ'_x : φ' x = (τ ^ 2 + (x' ^ 2 + x') • τ + SkewPolynomial.C x') := by
  simp [φ']

lemma φ'_poly : φ' (x ^ 3 + x + 1) = φ_β ^ 2 + φ_β := by
  simp only [map_add, map_pow, φ'_x, map_one, φ_β]
  skew_poly [β_root]
  -- This will be very painful. It suggests that to work with concrete examples, we will
  -- need automation for SkewPolynomial (e.g., analogues of `polynomial`, `monicity`,
  --`compute_degree`, and a tactic to move all `τ` to the right in a product).

lemma φ'_coeff_zero (p : k[X]) :
    (φ' p).coeff 0 = algebraMap A F (AdjoinRoot.of f p) := by
  induction p using Polynomial.induction_on with
  | C c =>
    simp [φ', ← IsScalarTower.algebraMap_apply, ← AdjoinRoot.algebraMap_eq,
      Polynomial.C_eq_algebraMap]
  | add p q hp hq => simp [hp, hq]
  | monomial n c h =>
    simp only [map_mul, map_pow, SkewPolynomial.mul_coeff_zero, pow_add, pow_one,
      ← mul_assoc] at h ⊢
    simp [h]
    ring_nf
    left
    simp [φ', x', ← AdjoinRoot.algebraMap_eq, ← IsScalarTower.algebraMap_apply]

lemma commute_φ'_x_φ_β : Commute (φ' x) φ_β := by
  rw [φ'_x, φ_β]
  skew_poly [β_root]

lemma commute_φ_β (p : k[X]) : Commute (φ' p) φ_β := by
  induction p using Polynomial.induction_on with
  | C c =>
    have : (algebraMap k F) c = (algebraMap k F) c ^ 2 := by simp [← map_pow]
    simp only [φ', aeval_C, SkewPolynomial.algebraMap_apply, commute_iff_eq, φ_β]
    skew_poly_nf -- Could we extend `skew_poly` to handle these side goals?
    grind
  | add p q hp hq =>
    simp only [map_add]
    exact Commute.add_left hp hq
  | monomial n c h =>
    simp only [map_mul, map_pow] at h
    simp only [pow_add, pow_one, map_mul, map_pow, ← mul_assoc]
    exact Commute.mul_left h commute_φ'_x_φ_β

def φ : A →ₐ[k] SkewPolynomial F := by
  apply AdjoinRoot.liftAlgHom' _ φ' φ_β _ commute_φ_β
  simp only [eval₂_add, eval₂_X_pow, eval₂_X, ← φ'_poly, x, eval₂_C, RingHom.coe_coe, ← map_add]
  ring_nf
  simp [CharTwo.two_eq_zero]

@[simp]
lemma φ_α : φ α = φ_β := by simp [φ, AdjoinRoot.liftAlgHom'_root]

@[simp]
lemma φ_of (p : k[X]) : φ (AdjoinRoot.of f p) = φ' p := by
  simp [φ, AdjoinRoot.liftAlgHom'_of]

def φDM [DecidableEq k⟮X⟯] : DrinfeldModule A F k v where
    toAlgHom    := φ
    coeff_zero' := by
      ext z
      obtain ⟨p, q, rfl⟩ := exists_linearComb_A z
      simp only [AlgHom.toRingHom_eq_coe, RingHom.toMonoidHom_eq_coe, AlgHom.toRingHom_toMonoidHom,
        OneHom.toFun_eq_coe, MonoidHom.toOneHom_coe, MonoidHom.coe_coe, Function.comp_apply,
        map_add, φ_of, map_mul, φ_α, SkewPolynomial.coeff_add, SkewPolynomial.mul_coeff_zero,
        algebraMap_A_F_α, φ'_coeff_zero]
      simp [φ_β]
    nontrivial  := by
      simp only [AlgHom.toRingHom_eq_coe, RingHom.toMonoidHom_eq_coe, AlgHom.toRingHom_toMonoidHom,
        OneHom.toFun_eq_coe, MonoidHom.toOneHom_coe, MonoidHom.coe_coe, AddMonoidHom.coe_comp,
        AddMonoidHom.coe_coe, ne_eq, funext_iff, Function.comp_apply, not_forall]
      use α
      rw [φ_α]
      have := degree_φ_β
      have : SkewPolynomial.degree (SkewPolynomial.C ((algebraMap A F) α)) = 0 :=
        SkewPolynomial.degree_C (by simp [β_ne_zero])
      aesop

@[simp]
theorem φDM_apply [DecidableEq k⟮X⟯] (z : A) : φDM z = φ z := rfl

lemma φDM_α_natDegree [DecidableEq k⟮X⟯] : (φDM α).natDegree = 3 := by
  simp [φDM_apply, natDegree_φ_β]

instance : IsScalarTower k A F := by
  apply IsScalarTower.of_algebraMap_eq (fun c ↦ ?_)
  rw [IsScalarTower.algebraMap_apply k k[X], IsScalarTower.algebraMap_apply k k[X] A,
    ← IsScalarTower.algebraMap_apply k[X] A F]

open Algebra WithZero

omit [RingFrobData F 2 1] in
lemma v_u [DecidableEq k⟮X⟯] : v (x'/β) = exp (-1) := by
  simp [v_x', v_β]
  field_simp
  simp [← WithZero.exp_add]

omit [RingFrobData F 2 1] in
instance [DecidableEq k⟮X⟯] : v.IsRankOneDiscrete := by
  have : v.IsNontrivial := ⟨β, by simp [v_β]⟩
  infer_instance

omit [RingFrobData F 2 1] in
lemma v_normalized [DecidableEq k⟮X⟯] : v.normalized = v := normalized_eq_self ⟨x'/β, v_u⟩

omit [RingFrobData F 2 1] in
lemma span_le_comap : Ideal.span {x ^ 3 + x + 1} ≤
    Ideal.comap (↑(AdjoinRoot.ofAlgHom k f)) (Ideal.span {α}) := by
  intro p hp
  simp only [Ideal.mem_span_singleton, dvd_iff_exists_eq_mul_left, Ideal.mem_comap,
    AdjoinRoot.coe_ofAlgHom] at hp ⊢
  obtain ⟨q, rfl⟩ := hp
  use q * (α + 1)
  have : (α + 1) * α = x ^ 3 + x + 1 := by simp [← α_root]; ring
  simp [mul_assoc, this]

omit [RingFrobData F 2 1] in
def bar : (k[X] ⧸ Ideal.span {x ^ 3 + x + 1}) →ₐ[k] A ⧸ Ideal.span {α} :=
  Ideal.quotientMapₐ (Ideal.span {α}) (AdjoinRoot.ofAlgHom k f) span_le_comap

omit [RingFrobData F 2 1] in
lemma _root_.A.ext_iff (a b c d : k[X]) : a + b * α = c + d * α ↔ a = c ∧ b = d := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp_all⟩
  have hli : LinearIndependent k[X] ![1, α] := by
    have h : LinearIndependent k[X] powerBasis_A.basis := powerBasis_A.basis.linearIndependent
    simp only [PowerBasis.coe_basis, linearIndependent_iff, Nat.succ_eq_add_one,
      Nat.reduceAdd] at h ⊢
    intro l hl
    simp only [Finsupp.linearCombination_apply] at hl
    have h0 : (l.sum fun i a ↦ a • powerBasis_A.gen ^ (i : ℕ)) = 0 := by
      rw [powerBasis_A_gen]
      convert! hl with n x
      fin_cases n <;> simp
    specialize h (l.equivCongrLeft (finCongr powerBasis_A_dim).symm)
    simp only [finCongr_symm, Finsupp.equivCongrLeft_apply,
      Finsupp.linearCombination_equivMapDomain] at h
    specialize h h0
    simp only [Finsupp.ext_iff, Finsupp.equivMapDomain_apply, finCongr_symm, finCongr_apply,
      Finsupp.coe_zero, Pi.zero_apply] at h
    simpa [Finsupp.ext_iff] using
      ⟨h ((finCongr powerBasis_A_dim).symm 0), h ((finCongr powerBasis_A_dim).symm 1)⟩
  exact LinearIndependent.pair_iffₛ.mp hli a b c d (by simpa [Algebra.smul_def])

omit [RingFrobData F 2 1] in
def foo : (k[X] ⧸ Ideal.span {x ^ 3 + x + 1}) ≃ₐ[k] (A ⧸ Ideal.span {α}) := by
  refine AlgEquiv.ofBijective bar ⟨?_, fun s ↦ ?_⟩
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
      obtain ⟨a, b, rfl⟩ := exists_linearComb_A c
      have : α * α = α + (x ^ 3 + x + 1 : k[X]) := by
        simp [← α_root, pow_two]; ring_nf; simp [CharTwo.two_eq_zero]
      rw [add_mul, mul_assoc, this, mul_add, ← add_assoc, ← add_mul, add_comm, hp'] at hc
      simp only [← map_add, ← map_mul, A.ext_iff] at hc
      exact ⟨b, hc.1⟩
  · obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective s
    obtain ⟨a, b, rfl⟩ := exists_linearComb_A a
    exact ⟨a, by simp [bar]⟩

omit [RingFrobData F 2 1] in
lemma fooo : Module.finrank k (k[X] ⧸ Ideal.span {x ^ 3 + x + 1}) = 3 := by
  simp only [finrank_quotient_span_eq_natDegree, x]
  compute_degree
  exact one_ne_zero

open Algebra in
omit [RingFrobData F 2 1] in
lemma v_degree [DecidableEq k⟮X⟯] [∀ (t : F), Module.Finite k[t] (integralClosure (k[t]) F)] :
    v.degree k = 1 := by
  have hα0 : ((algebraMap (AdjoinRoot f) F) α) ≠ 0 := by simp [β_ne_zero]
  have h := IsCoeffRing.log_normalized_mul_degree_eq_finrank_quotient (Fq := k) (v := v) hα0
  have hr : Module.finrank k (A⧸ Ideal.span {α}) = 3 := by
    rw [← fooo]
    exact LinearEquiv.finrank_eq (foo.symm)
  simpa [v_normalized, algebraMap_A_F_α, v_β, hr] using h

lemma rank_φDM_eq_one [DecidableEq k⟮X⟯]
    [∀ (t : F), Module.Finite k[t] (integralClosure (k[t]) F)] : φDM.rank = 1 := by
  have hdegv : v.degree k = 1 := v_degree
  have hvα : v.normalized ((algebraMap A F) α) = exp 3 := by
    rw [algebraMap_A_F_α, v_normalized, v_β ]
  have hφα : φDM.deg_tau_valuation' α = exp 3 := by
    rw [φDM.deg_tau_valuation'_apply_of_ne_zero (by simp [φ_β_ne_zero])]
    simp [natDegree_φ_β]
  have := deg_tau_valuation_eq_valuation_pow_rank φDM α
  aesop

end

end EllipticCurve

#exit

namespace Example

open Polynomial

instance : RingFrobData F3 3 1 where

instance : RingFrobData F3⟮X⟯ 3 1 where

instance : Fact (Nat.card F3 = 3 ^ 1) := ⟨by simp⟩

noncomputable def foo' : F3 →ₐ[F3] SkewPolynomial F3⟮X⟯ where
  __ := algebraMap F3 (SkewPolynomial F3⟮X⟯)
  commutes' r := by simp

noncomputable def foo : A →ₐ[F3] SkewPolynomial F3⟮X⟯ := by
  apply Algebra.adjoin.liftSingleton' _ foo' _ (-SkewPolynomial.X + SkewPolynomial.C poly_inv)
  · --intro r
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
