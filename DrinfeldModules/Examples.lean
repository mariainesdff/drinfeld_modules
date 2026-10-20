/-
Copyright (c) 2026 María Inés de Frutos-Fernández, Xavier Généreux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: María Inés de Frutos-Fernández, Xavier Généreux
-/
import DrinfeldModules.CoeffRing.Pole
import DrinfeldModules.ForMathlib.Algebra.SkewPolynomial.AlgebraMap
import DrinfeldModules.ForMathlib.Algebra.SkewPolynomial.Degree.Aeval
import DrinfeldModules.ForMathlib.FieldTheory.RatFunc.Valuation
import DrinfeldModules.Rank
import DrinfeldModules.Tactic.ComputeDegree
import DrinfeldModules.Tactic.SkewPoly.SkewNF

/-! # Examples of Drinfeld Modules

We implement several examples of Drinfeld modules. A `k[X]`-Drinfeld module is determined
by the image `φ_X` of `X` in the skew polynomial ring `k{τ}`. Moreover, we show in
`rank_eq_natDegree` that the rank of the Drinfeld module is equal to the degree of `φ_X`.

For instance:

- The Carlitz module is the `k[X]`-Drinfeld module sending `X` to the polynomial `τ + X`,
where `τ` denotes the variable in the skew polynomial ring `k{τ}`.

- The `k`-algebra map from `k[X]` to `k{τ}` sending `X` to `τ ^ 3 + 2 * τ + X` gives
rise to a Drinfeld module of rank `3`.

However, the construction of Drinfeld modules over a general coefficient ring `A` is
nontrivial, since `A` will usually be determined by several generators and relations, and
the algebraic relations among the generators need to be preserved under the algebra map to
the noncommutative ring `k{τ}`. We formalize two such examples:

- First, we let `F` be the function field of the elliptic curve `C` over `𝔽₂` given by
`y ^ 2 + y = x ^ 3 + x + 1` and let `v` be the valuation at infinity on `F`, whose
corresponding coefficient ring is isomorphic to the affine coordinate ring `A` of `C`, which is
generated over `k` by two generators `x, y` related by the equation `y ^ 2 + y = x ^ 3 + x + 1`.
Then we show that the `k`-algebra map from `A` to `k{τ}` sending `x` to
`τ ^ 2 + (x ^ 2 + x) * τ + x` and `y` to
`τ ^ 3 + (x ^ 4 + x ^ 2 + x) * τ ^ 2 + (x ^ 3 + x + 1) * τ + y` is an `A`-Drinfeld module of
rank `1`.

-TODO: add adic example.

## References

- TODO: add references

-/

namespace DrinfeldModule

universe u

open RatFunc Valuation

/-! ## `Fq[X]`-Drinfeld modules  -/
namespace Polynomial

open _root_.Polynomial

variable (R Fq : Type u) {p k : ℕ} [CommRing R] [RingFrobData R p k]
  [CharP R p] [Fact (Nat.Prime p)] [Field Fq] [Finite Fq] [h_card : Fact (Nat.card Fq = p ^ k)]
  [Algebra Fq R] [Algebra Fq[X] R] [DecidableEq Fq⟮X⟯]

instance : IsCoeffRing Fq (inftyValuation Fq) Fq[X] := isCoeffRing_polynomial Fq

open Algebra

variable [Module.Finite Fq[coeffRing.pole Fq (inftyValuation Fq)]
  (integralClosure Fq[coeffRing.pole Fq (inftyValuation Fq)] Fq⟮X⟯)] in--TODO: keep consistent
/-- The rank of a Drinfeld module `ϕ` over `Fq[X]` is the `τ`-degree of `ϕ_X`
  [Papikian, Remark 3.2.4]. -/ -- TODO: update reference
lemma rank_eq_natDegree [∀ x : Fq⟮X⟯, Module.Finite Fq[x] (integralClosure Fq[x] Fq⟮X⟯)]
    [DecidableEq (SkewPolynomial R)] [IsDomain R]
    (ϕ : DrinfeldModule Fq[X] R Fq (inftyValuation Fq)) :
    ϕ.rank = (ϕ X).natDegree := by
  have h := ϕ.deg_tau_valuation_eq_valuation_pow_rank X
  have hX : ϕ X ≠ 0 := fun h0 ↦ Polynomial.X_ne_zero (ϕ.injective (by rw [h0, map_zero]))
  simp_all [degree_inftyValuation_eq_one]

variable [IsScalarTower Fq Fq[X] R]

/-- Notation for the variable of the skew polynomial ring over `R`. -/
noncomputable abbrev τ := SkewPolynomial.X (R := R)
/-- Notation for the image of `X : Fq[X]` in `R{τ}`. -/
noncomputable abbrev x := SkewPolynomial.C (algebraMap Fq[X] R Polynomial.X)

section Carlitz

/-- The Carlitz module is the `Fq[x]`-Drinfeld module sending `x` to `τ + x`. -/
noncomputable def carlitz [Nontrivial R] : DrinfeldModule Fq[X] R Fq (inftyValuation Fq) where
  toAlgHom := Polynomial.aeval (τ R + x R Fq)
  coeff_zero' := by
    ext p
    induction p using Polynomial.induction_on with
    | C => simp_all [C_eq_algebraMap, ← IsScalarTower.algebraMap_apply]
    | add p q hp hq => simp [← hp, ← hq]
    | monomial n a h => simp_all [pow_succ, ← mul_assoc]
  nontrivial  := by
    have hX : ¬ (aeval (τ R + x R Fq)) (X : Fq[X]) = x R Fq := by simp [SkewPolynomial.X_ne_zero]
    rw [Ne, funext_iff]
    contrapose! hX
    aesop

@[simp]
theorem carlitz_apply [Nontrivial R] (f : Fq[X]) : carlitz R Fq f = f.aeval (τ R + x R Fq) := rfl

lemma carlitz_natDegree [Nontrivial R] [NoZeroDivisors R] (f : Fq[X]) :
    (carlitz R Fq f).natDegree = f.natDegree := by
  simp

variable [Module.Finite Fq[coeffRing.pole Fq (inftyValuation Fq)]
  (integralClosure Fq[coeffRing.pole Fq (inftyValuation Fq)] Fq⟮X⟯)] in--TODO: keep consistent
/-- The Carlitz module has rank one. -/
lemma rank_carlitz_eq_one [∀ x : Fq⟮X⟯, Module.Finite Fq[x] (integralClosure Fq[x] Fq⟮X⟯)]
    [DecidableEq (SkewPolynomial R)] [IsDomain R] :
    (carlitz R Fq).rank = 1 := by
  rw [rank_eq_natDegree, carlitz_natDegree, natDegree_X]

end Carlitz

section RankThree

private lemma natDegree_ex [Nontrivial R] : (τ R ^ 3 + 2 * τ R).natDegree = 3 := by
  compute_skew_degree!
  · simp [SkewPolynomial.coeff_X]
  · simp [le_trans SkewPolynomial.natDegree_mul_le]

/-- A Drinfeld `Fq[X]`-module sending `X` to the skew polynomial `τ ^ 3 + 2 * τ + X` -/
noncomputable def rankThreeEx [Nontrivial R] : DrinfeldModule Fq[X] R Fq (inftyValuation Fq) where
  toAlgHom := Polynomial.aeval (τ R ^ 3 + 2 * τ R + x R Fq)
  coeff_zero' := by
    ext p
    induction p using Polynomial.induction_on with
    | C => simp_all [C_eq_algebraMap, ← IsScalarTower.algebraMap_apply]
    | add p q hp hq => simp [← hp, ← hq]
    | monomial n a h => simp_all [pow_succ, ← mul_assoc]
  nontrivial  := by
    have hX : ¬ (aeval (τ R ^ 3 + 2 * τ R + x R Fq)) (X : Fq[X]) =  x R Fq := by
      have h3 := natDegree_ex R
      simp only [aeval_X, add_eq_right]
      exact SkewPolynomial.ne_zero_of_natDegree_gt (n := 0) (by omega)
    rw [Ne, funext_iff]
    contrapose! hX
    aesop

@[simp]
theorem rankThreeEx_apply [Nontrivial R] (f : Fq[X]) :
    rankThreeEx R Fq f = f.aeval (τ R ^ 3 + 2 * τ R + x R Fq) := rfl

lemma rankThreeEx_natDegree [Nontrivial R] [NoZeroDivisors R] (f : Fq[X]) :
    (rankThreeEx R Fq f).natDegree = 3 * f.natDegree := by
  simp [natDegree_ex, mul_comm 3]

variable [Module.Finite Fq[coeffRing.pole Fq (inftyValuation Fq)]
  (integralClosure Fq[coeffRing.pole Fq (inftyValuation Fq)] Fq⟮X⟯)] in--TODO: keep consistent
/-- The Drinfeld module `rankThreeEx` has rank three. -/
lemma rank_rankThreeEx_eq_three [∀ x : Fq⟮X⟯, Module.Finite Fq[x] (integralClosure Fq[x] Fq⟮X⟯)]
    [DecidableEq (SkewPolynomial R)] [IsDomain R] :
    (rankThreeEx R Fq).rank = 3 := by
  rw [rank_eq_natDegree, rankThreeEx_natDegree, natDegree_X]

end RankThree

end Polynomial

/-! ## Drinfeld modules over the coefficient ring of an adic place of `Fq⟮X⟯`. -/

section AdicPlace

open Algebra IsDedekindDomain HeightOneSpectrum _root_.Polynomial WithZero

variable {R Fq : Type u} {p k : ℕ} [CommRing R] [RingFrobData R p k]
  [CharP R p] [Fact (Nat.Prime p)] [Field Fq] [Finite Fq] [h_card : Fact (Nat.card Fq = p ^ k)]
  [Algebra Fq R] [∀ x : Fq⟮X⟯, Module.Finite Fq[x] (integralClosure Fq[x] Fq⟮X⟯)]
  [DecidableEq (SkewPolynomial R)] [IsDomain R]

lemma natDegree_apply_adicPole (P : HeightOneSpectrum Fq[X])
    [Module.Finite ↥Fq[coeffRing.pole Fq (valuation Fq⟮X⟯ P)]
      ↥(integralClosure (↥Fq[coeffRing.pole Fq (valuation Fq⟮X⟯ P)]) Fq⟮X⟯)] --TODO: keep consistent
    {f : Fq[X]}
    (hf : Ideal.span {f} = P.asIdeal) [Algebra (coeffRing Fq (P.valuation Fq⟮X⟯)) R]
    (ϕ : DrinfeldModule (coeffRing Fq (P.valuation Fq⟮X⟯)) R Fq (P.valuation Fq⟮X⟯)) :
    (ϕ (adicPole P hf)).natDegree = ϕ.rank * (P.valuation Fq⟮X⟯).degree Fq := by
  have h := ϕ.deg_tau_valuation_eq_valuation_pow_rank (adicPole P hf)
  have hne : ϕ (adicPole P hf) ≠ 0 :=
    fun h0 ↦ adicPole_ne_zero P hf (ϕ.injective (by rw [h0, map_zero]))
  simp_all [adicValuation_inv_algebraMap P hf]
  norm_cast at h

/-- Let `f` be an irreducible polynomial in `Fq[X]`. The rank of a Drinfeld module over the
coefficient ring with respect to the valuation associated to `f` as infinity satisfies
`(ϕ (1 / f)).natDegree = ϕ.rank * f.natDegree`.

Note: Compare with `rank_eq_natDegree` -/
lemma natDegree_apply_adicPole_of_span_eq (P : HeightOneSpectrum Fq[X])
   [Module.Finite ↥Fq[coeffRing.pole Fq (valuation Fq⟮X⟯ P)]
      ↥(integralClosure (↥Fq[coeffRing.pole Fq (valuation Fq⟮X⟯ P)]) Fq⟮X⟯)] --TODO: keep consistent
    {f : Fq[X]} (hf : Ideal.span {f} = P.asIdeal) [Algebra (coeffRing Fq (P.valuation Fq⟮X⟯)) R]
    (ϕ : DrinfeldModule (coeffRing Fq (P.valuation Fq⟮X⟯)) R Fq (P.valuation Fq⟮X⟯)) :
    (ϕ (adicPole P hf)).natDegree = ϕ.rank * f.natDegree := by
  rw [natDegree_apply_adicPole P hf, (finrank_quotient_eq_degree P).symm, ← hf,
    finrank_quotient_span_eq_natDegree]

end AdicPlace

/-! ## A Drinfeld module over an elliptic curve
In this section we construct a Drinfeld module over the affine coordinate ring `A` of the
elliptic curve `C` over `𝔽₂` given by the equation `y + 2 + y = x^3 + x + 1`.
See `Examples.EllipticCurve.isCoeffRing_A` for a proof that `A` is a coefficient ring for the
unique place at infinity of the function field of `C`. -/

namespace EllipticCurve

noncomputable section

open Examples EllipticCurve _root_.Polynomial


instance : Fact (Nat.card k = 2 ^ 1) := ⟨by simp⟩

/-- Notation for the variable of the skew polynomial ring over `R`. -/
abbrev τ := SkewPolynomial.X (R := F)

section RingFrobData

variable [RingFrobData F 2 1]

/-- The image of `x` under the Drinfeld module `φ`. -/
def φx' : SkewPolynomial F := τ ^ 2 + (x' ^ 2 + x') • τ + SkewPolynomial.C x'

/-- The image of `y` under the Drinfeld module `φ`. -/
def φβ : SkewPolynomial F :=
  τ ^ 3 + (x' ^ 4 + x' ^ 2 + x') • τ ^ 2 + (x' ^ 3 + x' + 1) • τ + SkewPolynomial.C β

lemma natDegree_φβ : SkewPolynomial.natDegree φβ = 3  := by
  simp only [φβ, τ]
  compute_skew_degree!
  simp [SkewPolynomial.coeff_X]

lemma φβ_ne_zero : φβ ≠ 0 := by
  by_contra h
  have h3 := natDegree_φβ
  aesop

lemma degree_φβ : SkewPolynomial.degree φβ = 3  := by
  simp [SkewPolynomial.degree_eq_natDegree φβ_ne_zero, natDegree_φβ]

/-- The auxiliary `k`-algebra map from `k[X]` to `F{τ}` sending `X` to `φ_x'`. -/
def φ' : k[X] →ₐ[k] SkewPolynomial F := Polynomial.aeval φx'

lemma φ'_x : φ' x = (τ ^ 2 + (x' ^ 2 + x') • τ + SkewPolynomial.C x') := by
  simp [φ', φx']

lemma φ'_poly : φ' (x ^ 3 + x + 1) = φβ ^ 2 + φβ := by
  simp only [map_add, map_pow, φ'_x, map_one, φβ]
  skew_poly [β_root]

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
    simp [φ', φx', x', ← AdjoinRoot.algebraMap_eq, ← IsScalarTower.algebraMap_apply]

lemma commute_φ'_x_φβ : Commute (φ' x) φβ := by
  rw [φ'_x, φβ]
  skew_poly [β_root]

lemma commute_φβ (p : k[X]) : Commute (φ' p) φβ := by
  induction p using Polynomial.induction_on with
  | C c =>
    have : (algebraMap k F) c = (algebraMap k F) c ^ 2 := by simp [← map_pow]
    simp only [φ', aeval_C, SkewPolynomial.algebraMap_apply, commute_iff_eq, φβ]
    skew_poly_nf -- Could we extend `skew_poly` to handle these side goals?
    grind
  | add p q hp hq =>
    simp only [map_add]
    exact Commute.add_left hp hq
  | monomial n c h =>
    simp only [map_mul, map_pow] at h
    simp only [pow_add, pow_one, map_mul, map_pow, ← mul_assoc]
    exact Commute.mul_left h commute_φ'_x_φβ

/-- The `k`-algebra map from `A` to `F{τ}` sending `x` to `φ_x'` and `y` to `φβ`. -/
def φ : A →ₐ[k] SkewPolynomial F := by
  apply AdjoinRoot.liftAlgHom' _ φ' φβ _ commute_φβ
  simp only [eval₂_add, eval₂_X_pow, eval₂_X, ← φ'_poly, x, eval₂_C, RingHom.coe_coe, ← map_add]
  ring_nf
  simp [CharTwo.two_eq_zero]

@[simp]
lemma φ_α : φ α = φβ := by simp [φ, AdjoinRoot.liftAlgHom'_root]

@[simp]
lemma φ_of (p : k[X]) : φ (AdjoinRoot.of f p) = φ' p := by
  simp [φ, AdjoinRoot.liftAlgHom'_of]

/-- The Drinfeld `A`-module with underlying map `φ`. -/
def φDM [DecidableEq k⟮X⟯] : DrinfeldModule A F k v where
    toAlgHom    := φ
    coeff_zero' := by
      ext z
      obtain ⟨p, q, rfl⟩ := exists_linearComb_A z
      simp only [AlgHom.toRingHom_eq_coe, RingHom.toMonoidHom_eq_coe, AlgHom.toRingHom_toMonoidHom,
        OneHom.toFun_eq_coe, MonoidHom.toOneHom_coe, MonoidHom.coe_coe, Function.comp_apply,
        map_add, φ_of, map_mul, φ_α, SkewPolynomial.coeff_add, SkewPolynomial.mul_coeff_zero,
        algebraMap_A_F_α, φ'_coeff_zero]
      simp [φβ]
    nontrivial  := by
      simp only [AlgHom.toRingHom_eq_coe, RingHom.toMonoidHom_eq_coe, AlgHom.toRingHom_toMonoidHom,
        OneHom.toFun_eq_coe, MonoidHom.toOneHom_coe, MonoidHom.coe_coe, AddMonoidHom.coe_comp,
        AddMonoidHom.coe_coe, ne_eq, funext_iff, Function.comp_apply, not_forall]
      use α
      rw [φ_α]
      have := degree_φβ
      have : SkewPolynomial.degree (SkewPolynomial.C ((algebraMap A F) α)) = 0 :=
        SkewPolynomial.degree_C (by simp [β_ne_zero])
      aesop

@[simp]
theorem φDM_apply [DecidableEq k⟮X⟯] (z : A) : φDM z = φ z := rfl

lemma φDM_α_natDegree [DecidableEq k⟮X⟯] : (φDM α).natDegree = 3 := by
  simp [φDM_apply, natDegree_φβ]

instance : IsScalarTower k A F := by
  apply IsScalarTower.of_algebraMap_eq (fun c ↦ ?_)
  rw [IsScalarTower.algebraMap_apply k k[X], IsScalarTower.algebraMap_apply k k[X] A,
    ← IsScalarTower.algebraMap_apply k[X] A F]

end RingFrobData

open Algebra WithZero

lemma v_u [DecidableEq k⟮X⟯] : v (x'/β) = exp (-1) := by
  simp [v_x', v_β]
  field_simp
  simp [← WithZero.exp_add]

instance [DecidableEq k⟮X⟯] : v.IsRankOneDiscrete := by
  have : v.IsNontrivial := ⟨β, by simp [v_β]⟩
  infer_instance

lemma v_normalized [DecidableEq k⟮X⟯] : v.normalized = v := normalized_eq_self ⟨x'/β, v_u⟩

lemma span_le_comap : Ideal.span {x ^ 3 + x + 1} ≤
    Ideal.comap (↑(AdjoinRoot.ofAlgHom k f)) (Ideal.span {α}) := by
  intro p hp
  simp only [Ideal.mem_span_singleton, dvd_iff_exists_eq_mul_left, Ideal.mem_comap,
    AdjoinRoot.coe_ofAlgHom] at hp ⊢
  obtain ⟨q, rfl⟩ := hp
  use q * (α + 1)
  have : (α + 1) * α = x ^ 3 + x + 1 := by simp [← α_root]; ring
  simp [mul_assoc, this]

/-- The `k`-algebra map from `k[X]/(X ^ 3 + X + 1)` to `A/(α)` induced by `ofAlgHom k f`. -/
def quotientMap : (k[X] ⧸ Ideal.span {x ^ 3 + x + 1}) →ₐ[k] A ⧸ Ideal.span {α} :=
  Ideal.quotientMapₐ (Ideal.span {α}) (AdjoinRoot.ofAlgHom k f) span_le_comap

/-- The `k`-algebra isomorphism from `k[X]/(X ^ 3 + X + 1)` to `A/(α)` induced by `ofAlgHom k f`. -/
def quotientEquiv : (k[X] ⧸ Ideal.span {x ^ 3 + x + 1}) ≃ₐ[k] (A ⧸ Ideal.span {α}) := by
  refine AlgEquiv.ofBijective quotientMap ⟨?_, fun s ↦ ?_⟩
  · intro p q hpq
    simp only [quotientMap] at hpq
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
    exact ⟨a, by simp [quotientMap]⟩

lemma finrank_quotient_span_cubic : Module.finrank k (k[X] ⧸ Ideal.span {x ^ 3 + x + 1}) = 3 := by
  simp only [finrank_quotient_span_eq_natDegree, x]
  compute_degree
  exact one_ne_zero

open Algebra in
lemma v_degree [DecidableEq k⟮X⟯] [∀ (t : F), Module.Finite k[t] (integralClosure (k[t]) F)] :
    v.degree k = 1 := by
  have hα0 : ((algebraMap (AdjoinRoot f) F) α) ≠ 0 := by simp [β_ne_zero]
  have h := IsCoeffRing.log_normalized_mul_degree_eq_finrank_quotient (Fq := k) (v := v) hα0
  have hr : Module.finrank k (A⧸ Ideal.span {α}) = 3 := by
    rw [← finrank_quotient_span_cubic, (quotientEquiv.symm).toLinearEquiv.finrank_eq ]
  simpa [v_normalized, algebraMap_A_F_α, v_β, hr] using h

/-- The Drinfeld module `φDM` has rank one. -/
lemma rank_φDM_eq_one [DecidableEq k⟮X⟯] [RingFrobData F 2 1]
    [∀ (t : F), Module.Finite k[t] (integralClosure (k[t]) F)]
    [Module.Finite ↥k[coeffRing.pole k v] ↥(integralClosure (↥k[coeffRing.pole k v]) F)] :
    --TODO: keep consistent
    φDM.rank = 1 := by
  have hdegv : v.degree k = 1 := v_degree
  have hvα : v.normalized ((algebraMap A F) α) = exp 3 := by
    rw [algebraMap_A_F_α, v_normalized, v_β]
  have hφα : φDM.deg_tau_valuation' α = exp 3 := by
    rw [φDM.deg_tau_valuation'_apply_of_ne_zero (by simp [φβ_ne_zero])]
    simp [natDegree_φβ]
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
