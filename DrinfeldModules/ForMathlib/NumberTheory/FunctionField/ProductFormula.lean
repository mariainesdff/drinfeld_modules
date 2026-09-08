/-
Copyright (c) 2026 María Inés de Frutos-Fernández, Xavier Généreux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: María Inés de Frutos-Fernández, Xavier Généreux
-/
import DrinfeldModules.ForMathlib.Algebra.BigOperators.Finprod
import DrinfeldModules.ForMathlib.Algebra.GroupWithZero.WithZero
import DrinfeldModules.ForMathlib.Data.NNReal.Basic
import DrinfeldModules.ForMathlib.FieldTheory.IntermediateField.Adjoin.Defs
import DrinfeldModules.ForMathlib.NumberTheory.FunctionField.PrimeDegreeFinite
import DrinfeldModules.ForMathlib.RingTheory.Valuation.Discrete.IsDiscreteValuationRing
import DrinfeldModules.Place.Support
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.NumberTheory.RamificationInertia.Inertia
import Mathlib.NumberTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.NumberTheory.RamificationInertia.Valuation
import Mathlib.RingTheory.RamificationInertia.Ramification

/-!
# The Product Formula for function fields

In this file we prove the product formula for function fields: for any non-zero element `x` of a
function field `K`, we have `∏ |x|ᵥ = 1` where the product runs over the equivalence classes of
discrete valuations on `K`.

The `|⬝|ᵥ` are normalized so that for a non-zero `x`, `|x|ᵥ` is equal to the norm of the
corresponding maximal ideal of the valuation subring of `v` raised to the power of the
`v`-adic valuation of `x`.

## Main Results

*

## Tags

function field, places, product formula
-/

noncomputable section

/-

Notes:
- Given that [ht : Fact (Transcendental k x)] we can show `IsDedekindDomain k[x]` and
  then `IsDedekindDomain (R k x)`.

  When #38723 is merged I will update #37723 to also include `EuclideanDomain k[x]` which
  will give us what we need.
  Question: Should Transcendental be a class?

- I have some private definitions for this file - they are just to make the proof of
  `primesOverFinsetEquivPlaceLtOne` a bit more convenient - they should not be exported.
- In general I think most of the proof should be private and the theorem (the equivalence) public.

-/

/- ### A note about assumptions

In our applications, we are missing some results to attain full generality.

1. The integral closure of a `Fq[x]` is a Dedekind domain (Krull–Akizuki).

2. The theorem `Ideal.sum_ramification_inertia` requires `Module.Finite k[x] (R k x)`
   (E. Noether's finiteness of integral closures).

If we assume `[Algebra.IsSeparable k⟮x⟯ F]`, we get
1. `integralClosure.isDedekindDomain`
2. `IsIntegralClosure.finite`

The other option is to simply assume 2. `[h : ∀ x : F, Module.Finite k[x] (integralClosure k[x] F)]`
We can then deduce 1. via `IsDedekindDomain.of_finite`.
-/

variable (k : Type*) [Field k] {F : Type*} [Field F] [Algebra k F] {x : F}

open Algebra Ideal IntermediateField algebraAdjoinAdjoin IsDedekindDomain
  UniqueFactorizationMonoid Valuation ValuationSubring

/-- The product formula for nonzero algebraic elements follow trivially, since all valuations
  that are trivial on `k` are also trivial on the algebraic closure.  See also
  `FunctionField.prod_normalized_valuation_eq_one`. -/
theorem FunctionField.prod_normalized_valuation_eq_one_of_isAlgebraic (hx : x ≠ 0)
    (hx_alg : IsAlgebraic k x) :
    (∏ᶠ w : Place k F, (w.valuation.normalized x) ^ w.degree) = 1 := by
  apply finprod_eq_one_of_forall_eq_one
  intro v
  rw [pow_eq_one_iff, normalized_eq_one_iff]
  exact Or.inl ((v.valuation.transcendental_of_ne_one k x (by simp [hx])).mtr hx_alg)

section HeightOneSpectrum

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Module

variable (x) [Algebra (RatFunc k) F] [FunctionField k F] [IsScalarTower k (RatFunc k) F]
  [h : ∀ x : F, Module.Finite k[x] (integralClosure k[x] F)] [ht : Fact (Transcendental k x)]
  (w : HeightOneSpectrum (R k x))

lemma under_w_eq_span_x
    (hw : w.asIdeal ∈ IsDedekindDomain.primesOverFinset (span {(x : k[x])}) (R k x)) :
    (under k[x] w).asIdeal = span {(x : k[x])} := by
  replace hw : w.asIdeal ∣ span {(x : R k x)} := by
    simpa [Ideal.map_span] using! dvd_of_mem_factors (Multiset.mem_toFinset.mp hw)
  rw [Ideal.dvd_span_singleton] at hw
  have h_max : (span {(x : k[x])}).IsMaximal := by
    apply Ideal.IsPrime.isMaximal (adjoin_transcendental_self_isPrime _)
    rw [Ne, Ideal.span_singleton_eq_bot]
    simpa [Subtype.ext_iff] using ht.out.ne_zero
  have h_proper : (under k[x] w).asIdeal ≠ ⊤ := Ideal.IsPrime.ne_top'
  exact (Ideal.IsMaximal.eq_of_le h_max h_proper (by aesop)).symm

open WithZero in
lemma under_w_intValuation_x
    (hw : w.asIdeal ∈ IsDedekindDomain.primesOverFinset (span {(x : k[x])}) (R k x)) :
    ((under k[x] w).valuation k⟮x⟯) (algebraMap k[x] k⟮x⟯ x) = exp (-1 : ℤ) := by
  rw [HeightOneSpectrum.valuation_of_algebraMap]
  have h_span_eq : span {(x : k[x])} = (under k[x] w).asIdeal :=
    (under_w_eq_span_x k x w hw).symm
  have h_span_ne_bot : (x : k[x]) ≠ 0 := by simpa [Subtype.ext_iff] using ht.out.ne_zero
  unfold intValuation intValuationDef
  simp only [under_asIdeal, exp_neg, coe_mk, MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk,
    Int.reduceNeg, h_span_eq, ite_eq_right h_span_ne_bot, under_asIdeal, inv_inj, exp_inj,
    Nat.cast_eq_one]
  apply Associates.count_self
  simp only [Associates.irreducible_mk]
  exact irreducible (under k[x] w)

-- NOTE: ramificationIdx' will be replaced by ramificationIdx; this will need to be updated.
open WithZero in
lemma val_eq_ramificationIdx (w : HeightOneSpectrum (R k x))
  (hw : w.asIdeal ∈ IsDedekindDomain.primesOverFinset (span {(x : k[x])}) (R k x)) :
    w.valuation F x = exp (- ramificationIdx w.asIdeal k[x] : ℤ) := by
  change (w.valuation F) (algebraMap k⟮x⟯ F (algebraMap k[x] _ x : k⟮x⟯)) =
    exp (- ramificationIdx w.asIdeal k[x] : ℤ)
  have : IsTorsionFree ↥k[x] ↥(R k x) :=
    inferInstanceAs (IsTorsionFree k[x] (integralClosure k[x] F))
  have : w.asIdeal.LiesOver (under k[x] w).asIdeal := ⟨rfl⟩
  rw [← valuation_liesOver F (under k[x] w) w, under_w_intValuation_x _ _ _ hw]
  have hbot : w.asIdeal.under k[x] ≠ ⊥ := IsIntegral.under_ne_bot ↥k[x] w.ne_bot
  simp [ramificationIdx'_eq_ramificationIdx (under k[x] w.asIdeal) w.asIdeal hbot]

instance : Algebra (R k x) (w.valuation F).valuationSubring :=
  ((algebraMap (R k x) F).codRestrict (w.valuation F).valuationSubring.toSubring
    (fun r ↦ by simpa [mem_valuationSubring_iff] using valuation_le_one w r)).toAlgebra

instance : IsLocalization.AtPrime (w.valuation F).valuationSubring w.asIdeal := by
  apply isLocalization_valuationSubring
  -- have hEq := valuationSubringAtPrime_eq_valuationSubring w (K := F)
  -- have h : IsLocalization.AtPrime (valuationSubringAtPrime F w) w.asIdeal :=
  --   Localization.subalgebra.isLocalization_ofField _ _ _
  -- let hEquiv : valuationSubringAtPrime F w ≃+* (w.valuation F).valuationSubring :=
  --   .subringCongr (by grind)
  --   -- TODO : PR Unify?
  --   -- Note this name is really annoying to find...
  --   -- (Compared to say Subalgebra.equivOfEq)
  -- apply (IsLocalization.isLocalization_iff_of_ringEquiv _ hEquiv).mp h

open Module in
lemma deg_place_eq_inertiaDeg (w : HeightOneSpectrum (R k x))
    (hw : w.asIdeal ∈ IsDedekindDomain.primesOverFinset (span {(x : k[x])}) (R k x)) :
    finrank k (IsLocalRing.ResidueField (w.valuation F).valuationSubring) =
      Ideal.inertiaDeg w.asIdeal (R k x) := by
  have h_lhs : finrank k (IsLocalRing.ResidueField (w.valuation F).valuationSubring) =
      finrank k (R k x ⧸ w.asIdeal) :=
    LinearEquiv.finrank_eq <|
    -- Bundled version in PR #39287
    (AlgEquiv.ofRingEquiv (f := IsLocalization.AtPrime.equivQuotMaximalIdeal _ _)
      (fun a ↦ rfl)).toLinearEquiv.symm
  have : w.asIdeal.LiesOver (under k[x] w).asIdeal :=
    (Ideal.liesOver_iff w.asIdeal (under k[x] w).asIdeal).mpr rfl
  have : IsScalarTower k k[x] (R k x) := .of_algebraMap_eq (congrFun rfl)
  sorry
  -- rw [h_lhs, Ideal.inertiaDeg'_algebraMap]
  -- have e : (k[x] ⧸ (under k[x] w).asIdeal) ≃ₐ[k] k :=
  --   (Ideal.quotientEquivAlgOfEq k (under_w_eq_span_x k x w hw)).trans
  --     (Algebra.algEquiv_adjoin_quotient_self ht.out)
  -- refine Algebra.finrank_eq_of_equiv_equiv e.symm (.refl _) ?_
  -- ext r
  -- change algebraMap _ _ (e.symm ((algebraMap k k) r)) = algebraMap k _ r
  -- rw [e.symm.commutes r, (IsScalarTower.algebraMap_apply k
  --   (k[x] ⧸ (HeightOneSpectrum.under k[x] w).asIdeal) (R k x ⧸ w.asIdeal) r).symm]

end HeightOneSpectrum

variable (x) [Algebra (RatFunc k) F] [FunctionField k F] [IsScalarTower k (RatFunc k) F]
  [h : ∀ x : F, Module.Finite k[x] (integralClosure k[x] F)] (w : HeightOneSpectrum (R k x))

section Transcendental

variable [ht : Fact (Transcendental k x)]

namespace Place

/-- The zeros of `x` (as `Place`s) are in bijection with the primes of `R k x` lying over
`span {(x : k[x])}`. -/
def zerosEquivFactors :
    zeros k ht.out.ne_zero ≃ IsDedekindDomain.primesOverFinset (span {(x : k[x])}) (R k x) :=
  (Equiv.subtypeEquivRight (fun w ↦ mem_zeros_iff k ht.out.ne_zero (w := w))).trans
    (primesOverFinsetEquivPlaceLtOne k x).symm

@[simp]
lemma 𝔭_zerosEquivFactors_valuationSubring (w : Place k F) (hw : w ∈ zeros k ht.out.ne_zero) :
    ((𝔭 k x (zerosEquivFactors k x ⟨w, hw⟩)).valuation F).valuationSubring = w.toValuationSubring :=
  HeightOneSpectrum.valuationSubring_valuation_comapMaximalIdealOfLE _

theorem mulSupport_valuation_pow_degree_subset :
    (Function.mulSupport fun w : Place k F ↦ w.valuation.normalized x ^ w.degree) ⊆
      support k ht.out.ne_zero := by
  intro w hw
  rw [Finset.mem_coe, mem_support_iff]
  intro hv
  apply hw
  simp [w.valuation.normalized_isEquiv.eq_one_iff_eq_one.mp hv]

open Module WithZero

/-- Bridge: the per-term value `(normalized x)^deg` computed on the `Place` side equals the
analogous expression computed on the corresponding `HeightOneSpectrum` side. -/
private lemma zeros_term_eq_heightOne (w : Place k F) (hw : w ∈ zeros k ht.out.ne_zero) :
    (w.valuation.normalized x) ^ w.degree =
    ((𝔭 k x (zerosEquivFactors k x ⟨w, hw⟩)).valuation F x) ^ finrank k
      (IsLocalRing.ResidueField
        ((𝔭 k x (zerosEquivFactors k x ⟨w, hw⟩)).valuation F).valuationSubring) := by
  let P := zerosEquivFactors k x ⟨w, hw⟩
  let q : IsDedekindDomain.HeightOneSpectrum (R k x) := 𝔭 k x P
  have : Fact (w.valuation x < 1) :=
    ⟨(mem_zeros_iff k ht.out.ne_zero (w := w)).mp hw⟩
  -- The Place's normalized valuation agrees with `q.valuation F` at `x`.
  have hval : w.valuation.normalized x = q.valuation F x := by
    have : w.valuation.normalized.IsRankOneDiscrete :=
      isRankOneDiscrete_of_isEquiv w.valuation.normalized_isEquiv
    have h_equiv : w.valuation.normalized.IsEquiv (q.valuation F) := by
      simp [isEquiv_iff_valuationSubring, 𝔭_zerosEquivFactors_valuationSubring, q, P]
    have h_range1 : exp (-1 : ℤ) ∈ Set.range w.valuation.normalized := by
      obtain ⟨π, hπ⟩ := exists_isUniformizer_of_isCyclic_of_nontrivial w.valuation
      exact w.valuation.normalized_exp_neg_one_mem_range ⟨π, hπ⟩
    have h_range2 : exp (-1 : ℤ) ∈ Set.range (q.valuation F) := q.valuation_exists_uniformizer F
    have h_eq : w.valuation.normalized = q.valuation F :=
      IsRankOneDiscrete.eq_of_isEquiv_of_mem_range h_equiv h_range1 h_range2
    rw [h_eq]
  rw [hval]
  congr 1
  simp [degree]

/-- Per-term identity for the zero side: for `w ∈ zeros k x` corresponding to a prime
`P ∈ primesOverFinset (span {(x : k[x])}) (R k x)` via `zerosEquivFactors`, the contribution
`(normalized x)^deg` equals `exp(-(e_P · f_P))`. -/
private lemma zeros_term_eq_exp (w : Place k F) (hw : w ∈ zeros k ht.out.ne_zero) :
    (w.valuation.normalized x) ^ w.degree =
      exp (-(ramificationIdx (zerosEquivFactors k x ⟨w, hw⟩).val k[x] *
        inertiaDeg ((Place.zerosEquivFactors k x) ⟨w, hw⟩).val k[x] : ℤ))  := by
  rw [zeros_term_eq_heightOne k x w hw]
  let P := zerosEquivFactors k x ⟨w, hw⟩
  let q : IsDedekindDomain.HeightOneSpectrum (R k x) := 𝔭 k x P
  have hq_mem : q.asIdeal ∈ IsDedekindDomain.primesOverFinset (span {(x : k[x])}) (R k x) := P.2
  have hbot : q.asIdeal.under k[x] ≠ ⊥ := IsIntegral.under_ne_bot ↥k[x] q.ne_bot
  rw [val_eq_ramificationIdx k x q hq_mem, deg_place_eq_inertiaDeg k x q hq_mem]
  rw [← ramificationIdx'_eq_ramificationIdx (under k[x] q.asIdeal) q.asIdeal hbot]
  sorry
-- private lemma zeros_term_eq_exp (w : Place k F) (hw : w ∈ zeros k ht.out.ne_zero) :
--     (w.valuation.normalized x) ^ w.degree =
--       exp (-(ramificationIdx' (span {(x : k[x])}) (zerosEquivFactors k x ⟨w, hw⟩).val *
--         inertiaDeg' (span {(x : k[x])}) ((Place.zerosEquivFactors k x) ⟨w, hw⟩).val : ℤ)) := by
--   rw [zeros_term_eq_heightOne k x w hw]
--   let P := zerosEquivFactors k x ⟨w, hw⟩
--   let q : IsDedekindDomain.HeightOneSpectrum (R k x) := 𝔭 k x P
--   have hq_mem : q.asIdeal ∈ IsDedekindDomain.primesOverFinset (span {(x : k[x])}) (R k x) := P.2
--   rw [val_eq_ramificationIdx k x q hq_mem, deg_place_eq_inertiaDeg k x q hq_mem,
--       under_w_eq_span_x k x q hq_mem, show q.asIdeal = P from rfl, ← exp_nsmul]
--   congr 1
--   ring

/-- The product of `(normalized x)^deg` over zeros of `x` equals `exp(-[k⟮x⟯ : F])`. -/
lemma prod_zeros_eq :
    ∏ w ∈ zeros k ht.out.ne_zero, (w.valuation.normalized x) ^ w.degree =
      exp (- (finrank k⟮x⟯ F : ℤ)) :=
  sorry
  -- calc ∏ w ∈ zeros k ht.out.ne_zero, (w.valuation.normalized x) ^ w.degree
  --     -- Transport along `zerosEquivFactors`; per-term identity from `zeros_term_eq_exp`.
  --   _ = ∏ P ∈ IsDedekindDomain.primesOverFinset (span {(x : k[x])}) (R k x),
  --         exp (-(ramificationIdx (span {(x : k[x])}) P *
  --           inertiaDeg (span {(x : k[x])}) P : ℤ)) := by
  --     rw [← Finset.prod_attach (zeros k ht.out.ne_zero), ← Finset.prod_attach
  --       (IsDedekindDomain.primesOverFinset (span {(x : k[x])}) (R k x))]
  --     exact Fintype.prod_equiv (zerosEquivFactors k x) _ _ fun ⟨w, hw⟩ ↦
  --       zeros_term_eq_exp k x w hw
  --   -- Collapse `∏ exp (f P) = exp (∑ f P)`.
  --   _ = exp (∑ P ∈ IsDedekindDomain.primesOverFinset (span {(x : k[x])}) (R k x),
  --         -(ramificationIdx (span {(x : k[x])}) P * inertiaDeg (span {(x : k[x])}) P : ℤ)) :=
  --     (exp_sum _ _).symm
  --   -- `∑ e · f = [k⟮x⟯ : F]` by `Ideal.sum_ramification_inertia`.
  --   _ = exp (- (finrank k⟮x⟯ F : ℤ)) := by
  --     have hp_ne_bot : span {(x : k[x])} ≠ ⊥ := by
  --       rw [Ne, Ideal.span_singleton_eq_bot]; simpa [Subtype.ext_iff] using ht.out.ne_zero
  --     have hMax : (span {(x : k[x])}).IsMaximal :=
  --       (adjoin_transcendental_self_isPrime x).isMaximal hp_ne_bot
  --     have hFin : Module.Finite k[x] (R k x) := inferInstance
  --     congr 1
  --     simp only [Finset.sum_neg_distrib, neg_inj]
  --     exact_mod_cast Ideal.sum_ramification_inertia (R k x) k⟮x⟯ F hp_ne_bot

/-- The product of `(normalized x)^deg` over poles of `x` equals `exp([k⟮x⁻¹⟯ : F])`.
Mirror of `prod_zeros_eq`: poles of `x` are zeros of `x⁻¹` (in the integral closure of
`k[x⁻¹]`), and at each such place `normalized x = (normalized x⁻¹)⁻¹`, so the per-term
exponent flips sign. -/
lemma prod_poles_eq :
    ∏ w ∈ poles k x, (w.valuation.normalized x) ^ w.degree = exp (finrank k⟮x⟯ F : ℤ) := by
  have : Fact (Transcendental k x⁻¹) := by aesop (add norm [Transcendental, IsAlgebraic.inv_iff])
  have hterm (w : Place k F) :
      (w.valuation.normalized x) ^ w.degree = ((w.valuation.normalized x⁻¹) ^ w.degree)⁻¹ := by
    simp
  simp_rw [poles_eq_zeros_inv _ ht.out.ne_zero, hterm, Finset.prod_inv_distrib,
    prod_zeros_eq k (x := x⁻¹), ← exp_neg, neg_neg]
  rw [← adjoin_eq_adjoin_inv]

end Place

open Place

/-- The product formula for a transcendental element in a function field. See also
  `FunctionField.prod_normalized_valuation_eq_one`. -/
theorem FunctionField.prod_normalized_valuation_eq_one_of_transcendental :
    (∏ᶠ w : Place k F, (w.valuation.normalized x) ^ w.degree) = 1 := by
  classical
  simp [finprod_eq_prod_of_mulSupport_subset _ (mulSupport_valuation_pow_degree_subset k x),
    ← zeros_union_poles_eq_support, Finset.prod_union (zeros_disjoint_poles k ht.out.ne_zero),
    prod_zeros_eq k x, prod_poles_eq k x]
  sorry

end Transcendental

namespace FunctionField

open Place WithZero

/-- **The product formula** for a function field `F` over `k`: for any non-zero `x : F`, the
  product of `(w.valuation.normalized x)^(deg w)` over all places of `F`
  (trivial on `k`) equals `1`. -/
theorem prod_normalized_valuation_eq_one {y : F} (hy : y ≠ 0) :
    (∏ᶠ w : Place k F, (w.valuation.normalized y) ^ w.degree) = 1 := by
  by_cases halg : IsAlgebraic k y
  · exact prod_normalized_valuation_eq_one_of_isAlgebraic k hy halg
  · have : Fact (Transcendental k y) := ⟨halg⟩
    exact prod_normalized_valuation_eq_one_of_transcendental k y

/-- The **additive product formula**: the degree-weighted sum of the additive normalized
valuations of a non-zero `x : F` over all places is zero. -/
theorem sum_normalized_additive_valuation_eq_zero (hx : x ≠ 0) :
    (∑ᶠ w : Place k F, w.degree • log (w.valuation.normalized x)) = 0 := by
  rw [← exp_eq_one, ← prod_normalized_valuation_eq_one k hx, exp_finsum]
  exact finprod_congr (fun w ↦ by rw [exp_nsmul, exp_log (by simp [hx])])

/-- The additive product formula, split along `Place.support = Place.zeros ∪ Place.poles`:
away from the support the normalized valuation is `1` and the summand vanishes. -/
theorem sum_zeros_add_sum_poles_eq_zero (hx : x ≠ 0) :
    ∑ w ∈ zeros k hx, w.degree • log (w.valuation.normalized x) +
      ∑ w ∈ poles k x, w.degree • log (w.valuation.normalized x) = 0 := by
  classical
  have hsub : Function.support (fun w : Place k F ↦
      w.degree • log (w.valuation.normalized x)) ⊆ support k hx := by
    intro w hw
    contrapose! hw
    simp_all [(w.valuation).normalized_eq_one_iff.mpr]
  rw [← Finset.sum_union (zeros_disjoint_poles k _), zeros_union_poles_eq_support,
    ← finsum_eq_finsetSum_of_support_subset _ hsub]
  exact sum_normalized_additive_valuation_eq_zero k x hx

section norm

open Algebra IntermediateField NNReal Valuation WithZero

variable {k : Type*} [Field k] {F : Type*} [Field F] [Algebra k F] [Algebra (RatFunc k) F]
  [FunctionField k F] [IsScalarTower k (RatFunc k) F] {x : F}

-- TODO: use `log` in `WithZeroMulInt.toNNReal` in Mathlib.
theorem rankOne_hom_normalized_restrict_eq_absNorm_pow (hx : x ≠ 0) (w : Place k F) :
    ((IsRankOneDiscrete.rankOne w.valuation.normalized (one_lt_absNorm_nnreal w)).hom)
      (w.valuation.normalized.restrict x) = (w.absNorm : ℝ≥0) ^ (w.valuation.normalized x).log := by
  rw [IsRankOneDiscrete.rankOne_hom_eq]
  sorry
  -- simp only [WithZeroMulInt.toNNReal, MonoidWithZeroHom.coe_comp, MonoidWithZeroHom.coe_mk,
  --   ZeroHom.coe_mk, MonoidWithZeroHom.coe_ofClass, Function.comp_apply]
  -- rw [dite_eq_right (by simpa using hx)]
  -- congr
  -- rw [← exp_inj, exp_log (by simpa using hx)]
  -- simp only [exp, ofAdd_toAdd, coe_unzero]
  -- rw [IsRankOneDiscrete.valueGroup₀_equiv_withZeroMulInt_restrict_apply_of_surjective
  --   (normalized_surjective w.valuation)]

variable [h : ∀ x : F, Module.Finite k[x] (integralClosure k[x] F)]

private theorem prod_norm_eq_one_aux (n : ℝ≥0) (hn : 0 < n) (hx : x ≠ 0) :
    ∏ᶠ (w : Place k F), (n ^ w.degree) ^ (w.valuation.normalized x).log = 1 := by
  classical
  have : ∏ᶠ (w : Place k F), n ^ (w.degree • (w.valuation.normalized x).log) =
      n ^ ∑ᶠ (w : Place k F), (w.degree • (w.valuation.normalized x).log) := by
    rw [finprod_zpow_eq_zpow_finsum₀ _  hn]
  have h0 := sum_normalized_additive_valuation_eq_zero k x hx
  rw [sum_normalized_additive_valuation_eq_zero k x hx, zpow_zero] at this
  convert this using 3
  simp [zpow_mul]

-- TODO: use `log` in `WithZeroMulInt.toNNReal` in Mathlib.
theorem prod_norm_eq_one (hx : x ≠ 0) : (∏ᶠ w : Place k F, w.norm x) = 1 := by
  have h := prod_normalized_valuation_eq_one k hx
  have hx0 (w : Place k F) : w.valuation.normalized x ≠ 0 := by simp [hx]
  simp only [Place.degree] at h
  let (w : Place k F) := w.rankOne
  simp only [Place.norm, norm_def, ← NNReal.coe_one]
  rw [NNReal.coe_finprod, NNReal.coe_inj]
  calc
    _ = ∏ᶠ (w : Place k F), ((IsRankOneDiscrete.rankOne w.valuation.normalized
          (one_lt_absNorm_nnreal w)).hom.comp
            w.valuation.normalizedOrderMonoidIso.toMonoidWithZeroHom)
          (w.valuation.restrict x) :=
      finprod_congr (fun _ ↦  by rw [IsRankOneDiscrete.rankOne_hom_eq_normalized])
    _ = ∏ᶠ (w : Place k F), ((IsRankOneDiscrete.rankOne w.valuation.normalized
        (one_lt_absNorm_nnreal w)).hom) (w.valuation.normalized.restrict x) := by simp
    _ = (∏ᶠ (w : Place k F), (↑w.absNorm) ^ log (w.valuation.normalized x)) :=
      finprod_congr (fun w ↦ rankOne_hom_normalized_restrict_eq_absNorm_pow hx w)
    _ = 1 := by
      simp only [Place.absNorm, Field.card, ite_pow, Nat.cast_ite, Nat.cast_pow, Nat.cast_ofNat]
      split_ifs
      · exact prod_norm_eq_one_aux (Nat.card k) (by simp [Nat.card_pos]) hx
      · exact prod_norm_eq_one_aux 6 (by norm_num) hx

end norm

end FunctionField
