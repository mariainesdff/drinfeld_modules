/-
Copyright (c) 2026 María Inés de Frutos-Fernández, Xavier Généreux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: María Inés de Frutos-Fernández, Xavier Généreux
-/
import DrinfeldModules.ForMathlib.FieldTheory.RatFunc.AsPolynomial
import DrinfeldModules.ForMathlib.RingTheory.Valuation.Discrete.Normalized
import DrinfeldModules.Place.Basic
import Mathlib.FieldTheory.RatFunc.Valuation

/-! # Lemmas about the valuation at infinity on `F⟮X⟯` -/

namespace RatFunc

open Polynomial Valuation

variable {k : Type*} [Field k] [DecidableEq k⟮X⟯]

lemma inftyValuation.mem_valuationSubring_iff {f : k⟮X⟯} :
    f ∈ (inftyValuation k).valuationSubring ↔ f.intDegree ≤ 0 := by
  rw [Valuation.mem_valuationSubring_iff]
  by_cases hf : f = 0
  · simp_all
  · rw [inftyValuation_apply, inftyValuation_of_ne_zero k hf, ← WithZero.exp_zero,
      WithZero.exp_le_exp]

lemma inftyValuation.mem_maximalIdeal_iff {f : (inftyValuation k).valuationSubring} (hf0 : f ≠ 0) :
    f ∈ IsLocalRing.maximalIdeal (inftyValuation k).valuationSubring ↔ f.val.intDegree < 0 := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, ← not_iff_not, not_not, not_lt,
    isUnit_iff_exists_inv]
  refine ⟨fun ⟨g, hfg⟩ ↦ ?_,
    fun h ↦ ⟨⟨f.val⁻¹, by simp [inftyValuation_apply, inftyValuationDef, hf0, h]⟩, by ext; aesop⟩⟩
  have heq : g = f.val⁻¹ := by
    rw [eq_comm, DivisionMonoid.inv_eq_of_mul]
    simp [← MulMemClass.coe_mul, hfg]
  have hg := g.property
  rw [inftyValuation.mem_valuationSubring_iff, heq] at hg
  simpa using hg

@[simp]
lemma normalized_inftyValuation : (inftyValuation k).normalized = inftyValuation k :=
  normalized_eq_self ⟨(algebraMap k[X] (k⟮X⟯) Polynomial.X)⁻¹, by simp⟩

/-
TODO: delete comment after discussion

NOTE (MI): I wrote up the direct proof to avoid having to add
`[∀ y : F⟮X⟯, Module.Finite F[y] (integralClosure F[y] F⟮X⟯)]` as an hypothesis.
Note:

We were previously using the product formula to get this pretty much for free.
TODO also consider:

1. A direct proof using `finrank_eq_one_iff'`.
2. We could use the machinery we have with the center of a `ValuationSubring` in a Dedekind domain
   and get the degree from the isomorphic residue fields in Dedekind domain.
   The advantage is that this strategy also work for finding the degree of the
   other places of Fq(X).
3. Using the rank formula. (Not a good idea but we could)

-/
open Algebra Polynomial in
lemma degree_inftyValuation_eq_one [Finite k] :
    (inftyValuation k).degree k = 1 := by
  let u : (inftyValuation k).valuationSubring := ⟨1, by simp⟩
  simp only [Valuation.degree, finrank_eq_one_iff']
  refine ⟨algebraMap _ _ u, ?_, ?_⟩
  · simp only [IsLocalRing.ResidueField.algebraMap_eq, ne_eq, IsLocalRing.residue_eq_zero_iff,
      IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_exists, Subtype.exists,
      MulMemClass.mk_mul_mk, one_mul, mul_one, and_self, mem_valuationSubring_iff, not_exists,
      not_forall, Decidable.not_not, u]
    exact ⟨u, u.property, by ext; simp [u]⟩
  · intro w
    obtain ⟨⟨v, hv⟩, rfl⟩ := IsLocalRing.residue_surjective w
    by_cases hv0 : v = 0
    · exact ⟨0, by simp [hv0]; rfl⟩
    · by_cases hdeg : v.intDegree = 0
      · simp only [intDegree, sub_eq_zero, Nat.cast_inj] at hdeg
        use v.num.leadingCoeff
        rw [IsLocalRing.ResidueField.algebraMap_eq, Algebra.smul_def,
            IsScalarTower.algebraMap_apply k (inftyValuation k).valuationSubring,
            IsLocalRing.ResidueField.algebraMap_eq, ← map_mul, eq_comm]
        by_cases hvnum : C v.num.leadingCoeff = v
        · congr
          conv_lhs => rw [← hvnum]
          simp [u]
        rw [← sub_eq_zero, ← map_sub' _ (by simp), IsLocalRing.residue_eq_zero_iff]
        by_cases h0 : ⟨v, hv⟩ -
          (algebraMap k ↥(inftyValuation k).valuationSubring) v.num.leadingCoeff * u = 0
        · simp [h0]
        · have : ↑((algebraMap k ↥(inftyValuation k).valuationSubring) v.num.leadingCoeff) =
              C v.num.leadingCoeff := rfl
          simp only [inftyValuation.mem_maximalIdeal_iff h0,
            AddSubgroupClass.coe_sub, MulMemClass.coe_mul, this, mul_one, u]
          rw [sub_eq_add_neg, intDegree_add (by simp [← sub_eq_add_neg, eq_comm (a := v),
            sub_eq_zero, hvnum])]
          simp only [denom_neg, denom_C, mul_one, num_neg, num_C, mul_neg, sub_neg, Nat.cast_lt]
          have hmax : max (v.num).natDegree
              (-(v.denom * Polynomial.C v.num.leadingCoeff)).natDegree = v.denom.natDegree := by
            simp [hdeg, natDegree_mul_C (v.num.leadingCoeff_ne_zero.mpr (num_ne_zero hv0))]
          apply lt_of_le_of_ne (hmax ▸ natDegree_add_le _ _)
          by_contra h
          have hlc : (v.num + -(v.denom * Polynomial.C v.num.leadingCoeff)).leadingCoeff = 0 := by
            rw [leadingCoeff, h]
            simp only [coeff_add, coeff_neg, coeff_mul_C, coeff_natDegree]
            simp [← hdeg, v.monic_denom]
          rw [leadingCoeff_eq_zero, ← sub_eq_add_neg, sub_eq_zero] at hlc
          apply hvnum
          conv_rhs => rw [← v.num_div_denom, hlc]
          rw [map_mul, algebraMap_C, mul_comm, mul_div_assoc,
            div_self (by simp [v.denom_ne_zero]), mul_one]
      · use 0
        rw [IsLocalRing.ResidueField.algebraMap_eq, zero_smul, eq_comm (a := 0),
          IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
        by_contra hv'
        obtain ⟨w, hvw⟩ := isUnit_iff_exists_inv.mp hv'
        simp only [← Subtype.val_inj, MulMemClass.coe_mul, OneMemClass.coe_one] at hvw
        have hdeg' : v.intDegree < 0 :=
          lt_of_le_of_ne (inftyValuation.mem_valuationSubring_iff.mp hv) hdeg
        have hw := w.property
        rw [inftyValuation.mem_valuationSubring_iff, ← DivisionMonoid.inv_eq_of_mul v _ hvw] at hw
        simp at hw
        linarith

end RatFunc
