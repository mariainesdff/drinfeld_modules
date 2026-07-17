/-
Copyright (c) 2026 María Inés de Frutos-Fernández, Xavier Généreux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: María Inés de Frutos-Fernández, Xavier Généreux
-/
import DrinfeldModules.CoeffRing.Pole
import DrinfeldModules.ForMathlib.Algebra.SkewPolynomial.AlgebraMap
import DrinfeldModules.ForMathlib.Algebra.SkewPolynomial.Degree.Aeval
import DrinfeldModules.Rank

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
    (Fq := F) (v := inftyValuation F) (X : F[X])
  -- Maybe it would be worth it to specialize `Polynomial.quotientSpanXSubCAlgEquiv` to `x = 0`
  -- after all?
  rw [show Ideal.span {(X : F[X])} = Ideal.span {Polynomial.X - Polynomial.C 0} by simp,
    (quotientSpanXSubCAlgEquiv (0 : F)).toLinearEquiv.finrank_eq,
    Module.finrank_self] at h
  aesop

end RatFunc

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
  have hX : ϕ X ≠ 0 := fun h0 ↦ X_ne_zero (ϕ.injective (by rw [h0, map_zero]))
  simp_all [degree_inftyValuation_eq_one]

variable [IsScalarTower Fq Fq[X] R]

noncomputable abbrev x := SkewPolynomial.C (algebraMap Fq[X] R Polynomial.X)

noncomputable def carlitz [Nontrivial R] : DrinfeldModule Fq[X] R Fq (inftyValuation Fq) where
  toAlgHom := Polynomial.aeval (SkewPolynomial.X + (x R Fq))
  coeff_zero' := by
    ext p
    induction p using Polynomial.induction_on with
    | C =>
      simp_all [C_eq_algebraMap, ← IsScalarTower.algebraMap_apply]
    | add p q hp hq => simp [← hp, ← hq]
    | monomial n a h =>
        simp_all [pow_succ, ← mul_assoc]
  nontrivial  := by
    have hX : ¬ (aeval (SkewPolynomial.X + x R Fq)) (X : Fq[X]) =
        (SkewPolynomial.C ∘ (algebraMap Fq[X] R)) X := by
      simp [x, SkewPolynomial.X_ne_zero]
    rw [Ne, funext_iff]
    contrapose! hX
    aesop

@[simp]
theorem carlitz_apply [Nontrivial R] (f : Fq[X]) : carlitz R Fq f =
    Polynomial.aeval (SkewPolynomial.X + (x R Fq)) f :=
  rfl

lemma carlitz_natDegree [Nontrivial R] [NoZeroDivisors R] (f : Fq[X]) :
    (carlitz R Fq f).natDegree = f.natDegree := by
  simp

lemma rank_carlitz_eq_one [∀ x : Fq⟮X⟯, Module.Finite ↥Fq[x] ↥(integralClosure (↥Fq[x]) Fq⟮X⟯)]
    [DecidableEq (SkewPolynomial R)] [IsDomain R] :
    (carlitz R Fq).rank = 1 := by
  rw [rank_eq_natDegree, carlitz_natDegree, natDegree_X]

end DrinfeldModule
