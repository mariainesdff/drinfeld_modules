/-
Copyright (c) 2026 María Inés de Frutos-Fernández, Xavier Généreux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: María Inés de Frutos-Fernández, Xavier Généreux
-/
import DrinfeldModules.Examples.NonInteger
import DrinfeldModules.ForMathlib.Algebra.SkewPolynomial.AlgebraMap
import DrinfeldModules.ForMathlib.Algebra.SkewPolynomial.Degree.Aeval
import DrinfeldModules.ForMathlib.FieldTheory.RatFunc.Valuation
import DrinfeldModules.Infrastructure.ComputeSkewDegree
import DrinfeldModules.Infrastructure.SkewPoly.SkewNF
import DrinfeldModules.Rank

/-! # Examples of `Fq[X]`-Drinfeld modules

We implement several examples of Drinfeld modules. Given a finite field `Fq`, and an `Fq[X]`-algebra
`R`, an `Fq[X]`-Drinfeld module with coefficients in `R` is determined by the image `φ_X` of `X` in
the skew polynomial ring `R{τ}`. Moreover, we show in `rank_eq_natDegree` that the rank of the
Drinfeld module is equal to the degree of `φ_X`.

For instance:

- The Carlitz module is the `Fq[X]`-Drinfeld module sending `X` to the polynomial `τ + X`,
where `τ` denotes the variable in the skew polynomial ring `R{τ}`.

- The `Fq`-algebra map from `Fq[X]` to `R{τ}` sending `X` to `τ ^ 3 + 2 * τ + X` gives
rise to a Drinfeld module of rank `3`.

# References

* M. Papikian (2023), *Drinfeld Modules*.

-/

namespace DrinfeldModule

universe u

open RatFunc Valuation

/-! ## `Fq[X]`-Drinfeld modules  -/
namespace Polynomial

open _root_.Polynomial

variable {p k : ℕ} [Fact (Nat.Prime p)] (Fq R : Type u)
  [Field Fq] [Finite Fq] [Fact (Nat.card Fq = p ^ k)] [DecidableEq Fq⟮X⟯]
  [CommRing R] [RingFrobData R p k] [CharP R p] [Algebra Fq R] [Algebra Fq[X] R]

instance : IsCoeffRing Fq (inftyValuation Fq) Fq[X] := isCoeffRing_inftyValuation_polynomial Fq

open Algebra

/-- The rank of a Drinfeld module `ϕ` over `Fq[X]` is the `τ`-degree of `ϕ_X`
  [Papikian, Remark 3.2.4]. -/
lemma rank_eq_natDegree [∀ x : Fq⟮X⟯, Module.Finite Fq[x] (integralClosure Fq[x] Fq⟮X⟯)]
    [DecidableEq (SkewPolynomial R)] [IsDomain R]
    (ϕ : DrinfeldModule Fq (inftyValuation Fq) Fq[X] R) :
    ϕ.rank = (ϕ X).natDegree := by
  have h := ϕ.valuationIsCoeffRing_eq_v_pow_rank X
  have hX : ϕ X ≠ 0 := fun h0 ↦ Polynomial.X_ne_zero (ϕ.injective (by rw [h0, map_zero]))
  simp_all [degree_inftyValuation_eq_one]

variable [IsScalarTower Fq Fq[X] R]

/-- Notation for the variable of the skew polynomial ring over `R`. -/
noncomputable abbrev τ := SkewPolynomial.X (R := R)
/-- Notation for the image of `X : Fq[X]` in `R{τ}`. -/
noncomputable abbrev x := SkewPolynomial.C (algebraMap Fq[X] R Polynomial.X)

section Carlitz

/-- The Carlitz module is the `Fq[x]`-Drinfeld module sending `x` to `τ + x`. -/
noncomputable def carlitz [Nontrivial R] : DrinfeldModule Fq (inftyValuation Fq) Fq[X] R where
  toAlgHom := Polynomial.aeval (τ R + x Fq R)
  coeff_zero' := by
    ext p
    induction p using Polynomial.induction_on with
    | C => simp_all [C_eq_algebraMap, ← IsScalarTower.algebraMap_apply]
    | add p q hp hq => simp [← hp, ← hq]
    | monomial n a h => simp_all [pow_succ, ← mul_assoc]
  nontrivial  := by
    have hX : ¬ (aeval (τ R + x Fq R)) (X : Fq[X]) = x Fq R := by simp [SkewPolynomial.X_ne_zero]
    rw [Ne, funext_iff]
    contrapose hX
    aesop

@[simp]
theorem carlitz_apply [Nontrivial R] (f : Fq[X]) : carlitz Fq R f = f.aeval (τ R + x Fq R) := rfl

lemma carlitz_natDegree [Nontrivial R] [NoZeroDivisors R] (f : Fq[X]) :
    (carlitz Fq R f).natDegree = f.natDegree := by
  simp

/-- The Carlitz module has rank one. -/
lemma rank_carlitz_eq_one [∀ x : Fq⟮X⟯, Module.Finite Fq[x] (integralClosure Fq[x] Fq⟮X⟯)]
    [DecidableEq (SkewPolynomial R)] [IsDomain R] :
    (carlitz Fq R).rank = 1 := by
  rw [rank_eq_natDegree, carlitz_natDegree, natDegree_X]

end Carlitz

section RankThree

private lemma natDegree_ex [Nontrivial R] : (τ R ^ 3 + 2 * τ R).natDegree = 3 := by
  compute_skew_degree!
  · simp [SkewPolynomial.coeff_X]
  · simp [le_trans SkewPolynomial.natDegree_mul_le]

/-- A Drinfeld `Fq[X]`-module sending `X` to the skew polynomial `τ ^ 3 + 2 * τ + X` -/
noncomputable def rankThreeEx [Nontrivial R] : DrinfeldModule Fq (inftyValuation Fq) Fq[X] R where
  toAlgHom := Polynomial.aeval (τ R ^ 3 + 2 * τ R + x Fq R)
  coeff_zero' := by
    ext p
    induction p using Polynomial.induction_on with
    | C => simp_all [C_eq_algebraMap, ← IsScalarTower.algebraMap_apply]
    | add p q hp hq => simp [← hp, ← hq]
    | monomial n a h => simp_all [pow_succ, ← mul_assoc]
  nontrivial  := by
    have hX : ¬ (aeval (τ R ^ 3 + 2 * τ R + x Fq R)) (X : Fq[X]) =  x Fq R := by
      have h3 := natDegree_ex R
      simp only [aeval_X, add_eq_right]
      exact SkewPolynomial.ne_zero_of_natDegree_gt (n := 0) (by omega)
    rw [Ne, funext_iff]
    contrapose hX
    aesop

@[simp]
theorem rankThreeEx_apply [Nontrivial R] (f : Fq[X]) :
    rankThreeEx Fq R f = f.aeval (τ R ^ 3 + 2 * τ R + x Fq R) := rfl

lemma rankThreeEx_natDegree [Nontrivial R] [NoZeroDivisors R] (f : Fq[X]) :
    (rankThreeEx Fq R f).natDegree = 3 * f.natDegree := by
  simp [natDegree_ex, mul_comm 3]

/-- The Drinfeld module `rankThreeEx` has rank three. -/
lemma rank_rankThreeEx_eq_three [∀ x : Fq⟮X⟯, Module.Finite Fq[x] (integralClosure Fq[x] Fq⟮X⟯)]
    [DecidableEq (SkewPolynomial R)] [IsDomain R] :
    (rankThreeEx Fq R).rank = 3 := by
  rw [rank_eq_natDegree, rankThreeEx_natDegree, natDegree_X]

end RankThree

end Polynomial

end DrinfeldModule
