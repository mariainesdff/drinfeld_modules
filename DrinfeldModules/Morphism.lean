/-
Copyright (c) 2026 María Inés de Frutos-Fernández, Xavier Généreux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: María Inés de Frutos-Fernández, Xavier Généreux
-/
import DrinfeldModules.Rank

/-! # Morphisms of Drinfeld modules

In this file we define morphisms of Drinfeld modules and prove that any two Drinfeld modules
connected by a nonzero morphism must have the same rank.

## Main definiitons

* `DrinfeldModule.Morphism`: a morphism between two `A`-Drinfeld modules `ϕ₁` and `ϕ₂` is a skew
  polynomial `P` such that `∀ a : A, P * ϕ₁ a = ϕ₂ a * P.`.

## Main results

* `DrinfeldModule.rank_eq_of_nonzero_morphism`: if `P` is a nonzero morphism of Drinfeld modules
  from `ϕ₁` to `ϕ₂`, then `ϕ₁` and `ϕ₂` have the same rank.

## References

* D. Goss (1998), *Basic Structures of Function Field Arithmetic*.
-/

noncomputable section

universe u

open Valuation WithZero

namespace DrinfeldModule

section Morphism

variable {p n : ℕ} [Fact (Nat.Prime p)]
  {Fq : Type*} [Field Fq] [Finite Fq] [Fact (Nat.card Fq = p ^ n)]
  {F : Type u} [Field F] [Algebra Fq F] {v : Valuation F ℤᵐ⁰}
  {A : Type u} [CommRing A] [Algebra Fq A] [Algebra A F] [FaithfulSMul A F] [IsCoeffRing Fq v A]
  {R : Type*} [CommRing R] [Algebra A R] [RingFrobData R p n] [CharP R p] [Algebra Fq R]
  (ϕ₁ ϕ₂ : DrinfeldModule Fq v A R)

/-- A morphism between two Drinfeld modules `ϕ₁` and `ϕ₂` is a skew polynomial `P` such that
  `∀ a : A, P * ϕ₁ a = ϕ₂ a * P.` [Goss, Definition 4.4.3]. -/
@[ext]
structure Morphism where
  /-- The underlying polynomial of the Drinfeld module morphism. -/
  poly : SkewPolynomial R
  comm (a : A) : poly * ϕ₁ a = ϕ₂ a * poly

/-- A nonzero morphism of Drinfeld modules is called an isogeny. -/
structure Isogeny extends Morphism ϕ₁ ϕ₂ where
  ne_zero : poly ≠ 0

namespace Morphism

instance : Zero (Morphism ϕ₁ ϕ₂) :=
  ⟨{poly   := 0
    comm _ := by simp}⟩

lemma poly_zero : (0 : Morphism ϕ₁ ϕ₂).poly = 0 := rfl

lemma eq_zero_iff {P : Morphism ϕ₁ ϕ₂} : P = 0 ↔ P.poly = 0 := by
  rw [Morphism.ext_iff, poly_zero]

lemma ne_zero_iff {P : Morphism ϕ₁ ϕ₂} : P ≠ 0 ↔ P.poly ≠ 0 := by
  rw [ne_eq, Morphism.ext_iff, poly_zero]

end Morphism

open Algebra RatFunc SkewPolynomial

variable [Algebra Fq⟮X⟯ F] [FunctionField Fq F] [IsScalarTower Fq Fq⟮X⟯ F]
  [DecidableEq (SkewPolynomial R)] [v.IsRankOneDiscrete] [v.NonInteger (coeffRing Fq v)]
  [∀ x : F, Module.Finite Fq[x] (integralClosure Fq[x] F)] [IsScalarTower Fq A F]

/-- If `P` is a nonzero morphism of Drinfeld modules from `ϕ₁` to `ϕ₂`, then `ϕ₁` and `ϕ₂` have
  the same rank [Goss, Remark 4.5.5(3)]. -/
lemma rank_eq_of_nonzero_morphism [IsDomain R] {P : Morphism ϕ₁ ϕ₂} (hP : P ≠ 0) :
    ϕ₁.rank = ϕ₂.rank  := by
  have h₁ := valuationIsCoeffRing_eq_v_pow_rank ϕ₁
  have h₂ := valuationIsCoeffRing_eq_v_pow_rank ϕ₂
  have heq (a : A) : valuationIsCoeffRing ϕ₁ a = valuationIsCoeffRing ϕ₂ a := by
    have h : (P.poly * ϕ₁ a).degree = (ϕ₂ a * P.poly).degree := by rw [P.comm a]
    rw [degree_mul, degree_mul, add_comm, WithBot.add_right_inj
      (by simp [(Morphism.ne_zero_iff _ _).mp hP])] at h
    simp only [valuationIsCoeffRing, coe_mk, MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk]
    split_ifs with h1 h2 h2
    · rfl
    · rw [h1, degree_zero, eq_comm, degree_eq_bot] at h
      exact absurd h h2
    · rw [h2, degree_zero, degree_eq_bot] at h
      exact absurd h h1
    · rw [natDegree_eq_of_degree_eq h]
  obtain ⟨a, ha⟩ := IsCoeffRing.nonInteger Fq v A
  rw [← Valuation.normalized_one_lt_iff] at ha
  have ha0 : 0 < v.normalized (algebraMap A F a) := gt_trans ha zero_lt_one
  specialize h₂ a
  rw [← heq, h₁, ← WithZero.coe_unzero (ne_of_gt ha0), coe_unzero,
    pow_right_inj₀ ha0 (ne_of_gt ha)] at h₂
  simpa [mul_eq_mul_right_iff, ne_of_gt (v.degree_pos Fq)] using h₂

end Morphism

end DrinfeldModule
