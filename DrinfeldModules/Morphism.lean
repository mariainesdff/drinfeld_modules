import DrinfeldModules.Basic
import DrinfeldModules.ForMathlib.Algebra.Group.Submonoid.Basic
import DrinfeldModules.ForMathlib.Algebra.SkewPolynomial.Degree.Units
import DrinfeldModules.ForMathlib.Algebra.SkewPolynomial.Degree.Operations
import DrinfeldModules.ForMathlib.NumberTheory.FunctionField.Rosen.PrimeDegreeFinite
import DrinfeldModules.ForMathlib.NumberTheory.FunctionField
import DrinfeldModules.ForMathlib.RingTheory.Valuation.Discrete.Equiv
import Mathlib.Analysis.AbsoluteValue.Equivalence
import Mathlib.Topology.Algebra.Valued.NormedValued
import Mathlib.RingTheory.Valuation.Extension

set_option autoImplicit false -- DO NOT DELETE BEFORE PRing

noncomputable section

universe u

open Function Multiplicative Set Valuation WithZero

namespace DrinfeldModule

section Morphism

variable {R : Type u} {p k : ℕ} [CommRing R] [RingFrobData R p k] [CharP R p] [Fact (Nat.Prime p)]
  {Fq : Type u} [Field Fq] {F : Type u} [Field F] [Algebra Fq F] {v : Valuation F ℤᵐ⁰}
  {A : Type u} [CommRing A] [Algebra A F] [FaithfulSMul A F] [IsCoeffRing Fq v A]
  {γ : A →+* R}

variable (ϕ₁ ϕ₂ : DrinfeldModule p k Fq v γ)

/-- A morphism between two Drinfeld modules `ϕ₁` and `ϕ₂` is a skew polynomial `P` such that
  `∀ a : A, P * ϕ₁ a = ϕ₂ a * P.`
  Goss, Definition 4.4.3. -/
@[ext]
structure Morphism where
  poly : SkewPolynomial R
  comm : ∀ a : A, poly * ϕ₁ a = ϕ₂ a * poly

instance : Zero (Morphism ϕ₁ ϕ₂) :=
  ⟨{poly := 0
    comm := fun _ ↦ by simp}⟩

lemma Morphism.poly_zero : (0 : Morphism ϕ₁ ϕ₂).poly = 0 := rfl

lemma Morphism.eq_zero_iff {P : Morphism ϕ₁ ϕ₂} : P = 0 ↔ P.poly = 0 := by
  rw [Morphism.ext_iff, Morphism.poly_zero]

lemma Morphism.ne_zero_iff {P : Morphism ϕ₁ ϕ₂} : P ≠ 0 ↔ P.poly ≠ 0 := by
  rw [ne_eq, Morphism.ext_iff, Morphism.poly_zero]

-- I am not sure of whether this structure will be usefule
/-- A nonzero morphism of Drinfeld modules is called an isogeny. -/
structure Isogeny extends Morphism ϕ₁ ϕ₂ where
  nonzero : poly ≠ 0

example {α : Type u} [AddMonoid α] (a b : α) :
    Multiplicative.ofAdd (a) = Multiplicative.ofAdd b ↔ a = b :=
  by simp only [EmbeddingLike.apply_eq_iff_eq]

variable [Fintype Fq] [Algebra (RatFunc Fq) F] [FunctionField Fq F]
    [IsScalarTower Fq (RatFunc Fq) F] [Nontrivial R]
  [DecidableEq (SkewPolynomial R)] [v.IsRankOneDiscrete]
  [Algebra.IsSeparable (K_aux Fq v) F] -- X : I needed to add this.

open SkewPolynomial

-- Goss, Remarks. 4.5.5 - 3
lemma rank_eq_of_nonzero_morphism [NoZeroDivisors R] {P : Morphism ϕ₁ ϕ₂} (hP : P ≠ 0) :
    ϕ₁.rank Fq = ϕ₂.rank Fq := by
  have h₁ := deg_tau_valuation_eq_valuation_pow_rank Fq ϕ₁
  have h₂ := deg_tau_valuation_eq_valuation_pow_rank Fq ϕ₂
  have heq : ∀ a : A, deg_tau_valuation' ϕ₁ a = deg_tau_valuation' ϕ₂ a := by
    intro a
    have h : (P.poly * ϕ₁ a).degree = (ϕ₂ a * P.poly).degree := by
      rw [P.comm a]
    rw [SkewPolynomial.degree_mul, SkewPolynomial.degree_mul, add_comm] at h
    have : IsRightCancelAdd ℕ := inferInstance
    rw [WithBot.add_right_inj (by simp [(Morphism.ne_zero_iff _ _).mp hP])] at h
    simp only [deg_tau_valuation', coe_mk, MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk]
    split_ifs with h1 h2 h2
    · rfl
    · rw [h1, degree_zero, eq_comm, degree_eq_bot] at h
      exact absurd h h2
    · rw [h2, degree_zero, degree_eq_bot] at h
      exact absurd h h1
    · rw [natDegree_eq_of_degree_eq h]
  obtain ⟨a, ha⟩ := IsCoeffRing.exists_pole Fq v A
  -- aesop proves ha0, but it is slow
  have ha0 : 0 < v (algebraMap A F a) := gt_trans ha zero_lt_one
  specialize h₂ a
  have h0 : d_v Fq v ≠ 0 := ne_of_gt (d_v_pos Fq)
  rw [← heq, h₁, ← WithZero.coe_unzero (ne_of_gt ha0), coe_unzero,
    pow_right_inj₀ ha0 (ne_of_gt ha)] at h₂
  simpa [mul_eq_mul_right_iff, h0] using h₂

end Morphism

end DrinfeldModule
