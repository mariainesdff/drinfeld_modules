import DrinfeldModules.Rank

noncomputable section

universe u

open Function Multiplicative Set Valuation WithZero

namespace DrinfeldModule

section Morphism

variable {R : Type u} {p k : ℕ} [CommRing R] [RingFrobData R p k] [CharP R p] [Fact (Nat.Prime p)]
  {Fq : Type u} [Field Fq] [Fintype Fq] [Fact (Fintype.card Fq = p ^ k)] [Algebra Fq R]
  {F : Type u} [Field F] [Algebra Fq F] {v : Valuation F ℤᵐ⁰} {A : Type u} [CommRing A]
  [Algebra A F] [FaithfulSMul A F] [IsCoeffRing Fq v.valuationSubring A] [Algebra Fq A]
  [Algebra A R] (ϕ₁ ϕ₂ : DrinfeldModule A R p k Fq v)

/-- A morphism between two Drinfeld modules `ϕ₁` and `ϕ₂` is a skew polynomial `P` such that
  `∀ a : A, P * ϕ₁ a = ϕ₂ a * P.` [Goss, Definition 4.4.3]. -/
@[ext]
structure Morphism where
  /-- The underlying polynomial of the Drinfeld module morphism. -/
  poly : SkewPolynomial R
  comm (a : A) : poly * ϕ₁ a = ϕ₂ a * poly

/-- A nonzero morphism of Drinfeld modules is called an isogeny. -/
structure Isogeny extends Morphism ϕ₁ ϕ₂ where
  nonzero : poly ≠ 0

namespace Morphism

instance : Zero (Morphism ϕ₁ ϕ₂) :=
  ⟨{poly := 0
    comm := fun _ ↦ by simp}⟩

lemma poly_zero : (0 : Morphism ϕ₁ ϕ₂).poly = 0 := rfl

lemma eq_zero_iff {P : Morphism ϕ₁ ϕ₂} : P = 0 ↔ P.poly = 0 := by
  rw [Morphism.ext_iff, poly_zero]

lemma ne_zero_iff {P : Morphism ϕ₁ ϕ₂} : P ≠ 0 ↔ P.poly ≠ 0 := by
  rw [ne_eq, Morphism.ext_iff, poly_zero]

set_option backward.isDefEq.respectTransparency false

variable [Algebra (RatFunc Fq) F] [FunctionField Fq F] [IsScalarTower Fq (RatFunc Fq) F]
  [DecidableEq (SkewPolynomial R)] [Nontrivial R] [v.IsRankOneDiscrete]
  [hpole : v.valuationSubring.ExistsPole (coeffRing Fq v.valuationSubring)]
  [Algebra.IsSeparable (Polynomial.fieldAdjoinPole Fq v.valuationSubring) F]

open SkewPolynomial

-- Goss, Remarks. 4.5.5 - 3
lemma rank_eq_of_nonzero_morphism [IsDomain R] {P : Morphism ϕ₁ ϕ₂} (hP : P ≠ 0) :
    ϕ₁.rank = ϕ₂.rank  := by
  have h₁ := deg_tau_valuation_eq_valuation_pow_rank ϕ₁
  have h₂ := deg_tau_valuation_eq_valuation_pow_rank ϕ₂
  have heq (a : A) : deg_tau_valuation' ϕ₁ a = deg_tau_valuation' ϕ₂ a := by
    have h : (P.poly * ϕ₁ a).degree = (ϕ₂ a * P.poly).degree := by rw [P.comm a]
    rw [degree_mul, degree_mul, add_comm, WithBot.add_right_inj
      (by simp [(Morphism.ne_zero_iff _ _).mp hP])] at h
    simp only [deg_tau_valuation', coe_mk, MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk]
    split_ifs with h1 h2 h2
    · rfl
    · rw [h1, degree_zero, eq_comm, degree_eq_bot] at h
      exact absurd h h2
    · rw [h2, degree_zero, degree_eq_bot] at h
      exact absurd h h1
    · rw [natDegree_eq_of_degree_eq h]
  obtain ⟨a, ha⟩ := IsCoeffRing.existsPole Fq v.valuationSubring A
  -- aesop proves ha0, but it is slow
  simp only [mem_valuationSubring_iff, not_le] at ha
  have ha0 : 0 < v (algebraMap A F a) := gt_trans ha zero_lt_one
  specialize h₂ a
  have h0 : deg_v Fq v ≠ 0 := ne_of_gt deg_v_pos
  rw [← heq, h₁, ← WithZero.coe_unzero (ne_of_gt ha0), coe_unzero,
    pow_right_inj₀ ha0 (ne_of_gt ha)] at h₂
  simpa [mul_eq_mul_right_iff, h0] using h₂

end Morphism

end Morphism

end DrinfeldModule
