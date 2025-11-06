import DrinfeldModules.CoeffRing
import DrinfeldModules.ForMathlib.Algebra.SkewPolynomial.Degree.Definitions
import DrinfeldModules.ForMathlib.NumberTheory.FunctionField
import Mathlib.Topology.Algebra.Valued.NormedValued

set_option autoImplicit false -- DO NOT DELETE BEFORE PRing

universe u

noncomputable section

open Function Multiplicative Set Valuation WithZero

section SkewPolynomial

open Multiplicative Valuation

class RingFrobData (R : Type*) (p k : outParam ℕ) where

variable (R : Type*) (p k : ℕ) [CommRing R] [RingFrobData R p k] [CharP R p] [Fact (Nat.Prime p)]
  (Fq : Type*) [Field Fq] [Fintype Fq] [h_card : Fact (Fintype.card Fq = p^k)]
  (F : Type*) [Field F] [Algebra (RatFunc Fq) F] [FunctionField Fq F]
  (v : Valuation F ℤᵐ⁰) [IsRankOneDiscrete v] /- (hv : ∃ r : F, v r ≠ 0 ∧ v r ≠ 1) -/
  [Algebra Fq R]

-- Q: it might be worth it to define a qth power Frobenius. TODO: discuss with authors.

instance iterateFrobenius.MulSemiringAction [RingFrobData R p k] :
    MulSemiringAction (Multiplicative ℕ) R :=
  MulSemiringAction.compHom _ (powersHom _ (iterateFrobenius R p k))

lemma smul_def {c : Multiplicative ℕ} {x : R} :
    c • x = (iterateFrobenius R p k)^[toAdd c] x := rfl

instance [RingFrobData R p k] [IsReduced R] : NoZeroSMulDivisors' (Multiplicative ℕ) R where
  eq_zero_of_smul_eq_zero {c} {x} h := by
    rwa [smul_def, ← iterate_map_zero (iterateFrobenius R p k) (toAdd c),
      (Function.Injective.iterate (iterateFrobenius_inj R p k) (toAdd c) ).eq_iff] at h

lemma iterateFrobenius_smul_def (m : Multiplicative ℕ) (b : R) :
    m • b = (iterateFrobenius R p k)^[toAdd m] b := rfl

instance : SMulCommClass (Multiplicative ℕ) Fq R where
  smul_comm m a r := by
    simp_all only [Algebra.smul_def, smul_mul', iterateFrobenius_smul_def]
    congr
    rw [← iterateFrobenius_mul_apply, iterateFrobenius_def, ← RingHom.map_pow]
    congr
    rw [pow_mul]
    convert FiniteField.pow_card_pow (Multiplicative.toAdd m) a
    simp [h_card.out]

/- Not needed, inferInstance finds these.

instance : Semiring (SkewPolynomial R) := inferInstance

instance : Ring (SkewPolynomial R) := inferInstance

instance : Algebra Fq (SkewPolynomial R) := inferInstance -/

end SkewPolynomial

section DrinfeldModule

open SkewPolynomial

variable (R : Type u) (p k : ℕ) [CommRing R] [RingFrobData R p k] [CharP R p] [Fact (Nat.Prime p)]
  (Fq : Type u) [Field Fq] [Fintype Fq] [h_card : Fact (Fintype.card Fq = p^k)]
  (F : Type u) [Field F] [Algebra Fq F] [Algebra (RatFunc Fq) F] [IsScalarTower Fq (RatFunc Fq) F]
  [FunctionField Fq F] (v : Valuation F ℤᵐ⁰) [IsRankOneDiscrete v] [Algebra Fq R]

variable {R} {F}

@[ext]
structure DrinfeldModule {A : Type u} [CommRing A] [Algebra A F] [IsCoeffRing v A]
    (γ : A →+* R) extends A →+* (SkewPolynomial R) where
  derivative : (coeff · 0).comp toFun = γ
  nontrivial : toFun ≠ C.comp γ

namespace DrinfeldModule

variable {A : Type u} [CommRing A] [Algebra A F] [IsCoeffRing v A] {γ : A →+* R}

variable {p k v}

variable (ϕ : DrinfeldModule p k v γ)

instance : FunLike (DrinfeldModule p k v γ) A (SkewPolynomial R) where
  coe ϕ := ϕ.toRingHom
  coe_injective' ϕ₁ ϕ₂ h := by ext; simp [h]

omit [v.IsRankOneDiscrete] in
lemma apply (a : A) : ϕ a = ϕ.toRingHom a := rfl

instance : RingHomClass (DrinfeldModule p k v γ) A (SkewPolynomial R) where
  map_zero := by simp [apply]
  map_one  := by simp [apply]
  map_mul  := by simp [apply]
  map_add  := by simp [apply]
section Rank

-- WIP

variable (ϕ : DrinfeldModule p k v γ)

variable (A)

instance [NoZeroDivisors R] [NoZeroSMulDivisors' (Multiplicative ℕ) R] :
    NoZeroDivisors (SkewPolynomial R) where
  eq_zero_or_eq_zero_of_mul_eq_zero {p} {q} hpq := by
    simp_all only [← leadingCoeff_eq_zero, leadingCoeff_mul, mul_eq_zero,
      φ_iterate_apply]
    rcases hpq with hp | hq
    · exact Or.inl hp
    · exact Or.inr (NoZeroSMulDivisors'.eq_zero_of_smul_eq_zero hq)

--set_option trace.profiler true in
def deg_tau_valuation [DecidableEq (SkewPolynomial R)] [Algebra.IsSeparable (RatFunc Fq) F]
    [NoZeroDivisors R] [Nontrivial R] : Valuation A ℤᵐ⁰ where
  toFun a := if ϕ a = 0 then 0 else exp ((ϕ a).natDegree : ℤ)
  map_zero' := by simp only [map_zero, ↓reduceIte]
  map_one'  := by simp only [map_one, one_ne_zero, ↓reduceIte, natDegree_one, CharP.cast_eq_zero,
    exp_zero]
  map_mul' a b := by
    by_cases ha : ϕ a = 0
    · simp [ha]
    · by_cases hb : ϕ b = 0
      · simp [hb]
      · have hab : ϕ (a * b) ≠ 0 := by
          rw [map_mul]
          exact mul_ne_zero ha hb
        simp only [hab, ↓reduceIte, hb, ha]
        rw [map_mul, natDegree_mul ha, Nat.cast_add, exp_add]
        · have hinj : Injective (⇑φ)^[(ϕ a).natDegree] :=
            (iterateFrobenius_inj R p k).iterate (ϕ a).natDegree
          intro h
          rw [← iterate_map_zero φ (ϕ a).natDegree,
            hinj.eq_iff, leadingCoeff_eq_zero] at h
          exact hb h
  map_add_le_max' a b := by
    split_ifs with hab ha hb hb ha hb hb
    all_goals
      try exact zero_le _
    · simp [ha, hb] at hab
    · simp [ha]
    · simp [hb]
    · simp only [map_add, le_sup_iff, exp_le_exp, Nat.cast_le]
      exact le_sup_iff.mp (natDegree_add_le _ _)
    /- This proof works, but is super slow
    all_goals
      try simp_all
    · exact le_sup_iff.mp (natDegree_add_le _ _) -/

variable (v)
def deg_valuation : Valuation A ℤᵐ⁰ where
  toFun a   := v (algebraMap A F a)
  map_zero' := by simp
  map_one'  := by simp
  map_mul'  := by simp
  map_add_le_max' := by simp

variable [Algebra.IsSeparable (RatFunc Fq) F] [Nontrivial R]

lemma deg_tau_valuation_equiv_deg_valuation [NoZeroDivisors R] [Nontrivial A]
    [DecidableEq (SkewPolynomial R)] :
    (deg_tau_valuation Fq A ϕ).IsEquiv (deg_valuation v A) := by
  intro x y
  simp only [deg_tau_valuation, coe_mk, MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk, deg_valuation]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  ·
    sorry
  · split_ifs with hx hy hy
    · exact le_refl _
    · exact zero_le _
    · sorry
      /- simp only [hy, map_zero, le_zero_iff, map_eq_zero] at h
      have hx0 : x = 0 := sorry
      exact absurd hx0 hx -/
    · sorry

open WithZero in
lemma _root_.Valuation.IsEquiv_iff {K : Type*} [Field K] (v w : Valuation K ℤᵐ⁰)
    (hv : IsRankOneDiscrete v) (hw : IsRankOneDiscrete w) :
    v.IsEquiv w ↔ ∃ (n : ℕ) (d : ℕ), n ≠ 0 ∧ d ≠ 0 ∧ ∀ (r : K), v r ^ d = w r ^ n := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simp only [Valuation.isEquiv_iff_val_le_one] at h
    let π_v : Uniformizer v := v.instNonemptyUniformizer.some
    let π_w : Uniformizer w := w.instNonemptyUniformizer.some
    let a_v := v π_v.1
    let a_w := w π_w.1
    let nz := -log (a_w)
    let dz := -log (a_v)
    have hn : 0 < -log (a_w) := by
      rw [Int.neg_pos, ← log_one, log_lt_log π_w.valuation_gt_one.val_ne_zero one_ne_zero]
      exact π_w.valuation_gt_one.val_lt_one
    have hd : 0 < -log (a_v) := by
      rw [Int.neg_pos, ← log_one, log_lt_log π_v.valuation_gt_one.val_ne_zero one_ne_zero]
      exact π_v.valuation_gt_one.val_lt_one
    use (-log (a_w)).toNat, (-log (a_v)).toNat
    refine ⟨by simpa using hn, by simpa using hd, ?_⟩
    intro r
    sorry

  --rw [Valuation.isEquiv_iff_val_le_one] at h
    -- let π_v, π_w be pseudouniformizers, v π_v = a_v, w π_w = a_w
    -- have a_v^(-toAdd(a_w)) = a_w^(-toAdd(a_v)) -> use these exponets as n, d
  · obtain ⟨n, d, hn0, hd0, h⟩ := h
    intro r s
    have hv : v r ≤ v s ↔ (v r)^d ≤ (v s)^d := by
      rw [pow_le_pow_iff_left₀ (WithZero.zero_le _) (WithZero.zero_le _) hd0]
    have hw : w r ≤ w s ↔ (w r)^n ≤ (w s)^n := by
      rw [pow_le_pow_iff_left₀ (WithZero.zero_le _) (WithZero.zero_le _) hn0]
    rw [hv, hw, h r, h s]

variable {A v} [Nontrivial A] [DecidableEq (SkewPolynomial R)] [NoZeroDivisors R]

-- We probably need d_∞ in the statement.
-- Goss, Lemma 4.5.1.
lemma exists_nonzero_rank :
    ∃ (n : ℤ) (d : ℕ), n ≠ 0 ∧ d ≠ 0 ∧
      ∀ (a : A), (deg_tau_valuation Fq A ϕ a)^d = v (algebraMap A F a) ^ n := sorry

-- Goss, Proposition 4.5.3. This seems hard to formalize.
-- We probably need d_∞ in the statement.
lemma exists_nat_rank :
    ∃ (r : ℕ), 0 < r ∧
      ∀ (a : A), deg_tau_valuation Fq A ϕ a = v (algebraMap A F a) ^ r := by
  obtain ⟨n, d, hn0, hd0, hndA⟩ := exists_nonzero_rank Fq ϕ
  have hd1 : d = 1 := sorry -- Goss, Proposition 4.5.3.
  have hnpos : 0 < n  := sorry -- Goss, Proposition 4.5.3.
  use n.toNat, Int.lt_toNat.mpr hnpos
  simp only [hd1, pow_one] at hndA
  simp only [hndA, ← zpow_natCast, Int.toNat_of_nonneg (le_of_lt hnpos), implies_true]

/-- The rank of a Drinfeld module `ϕ` is the positive natural number `r` such that, for all `a`
  in the coefficient ring `A`, `deg_τ (ϕₐ) = r * addv(a)`, where `addv` denotes the additive
  valuation associated to `v`. -/
def rank : ℕ := (exists_nat_rank Fq ϕ).choose

lemma rank_pos : 0 < rank Fq ϕ := (exists_nat_rank Fq ϕ).choose_spec.1

lemma deg_tau_valuation_eq_valuation_pow_rank :
    ∀ (a : A), deg_tau_valuation Fq A ϕ a = v (algebraMap A F a) ^ rank Fq ϕ :=
  (exists_nat_rank Fq ϕ).choose_spec.2

--TODO: reorganize variables
include Fq in
lemma injective : Injective ϕ := by
  rw [RingHom.injective_iff_ker_eq_bot, RingHom.ker_eq_bot_iff_eq_zero ϕ]
  intro a
  contrapose!
  intro ha h0
  have hne0 : ϕ a ≠ 0 := by
    have h_rank := deg_tau_valuation_eq_valuation_pow_rank Fq ϕ a
    simp only [deg_tau_valuation, coe_mk, MonoidWithZeroHom.coe_mk,
      ZeroHom.coe_mk, h0, ↓reduceIte] at h_rank
    rw [eq_comm, pow_eq_zero_iff (ne_of_gt (rank_pos Fq ϕ)), map_eq_zero,
      ← map_zero (algebraMap A F), (IsCoeffRing.inj v).eq_iff] at h_rank
    exact absurd h_rank ha
  exact hne0 h0

end Rank

section Morphism

variable (ϕ₁ ϕ₂ : DrinfeldModule p k v γ)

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

omit [v.IsRankOneDiscrete] in
lemma Morphism.poly_zero : (0 : Morphism ϕ₁ ϕ₂).poly = 0 := rfl

omit [v.IsRankOneDiscrete] in
lemma Morphism.eq_zero_iff {P : Morphism ϕ₁ ϕ₂} : P = 0 ↔ P.poly = 0 := by
  rw [Morphism.ext_iff, Morphism.poly_zero]

omit [v.IsRankOneDiscrete] in
lemma Morphism.ne_zero_iff {P : Morphism ϕ₁ ϕ₂} : P ≠ 0 ↔ P.poly ≠ 0 := by
  rw [ne_eq, Morphism.ext_iff, Morphism.poly_zero]

-- I am not sure of whether this structure will be usefule
/-- A nonzero morphism of Drinfeld modules is called an isogeny. -/
structure Isogeny extends Morphism ϕ₁ ϕ₂ where
  nonzero : poly ≠ 0

example {α : Type u} [AddMonoid α] (a b : α) :
    Multiplicative.ofAdd (a) = Multiplicative.ofAdd b ↔ a = b :=
  by simp only [EmbeddingLike.apply_eq_iff_eq]

variable [Algebra.IsSeparable (RatFunc Fq) F] [Nontrivial R] [Nontrivial A]
  [DecidableEq (SkewPolynomial R)]

-- Goss, Remarks. 4.5.5 - 3
lemma rank_eq_of_nonzero_morphism [NoZeroDivisors R] {P : Morphism ϕ₁ ϕ₂} (hP : P ≠ 0) :
    ϕ₁.rank Fq = ϕ₂.rank Fq := by
  have h₁ := deg_tau_valuation_eq_valuation_pow_rank Fq ϕ₁
  have h₂ := deg_tau_valuation_eq_valuation_pow_rank Fq ϕ₂
  have heq : ∀ a : A, deg_tau_valuation Fq A ϕ₁ a = deg_tau_valuation Fq A ϕ₂ a := by
    intro a
    have h : (P.poly * ϕ₁ a).degree = (ϕ₂ a * P.poly).degree := by
      rw [P.comm a]
    rw [SkewPolynomial.degree_mul, SkewPolynomial.degree_mul, add_comm] at h
    have : IsRightCancelAdd ℕ := inferInstance
    rw [WithBot.add_right_inj (by simp [(Morphism.ne_zero_iff _ _).mp hP])] at h
    simp only [deg_tau_valuation, coe_mk, MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk]
    split_ifs with h1 h2 h2
    · rfl
    · rw [h1, degree_zero, eq_comm, degree_eq_bot] at h
      exact absurd h h2
    · rw [h2, degree_zero, degree_eq_bot] at h
      exact absurd h h1
    · rw [natDegree_eq_of_degree_eq h]
  obtain ⟨a, ha⟩ := IsCoeffRing.exists_pole v A
  -- aesop proves ha0, but it is slow
  have ha0 : 0 < v ((algebraMap A F) a) := gt_trans ha zero_lt_one
  specialize h₂ a
  rwa [← heq, h₁, ← WithZero.coe_unzero (ne_of_gt ha0), coe_unzero,
    pow_right_inj₀ ha0 (ne_of_gt ha)] at h₂


end Morphism

end DrinfeldModule

end DrinfeldModule

-- TODO: delete?

-- Should we have this?
/- def _root_.SkewPolynomial.valuation [Nontrivial R] [DecidableEq (SkewPolynomial R)] :
  Valuation (SkewPolynomial R) ℤᵐ⁰ where
  toFun := fun P ↦ if P = 0 then 0 else ((ofAdd (- P.natDegree : ℤ) : Multiplicative ℤ) : ℤᵐ⁰)
  map_zero' := by simp only [↓reduceIte]
  map_one'  := by
    simp only [one_ne_zero, ↓reduceIte, ofAdd_neg, WithZero.coe_inv, inv_eq_one]
    sorry -- Finish when properties of degree are available
  map_mul'  := sorry
  map_add_le_max' := sorry -/

-- I am not sure that using `Valuation.IsEquiv` is the best strategy; we would need to define
-- these...
