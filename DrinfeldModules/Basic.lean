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

instance : FunLike (DrinfeldModule p k v γ) A  (SkewPolynomial R) where
  coe ϕ := ϕ.toFun
  coe_injective' ϕ₁ ϕ₂ h := by ext; simp only [h]

section Rank

-- WIP

variable (ϕ : DrinfeldModule p k v γ)

variable (A)

def deg_tau_valuation [Nontrivial A] [DecidableEq A] [Algebra.IsSeparable (RatFunc Fq) F]
    [NoZeroDivisors R] : Valuation A ℤᵐ⁰ where
  toFun := fun a ↦ if a = 0 then 0 else
    ((ofAdd (- (ϕ.toFun a).natDegree : ℤ) : Multiplicative ℤ) : ℤᵐ⁰)
  map_zero' := by simp
  map_one'  := by simp
  map_mul' a b := by
    /- simp only [RingHom.toMonoidHom_eq_coe, OneHom.toFun_eq_coe, MonoidHom.toOneHom_coe,
      MonoidHom.coe_coe, map_mul, ofAdd_neg, coe_inv, mul_ite, mul_zero, ite_mul, zero_mul] -/
    by_cases ha : a = 0
    · simp [ha]
    · by_cases hb : b = 0
      · simp [hb]
      · have hab : a * b ≠ 0 := by
          have := IsCoeffRing.isDedekindDomain Fq v A
          exact mul_ne_zero ha hb
        simp only [hab, ↓reduceIte, hb, ha]
        simp only [RingHom.toMonoidHom_eq_coe, OneHom.toFun_eq_coe, MonoidHom.toOneHom_coe, map_mul,
          MonoidHom.coe_coe, ]
        rw [natDegree_mul]
        sorry
        sorry
        sorry
  map_add_le_max' a b := by
    simp only [RingHom.toMonoidHom_eq_coe, OneHom.toFun_eq_coe, MonoidHom.toOneHom_coe,
      MonoidHom.coe_coe, map_add, ofAdd_neg, coe_inv, le_sup_iff]
    split_ifs
    all_goals
      try simp_all
    ·
      sorry

variable (v)
def deg_valuation /- [Nontrivial A] [DecidableEq A] -/ :
    Valuation A ℤᵐ⁰ where
  toFun := fun a ↦ v (algebraMap A F a)
  map_zero' := by simp only [_root_.map_zero]
  map_one'  := by simp only [_root_.map_one]
  map_mul'  := by simp only [_root_.map_mul, implies_true]
  map_add_le_max' := by simp only [_root_.map_add, le_sup_iff, map_add', implies_true]

variable [Algebra.IsSeparable (RatFunc Fq) F]

lemma deg_tau_valuation_equiv_deg_valuation [NoZeroDivisors R] [Nontrivial A] [DecidableEq A] :
  (deg_tau_valuation Fq A ϕ).IsEquiv (deg_valuation v A) := sorry

lemma _root_.Valuation.IsEquiv_iff {K : Type*} [Field K] (v w : Valuation K ℤᵐ⁰)
    (hv : IsRankOneDiscrete v) (hw : IsRankOneDiscrete w) :
    v.IsEquiv w ↔ ∃ (n : ℕ) (d : ℕ), n ≠ 0 ∧ d ≠ 0 ∧ ∀ (r : K), v r ^ d = w r ^ n := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [Valuation.isEquiv_iff_val_le_one] at h
    -- let π_v, π_w be pseudouniformizers, v π_v = a_v, w π_w = a_w
    -- have a_v^(-toAdd(a_w)) = a_w^(-toAdd(a_v)) -> use these exponets as n, d
    sorry
  · obtain ⟨n, d, hn0, hd0, h⟩ := h
    intro r s
    have hv : v r ≤ v s ↔ (v r)^d ≤ (v s)^d := by
      rw [pow_le_pow_iff_left₀ (WithZero.zero_le _) (WithZero.zero_le _) hd0]
    have hw : w r ≤ w s ↔ (w r)^n ≤ (w s)^n := by
      rw [pow_le_pow_iff_left₀ (WithZero.zero_le _) (WithZero.zero_le _) hn0]
    rw [hv, hw, h r, h s]

variable {A v}

-- We need API for degrees of skew polynomials.
-- This is a lemma about equivalence of valuations; we should postpone the proof until the
-- refactor of `IsRankOneDiscrete` is done.
-- We probably need d_∞ in the statement.
-- Goss, Lemma 4.5.1.
lemma exists_nonzero_rank :
    ∃ (n : ℤ) (d : ℕ), n ≠ 0 ∧ d ≠ 0 ∧
      ∀ (a : A), (ofAdd (- (ϕ.toFun a).natDegree : ℤ))^d = v (algebraMap A F a) ^ n := sorry

-- Goss, Proposition 4.5.3. This seems hard to formalize.
-- We probably need d_∞ in the statement.
lemma exists_nat_rank :
    ∃ (r : ℕ), 0 < r ∧
      ∀ (a : A), ofAdd (- (ϕ.toFun a).natDegree : ℤ) = v (algebraMap A F a) ^ r := by
  obtain ⟨n, d, hn0, hd0, hndA⟩ := exists_nonzero_rank ϕ
  have hd1 : d = 1 := sorry -- Goss, Proposition 4.5.3.
  have hnpos : 0 < n  := sorry -- Goss, Proposition 4.5.3.
  use n.toNat, Int.lt_toNat.mpr hnpos
  simp only [hd1, pow_one] at hndA
  simp only [hndA, ← zpow_natCast, Int.toNat_of_nonneg (le_of_lt hnpos), implies_true]

/-- The rank of a Drinfeld module `ϕ` is the positive natural number `r` such that, for all `a`
  in the coefficient ring `A`, `deg_τ (ϕₐ) = r * addv(a)`, where `addv` denotes the additive
  valuation associated to `v`. -/
def rank : ℕ := (exists_nat_rank ϕ).choose

lemma rank_pos : 0 < rank ϕ := (exists_nat_rank ϕ).choose_spec.1

-- TODO: name?
lemma rank_prop :
    ∀ (a : A), ofAdd (- (ϕ.toFun a).natDegree : ℤ) = v (algebraMap A F a) ^ rank ϕ :=
  (exists_nat_rank ϕ).choose_spec.2

lemma injective : Injective ϕ.toRingHom := by
  rw [RingHom.injective_iff_ker_eq_bot, RingHom.ker_eq_bot_iff_eq_zero ϕ.toRingHom]
  intro a
  contrapose!
  intro ha h0
  have hne0 : ϕ.toRingHom a ≠ 0 := sorry -- Not zero because the degree is positive.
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

-- Goss, Remarks. 4.5.5 - 3
lemma rank_eq_of_nonzero_morphism [NoZeroDivisors R] {P : Morphism ϕ₁ ϕ₂} (hP : P ≠ 0) :
    ϕ₁.rank = ϕ₂.rank := by
  have h₁ := rank_prop ϕ₁
  have h₂ := rank_prop ϕ₂
  have heq : ∀ a : A, (ϕ₂.toFun a).natDegree = (ϕ₁.toFun a).natDegree := by
    intro a
    have h : (P.poly * ϕ₁ a).natDegree = (ϕ₂ a * P.poly).natDegree := by
      rw [P.comm a]
    rw [SkewPolynomial.natDegree_mul, SkewPolynomial.natDegree_mul] at h
    · sorry
    · sorry
    · sorry
    · exact (Morphism.ne_zero_iff (P := P)).mp hP
    · sorry
    --simp? [SkewPolynomial.natDegree_C] at h
    -- Need mult. property of degree to finish.
    /- specialize h₁ a
    specialize h₂ a
    rw [← Nat.cast_inj (R := ℤ)]
    rw [← neg_inj]
    rw [← EmbeddingLike.apply_eq_iff_eq ofAdd]
    rw [← WithZero.coe_inj, h₁, h₂]
    congr 1 -/
    --sorry
  obtain ⟨a, ha⟩ := IsCoeffRing.exists_pole v A
  -- aesop proves ha0, but it is slow
  have ha0 : v ((algebraMap A F) a) ≠ 0 := ne_of_gt (gt_trans ha zero_lt_one)
  have horder : orderOf (WithZero.unzero ha0) = 0 := by
    rw [← ofAdd_toAdd (WithZero.unzero ha0), orderOf_ofAdd_eq_addOrderOf, addOrderOf_eq_zero_iff']
    intros n hn
    simp only [nsmul_eq_mul, ne_eq, mul_eq_zero, Nat.cast_eq_zero, ne_of_gt hn, toAdd_eq_zero,
      false_or]
    rw [← WithZero.coe_inj, WithZero.coe_one, WithZero.coe_unzero]
    exact ne_of_gt ha
  specialize h₂ a
  rw [heq, h₁, ← WithZero.coe_unzero ha0] at h₂
  simp only [← WithZero.coe_pow] at h₂
  rwa [WithZero.coe_inj, pow_inj_iff_of_orderOf_eq_zero horder] at h₂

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
