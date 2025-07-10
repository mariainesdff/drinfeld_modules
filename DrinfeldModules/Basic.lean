import DrinfeldModules.ForMathlib.Algebra.SkewPolynomial.Degree.Definitions
import DrinfeldModules.ForMathlib.NumberTheory.FunctionField.Ostrowski
import Mathlib.NumberTheory.ClassNumber.Finite
import DrinfeldModules.CoeffRing

import Mathlib.Topology.Algebra.Valued.NormedValued

set_option autoImplicit false -- DO NOT DELETE BEFORE PRing

noncomputable section


open Function Multiplicative Set Valuation

--TODO: move
instance (Fq : Type*) [Field Fq] [DecidableEq (RatFunc Fq)] :
    IsDiscrete (FunctionField.inftyValuation Fq) where
/- TODO : Can we optimize this?-/ -- Yes, you can use isDiscreteOfExistsUniformizer.
  surj := by
    rw [Function.Surjective]
    rintro (- | m)
    · use 0
      simp only [FunctionField.inftyValuation_apply, FunctionField.inftyValuationDef,
      ↓reduceIte]
      rfl
    use (RatFunc.X^(toAdd m : ℤ) : RatFunc Fq)
    rw [FunctionField.inftyValuation_apply, FunctionField.inftyValuation.X_pow Fq (toAdd m)]
    rfl

section SkewPolynomial

open Multiplicative Valuation

class RingFrobData (R : Type) (p k : outParam ℕ) where

-- The fact that `Fq` and `F` live in `Type` is forced by Mathlib
variable (R : Type) (p k : ℕ) [CommRing R] [RingFrobData R p k] [CharP R p] [Fact (Nat.Prime p)]
  (Fq : Type) [Field Fq] [Fintype Fq] [h_card : Fact (Fintype.card Fq = p^k)]
  (F : Type) [Field F] [Algebra (RatFunc Fq) F] [FunctionField Fq F]
  (v : Valuation F ℤₘ₀) [IsDiscrete v] /- (hv : ∃ r : F, v r ≠ 0 ∧ v r ≠ 1) -/
  [Algebra Fq R]

-- Q: it might be worth it to define a qth power Frobenius. TODO: discuss with authors.

instance iterateFrobenius.MulSemiringAction [RingFrobData R p k] :
    MulSemiringAction (Multiplicative ℕ) R :=
  MulSemiringAction.compHom _ (powersHom _ (iterateFrobenius R p k))

lemma iterateFrobenius_smul_def (m : Multiplicative ℕ) (b : R) :
    m • b = (iterateFrobenius R p k)^[toAdd m] b := rfl

instance : SMulCommClass (Multiplicative ℕ) Fq R where
  smul_comm m a r := by
    simp_all only [Algebra.smul_def, smul_mul', iterateFrobenius_smul_def, RingHom.coe_mk]
    congr
    rw [← iterateFrobenius_mul_apply, iterateFrobenius_def, ← RingHom.map_pow]
    congr
    rw [pow_mul]
    convert FiniteField.pow_card_pow (Multiplicative.toAdd m) a
    simp [h_card.out]

instance : Semiring (SkewPolynomial R) := SkewPolynomial.semiring

instance : Ring (SkewPolynomial R) := SkewPolynomial.ring

instance : Algebra Fq (SkewPolynomial R) := SkewPolynomial.algebra

end SkewPolynomial

section DrinfeldModule

open SkewPolynomial

variable (R : Type) (p k : ℕ) [CommRing R] [RingFrobData R p k] [CharP R p] [Fact (Nat.Prime p)]
  (Fq : Type) [Field Fq] [Fintype Fq] [h_card : Fact (Fintype.card Fq = p^k)]
  (F : Type) [Field F] [Algebra (RatFunc Fq) F] [FunctionField Fq F]
  (v : Valuation F ℤₘ₀) [IsDiscrete v] [Algebra Fq R]

variable {R} {F}

@[ext]
structure DrinfeldModule {A : Type} [CommRing A] [Algebra A F] [IsCoeffRing F v A]
    (γ : A →+* R) extends A →+* (SkewPolynomial R) where
  derivative : (coeff · 0).comp toFun = γ
  nontrivial : toFun ≠ C.comp γ

namespace DrinfeldModule

variable {A : Type} [CommRing A] [Algebra A F] [IsCoeffRing F v A] {γ : A →+* R}

variable {p k v}

variable (ϕ : DrinfeldModule p k v γ)

instance : FunLike (DrinfeldModule p k v γ) A  (SkewPolynomial R) where
  coe ϕ := ϕ.toFun
  coe_injective' ϕ₁ ϕ₂ h := by ext; simp only [h]

section Rank

-- WIP

variable (ϕ : DrinfeldModule p k v γ)

-- Should we have this?
/- def _root_.SkewPolynomial.valuation [Nontrivial R] [DecidableEq (SkewPolynomial R)] :
  Valuation (SkewPolynomial R) ℤₘ₀ where
  toFun := fun P ↦ if P = 0 then 0 else ((ofAdd (- P.natDegree : ℤ) : Multiplicative ℤ) : ℤₘ₀)
  map_zero' := by simp only [↓reduceIte]
  map_one'  := by
    simp only [one_ne_zero, ↓reduceIte, ofAdd_neg, WithZero.coe_inv, inv_eq_one]
    sorry -- Finish when properties of degree are available
  map_mul'  := sorry
  map_add_le_max' := sorry -/

-- I am not sure that using `Valuation.IsEquiv` is the best strategy; we would need to define
-- these...

variable (A)

def deg_tau_valuation [Nontrivial A] [DecidableEq A] :
    Valuation A ℤₘ₀ where
  toFun := fun a ↦ if a = 0 then 0 else
    ((ofAdd (- (ϕ.toFun a).natDegree : ℤ) : Multiplicative ℤ) : ℤₘ₀)
  map_zero' := by simp only [↓reduceIte]
  map_one'  := by
    simp only [one_ne_zero, ↓reduceIte, ofAdd_neg, WithZero.coe_inv, inv_eq_one]
    sorry -- Finish when properties of degree are available
  map_mul'  := sorry
  map_add_le_max' := sorry

variable (v)
def deg_valuation [Nontrivial A] [DecidableEq A] :
    Valuation A ℤₘ₀ where
  toFun := fun a ↦ v (algebraMap A F a)
  map_zero' := by simp only [_root_.map_zero]
  map_one'  := by simp only [_root_.map_one]
  map_mul'  := by simp only [_root_.map_mul, implies_true]
  map_add_le_max' := by simp only [_root_.map_add, le_sup_iff, map_add', implies_true]

lemma deg_tau_valuation_equiv_deg_valuation [Nontrivial A] [DecidableEq A] :
  (deg_tau_valuation A ϕ).IsEquiv (deg_valuation v A) := sorry

lemma _root_.Valuation.IsEquiv_iff {K : Type*} [Field K] (v w : Valuation K ℤₘ₀)
    (hv : IsDiscrete v) (hw : IsDiscrete w) :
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
-- refactor of `IsDiscrete` is done.
-- We probably need d_∞ in the statement.
-- Goss, Lemma 4.5.1.
lemma exists_nonzero_rank : -- TODO: r should be in ℚ, so we need to rephrase this.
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
structure Morphism where
  poly : SkewPolynomial R
  comm : ∀ a : A, poly * ϕ₁ a = ϕ₂ a * poly

instance : Zero (Morphism ϕ₁ ϕ₂) :=
  ⟨{poly := 0
    comm := fun _ ↦ by simp}⟩

-- I am not sure of whether this structure will be usefule
/-- A nonzero morphism of Drinfeld modules is called an isogeny. -/
structure Isogeny extends Morphism ϕ₁ ϕ₂ where
  nonzero : poly ≠ 0

-- Goss, Remarks. 4.5.5 - 3
lemma rank_eq_of_nonzero_morphism {P : Morphism ϕ₁ ϕ₂} (hP : P ≠ 0) :
    ϕ₁.rank = ϕ₂.rank := by
  have h₁ := rank_prop ϕ₁
  have h₂ := rank_prop ϕ₂
  have heq : ∀ a : A, (ϕ₂.toFun a).natDegree = (ϕ₁.toFun a).natDegree := by
    intro a
    have h : (P.poly * ϕ₁ a).natDegree = (ϕ₂ a * P.poly).natDegree := by
      rw [P.comm a]
    -- Need mult. property of degree to finish.
    sorry
  obtain ⟨a, ha0, ha1⟩ := IsCoeffRing.exists_nontrivial F v A
  have horder : orderOf (WithZero.unzero ha0) = 0 := by
    rw [← ofAdd_toAdd (WithZero.unzero ha0), orderOf_ofAdd_eq_addOrderOf, addOrderOf_eq_zero_iff']
    intros n hn
    simp only [nsmul_eq_mul, ne_eq, mul_eq_zero, Nat.cast_eq_zero, ne_of_gt hn, toAdd_eq_zero,
      false_or]
    rw [← WithZero.coe_inj, WithZero.coe_one, WithZero.coe_unzero]
    exact ha1
  specialize h₂ a
  rw [heq, h₁, ← WithZero.coe_unzero ha0] at h₂
  simp only [← WithZero.coe_pow] at h₂
  rwa [WithZero.coe_inj, pow_inj_iff_of_orderOf_eq_zero horder] at h₂

end Morphism

end DrinfeldModule

end DrinfeldModule
