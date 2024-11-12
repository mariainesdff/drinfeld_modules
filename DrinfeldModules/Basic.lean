import DrinfeldModules.ForMathlib.Algebra.SkewPolynomial.Degree.Definitions
import DrinfeldModules.ForMathlib.NumberTheory.FunctionField.Ostrowski

set_option autoImplicit false -- DO NOT DELETE BEFORE PRing

noncomputable section

open Function Multiplicative Set Valuation

section CoeffRing

variable (Fq : Type*) [Field Fq] [Fintype Fq] (F : Type*) [Field F] [Algebra (RatFunc Fq) F]
  [FunctionField Fq F] (v : Valuation F ℤₘ₀)

def coeffRing [IsDiscrete v] : Subring F where
  carrier   := {x : F | ∀ (w : Valuation F ℤₘ₀) (_ : w.IsDiscrete) (_ : w ≠ v), w x ≤ 1}
  mul_mem'  := fun hx hy ↦ by
    simp only [ne_eq, mem_setOf_eq, _root_.map_mul] at hx hy ⊢
    exact fun w hwdis hwv ↦ mul_le_one₀ (hx w hwdis hwv) (WithZero.zero_le _) (hy w hwdis hwv)
  one_mem'  := by simp only [ne_eq, mem_setOf_eq, _root_.map_one, le_refl, implies_true]
  add_mem'  := fun ha hb w hw hwv ↦ le_trans (map_add w _ _) (max_le (ha w hw hwv) (hb w hw hwv))
  zero_mem' := by simp only [ne_eq, mem_setOf_eq, _root_.map_zero, zero_le', implies_true]
  neg_mem'  := by simp only [ne_eq, mem_setOf_eq, Valuation.map_neg, imp_self, implies_true]

-- Q : Is this the right universal property?
class IsCoeffRing [IsDiscrete v] (A : Type*) [CommRing A] [Algebra A F] : Prop where
  /- Regularity condition. -/
  reg : ∀ (x : A) (w : Valuation F ℤₘ₀) (_ : w.IsDiscrete) (_ : w ≠ v), w (algebraMap A F x) ≤ 1
  /- Universal condition. -/
  univ : ∀ (B : Type*) [CommRing B] [Algebra B F],
    (∀ (x : B) (w : Valuation F ℤₘ₀) (_ : w.IsDiscrete) (_ : w ≠ v), w (algebraMap B F x) ≤ 1) →
    ∃ (f : B →+* A), algebraMap B F = (algebraMap A F).comp f

/-
X: Should we ask for  `Algebra B A` instead?
-/

lemma IsCoeffRing.exists_nontrivial [IsDiscrete v] (A : Type*) [CommRing A] [Algebra A F]
    [IsCoeffRing F v A] :
    ∃ a : A, v (algebraMap A F a) ≠ 0 ∧ v (algebraMap A F a)  ≠ 1 := sorry


lemma coeffRing_isCoeffRing [IsDiscrete v] : IsCoeffRing F v (coeffRing F v) where
  reg  := by
    rintro ⟨x, hx⟩ w hw hwv
    simp only [coeffRing, ne_eq, ← Subring.mem_carrier, mem_setOf_eq] at hx
    exact hx w hw hwv
  univ := fun B _ _ hB ↦ by
    use RingHom.codRestrict (algebraMap B F) (coeffRing F v) hB; rfl

instance [DecidableEq (RatFunc Fq)] : IsDiscrete (FunctionField.inftyValuation Fq) where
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

open Polynomial

/- TODO:  Think about name + optimize -/
lemma coeffRing_univ_denom (B : Type*) [CommRing B] [Algebra B (RatFunc Fq)] [DecidableEq (RatFunc Fq)]
    (hB : ∀ (x : B) (w : Valuation (RatFunc Fq) ℤₘ₀) (_ : w.IsDiscrete)
      (_ : w ≠ FunctionField.inftyValuation Fq), w (algebraMap B (RatFunc Fq) x) ≤ 1) :
    ∀ (x : B), (algebraMap B (RatFunc Fq) x).denom = 1 := by
  revert hB
  contrapose!
  rintro ⟨b, hb⟩
  have hb0 : ((algebraMap B (RatFunc Fq)) b).denom ≠ 0 :=
    RatFunc.denom_ne_zero ((algebraMap B (RatFunc Fq)) b)
  use b
  obtain ⟨p, hpi, hpdvd⟩ := WfDvdMonoid.exists_irreducible_factor
    (mt (fun hb ↦ (Monic.eq_one_of_isUnit (RatFunc.monic_denom _) hb)) hb) hb0
  set mp := IsDedekindDomain.HeightOneSpectrum.of_irreducible hpi
  use mp.valuation
  refine ⟨?_, FunctionField.inftyValuation_ne_adic mp, ?_⟩
  · sorry -- This is done in local fields, I am pretty sure
  · rw [← RatFunc.num_div_denom ((algebraMap B (RatFunc Fq)) b), Valuation.map_div,
      div_eq_mul_inv]
    have : 1 ≤ mp.valuation ((algebraMap Fq[X] (RatFunc Fq)) ((algebraMap B (RatFunc Fq)) b).num) := by
      rw [← not_lt, IsDedekindDomain.HeightOneSpectrum.valuation_lt_one_iff_dvd,
          IsDedekindDomain.HeightOneSpectrum.of_irreducible_asIdeal,
          span_singleton_dvd_span_singleton_iff_dvd]
      by_contra!
      apply Irreducible.not_unit hpi
      exact IsCoprime.isUnit_of_dvd' (RatFunc.isCoprime_num_denom _) this hpdvd
    rw [eq_of_le_of_le (IsDedekindDomain.HeightOneSpectrum.valuation_le_one mp _) this,
      one_mul, one_lt_inv₀ (by simp [Valuation.pos_iff, hb0]),
      IsDedekindDomain.HeightOneSpectrum.valuation_lt_one_iff_dvd,
      IsDedekindDomain.HeightOneSpectrum.of_irreducible_asIdeal,
      span_singleton_dvd_span_singleton_iff_dvd]
    exact hpdvd

lemma polynomialRing_isCoeffRing [DecidableEq (RatFunc Fq)] :
  IsCoeffRing (RatFunc Fq) (FunctionField.inftyValuation Fq) (Polynomial Fq) where
  reg  := fun p w hw hwv ↦ by
    obtain ⟨u, hu⟩ := RatFunc.OstrowskiFqT_regular _ hwv
    rw [hu]
    exact IsDedekindDomain.HeightOneSpectrum.valuation_le_one u p
  univ := fun B _ _ hB ↦ by
    have hdenom : ∀ (x : B), (algebraMap B (RatFunc Fq) x).denom = 1 := coeffRing_univ_denom _ _ hB
    have hnum : ∀ (x : B), (algebraMap B (RatFunc Fq) x).num = (algebraMap B (RatFunc Fq) x) := by
      intro x
      conv_rhs => rw [← RatFunc.num_div_denom (algebraMap B (RatFunc Fq) x)]
      simp only [hdenom, _root_.map_one, div_one]
      rfl
    /- These two proofs are very similar and feel inefficient. TODO : optimize-/
    have hmul : ∀ (x y : B), (algebraMap B (RatFunc Fq) (x * y)).num =
        (algebraMap B (RatFunc Fq) x).num * (algebraMap B (RatFunc Fq) y).num := by
          intro x y
          obtain h := RatFunc.num_denom_mul ((algebraMap B (RatFunc Fq)) x) ((algebraMap B (RatFunc Fq)) y)
          simp_all
          suffices (((algebraMap B (RatFunc Fq)) x * (algebraMap B (RatFunc Fq)) y).denom = 1) by
            simp [this]
          rw [← Polynomial.Monic.isUnit_iff (RatFunc.monic_denom _)]
          apply isUnit_of_dvd_one
          convert RatFunc.denom_mul_dvd ((algebraMap B (RatFunc Fq)) x) ((algebraMap B (RatFunc Fq)) y)
          simp [hdenom]
    have hadd : ∀ (x y : B), (algebraMap B (RatFunc Fq) (x + y)).num =
        (algebraMap B (RatFunc Fq) x).num + (algebraMap B (RatFunc Fq) y).num := by
      intro x y
      obtain h := RatFunc.num_denom_add ((algebraMap B (RatFunc Fq)) x) ((algebraMap B (RatFunc Fq)) y)
      simp_all
      suffices (((algebraMap B (RatFunc Fq)) x + (algebraMap B (RatFunc Fq)) y).denom = 1) by
        simp [this]
      rw [← Polynomial.Monic.isUnit_iff (RatFunc.monic_denom _)]
      apply isUnit_of_dvd_one
      convert RatFunc.denom_add_dvd ((algebraMap B (RatFunc Fq)) x) ((algebraMap B (RatFunc Fq)) y)
      simp [hdenom]
    set f : B →+* Polynomial Fq := {
      toFun     := fun x ↦ (algebraMap B (RatFunc Fq) x).num
      map_one'  := by simp only [_root_.map_one, RatFunc.num_one]
      map_mul'  := fun x y ↦ by simp only [hmul]
      map_zero' := by simp only [_root_.map_zero, RatFunc.num_zero]
      map_add'  := fun x y ↦ by simp only [hadd]
    } with hf
    use f
    ext x
    simp only [hf, RingHom.coe_comp, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
      Function.comp_apply]
    rw [← RatFunc.coePolynomial, hnum x]

end CoeffRing

section SkewPolynomial

open Multiplicative Valuation

class RingFrobData (R : Type*) (p k : outParam ℕ) where

-- The fact that `Fq` and `F` live in `Type` is forced by Mathlib
variable (R : Type*) (p k : ℕ) [CommRing R] [RingFrobData R p k] [CharP R p] [Fact (Nat.Prime p)]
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

variable (R : Type*) (p k : ℕ) [CommRing R] [RingFrobData R p k] [CharP R p] [Fact (Nat.Prime p)]
  (Fq : Type) [Field Fq] [Fintype Fq] [h_card : Fact (Fintype.card Fq = p^k)]
  (F : Type) [Field F] [Algebra (RatFunc Fq) F] [FunctionField Fq F]
  (v : Valuation F ℤₘ₀) [IsDiscrete v] [Algebra Fq R]

/- structure DrinfeldModule (γ : (coeffRing F v) →+* R) extends
    (coeffRing F v) →+* (SkewPolynomial R) where
  derivative := (coeff · 0).comp toFun = γ
  nontrivial := toFun ≠ C.comp γ -/

variable {R} {F}

@[ext]
structure DrinfeldModule {A : Type*} [CommRing A] [Algebra A F] [IsCoeffRing F v A]
    (γ : A →+* R) extends A →+* (SkewPolynomial R) where
  derivative : (coeff · 0).comp toFun = γ
  nontrivial : toFun ≠ C.comp γ

namespace DrinfeldModule

variable {A : Type*} [CommRing A] [Algebra A F] [IsCoeffRing F v A] {γ : A →+* R}

variable {p k v}

variable (ϕ : DrinfeldModule p k v γ)

instance : FunLike (DrinfeldModule p k v γ) A  (SkewPolynomial R) where
  coe ϕ := ϕ.toFun
  coe_injective' ϕ₁ ϕ₂ h := by ext; simp only [h]

section Rank

-- WIP

variable (ϕ : DrinfeldModule p k v γ)

-- We need API for degrees of skew polynomials.
-- This is a lemma about equivalence of valuations; we should postpone the proof until the
-- refactor of `IsDiscrete` is done.
-- Goss, Lemma 4.5.1.
lemma exists_nonzero_rank  :
    ∃ (r : ℤ), r ≠ 0 ∧
      ∀ (a : A), ofAdd (- (ϕ.toFun a).natDegree : ℤ) = v (algebraMap A F a) ^ r := sorry

-- Goss, Proposition 4.5.3. This seems hard to formalize.
lemma exists_nat_rank :
    ∃ (r : ℕ), 0 < r ∧
      ∀ (a : A), ofAdd (- (ϕ.toFun a).natDegree : ℤ) = v (algebraMap A F a) ^ r := by
  obtain ⟨r, hr0, hrA⟩ := exists_nonzero_rank ϕ
  have hrpos : 0 < r := sorry -- Goss, Proposition 4.5.3.
  use r.toNat, Int.lt_toNat.mpr hrpos
  simp only [hrA, ← zpow_natCast, Int.toNat_of_nonneg (le_of_lt hrpos), implies_true]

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
