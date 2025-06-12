import DrinfeldModules.ForMathlib.Algebra.SkewPolynomial.Degree.Definitions
import DrinfeldModules.ForMathlib.NumberTheory.FunctionField.Ostrowski
import Mathlib.NumberTheory.ClassNumber.Finite

set_option autoImplicit false -- DO NOT DELETE BEFORE PRing

noncomputable section

/- TODO : probably PR this.-/
section RatFunc

variable {K : Type} [Field K] {x y : RatFunc K}

theorem RatFunc.mul_denom_eq_one  (hxd : x.denom = 1) (hyd : y.denom = 1) :
    (x * y).denom = 1 := by
  apply Polynomial.Monic.eq_one_of_isUnit (RatFunc.monic_denom _) (isUnit_of_dvd_one _)
  convert RatFunc.denom_mul_dvd x y
  simp only [hxd, hyd, mul_one]

theorem RatFunc.mul_num_of_denom_eq_one (hxd : x.denom = 1) (hyd : y.denom = 1) :
    (x * y).num = x.num * y.num := by
  simpa [mul_one, hxd, hyd, RatFunc.mul_denom_eq_one hxd hyd] using RatFunc.num_denom_mul x y

theorem RatFunc.add_denom_eq_one (hxd : x.denom = 1) (hyd : y.denom = 1) :
    (x + y).denom = 1 := by
  apply Polynomial.Monic.eq_one_of_isUnit (RatFunc.monic_denom _) (isUnit_of_dvd_one _)
  convert RatFunc.denom_add_dvd x y
  simp only [hxd, hyd, mul_one]

theorem RatFunc.add_num_of_denom_eq_one (hxd : x.denom = 1) (hyd : y.denom = 1) :
    (x + y).num = x.num + y.num := by
  simpa [mul_one, hxd, hyd, RatFunc.add_denom_eq_one hxd hyd] using RatFunc.num_denom_add x y

end RatFunc

open Function Multiplicative Set Valuation

section CoeffRing

variable (Fq : Type) [Field Fq] [Fintype Fq] (F : Type) [Field F] [Algebra (RatFunc Fq) F]
  [FunctionField Fq F] (v : Valuation F ℤₘ₀)

def coeffRing : Subring F where
  carrier   := {x : F | ∀ (w : Valuation F ℤₘ₀) (_ : ¬ w.IsEquiv v), w x ≤ 1}
  mul_mem'  := fun hx hy w hw ↦ by
    simp only [ne_eq, mem_setOf_eq, _root_.map_mul] at hx hy ⊢
    exact mul_le_one₀ (hx w hw) (WithZero.zero_le _) (hy w hw)
  one_mem'  := by simp [ne_eq, mem_setOf_eq, _root_.map_one, le_refl, implies_true]
  add_mem' ha hb w hw := le_trans (w.map_add _ _) (max_le (ha w hw) (hb w hw))
  zero_mem' := by simp [ne_eq, mem_setOf_eq, _root_.map_zero, zero_le', implies_true]
  neg_mem'  := by simp [ne_eq, mem_setOf_eq, Valuation.map_neg, imp_self, implies_true]

-- Q : Is this the right universal property?
class IsCoeffRing (A : Type) [CommRing A] [Algebra A F] : Prop where
  /- Injectivity. -/
  inj : Injective (algebraMap A F)
  /- Regularity condition. -/
  reg : ∀ (x : A) (w : Valuation F ℤₘ₀) (_ : ¬ w.IsEquiv v), w (algebraMap A F x) ≤ 1
  /- Universal condition. -/
  univ : ∀ (B : Type) [CommRing B] [Algebra B F],
    (∀ (x : B) (w : Valuation F ℤₘ₀) (_ : ¬ w.IsEquiv v), w (algebraMap B F x) ≤ 1) →
    ∃ (f : B →+* A), algebraMap B F = (algebraMap A F).comp f

/-
X: Should we ask for  `Algebra B A` instead?
-/

lemma IsCoeffRing.exists_nontrivial [IsDiscrete v] (A : Type) [CommRing A] [Algebra A F]
    [IsCoeffRing F v A] :
    ∃ a : A, v (algebraMap A F a) ≠ 0 ∧ v (algebraMap A F a) ≠ 1 := sorry

lemma coeffRing_isCoeffRing : IsCoeffRing F v (coeffRing F v) where
  inj := FaithfulSMul.algebraMap_injective (↥(coeffRing F v)) F
  reg  := by
    rintro ⟨x, hx⟩ w hw hwv
    simp only [coeffRing, ne_eq, ← Subring.mem_carrier, mem_setOf_eq] at hx
    exact hx w hw hwv
  univ := fun B _ _ hB ↦ by
    use RingHom.codRestrict (algebraMap B F) (coeffRing F v) hB; rfl

section ClassGroup

variable {F}

def foo' [IsDiscrete v] (A : Type) [CommRing A] [Algebra A F] [hA : IsCoeffRing F v A] :
    A →+* (coeffRing F v) :=
  RingHom.codRestrict (algebraMap A F) (coeffRing F v) hA.2

theorem Function.Injective.right_cancellable {α β γ : Sort*} [Nonempty β]
    {f : β → γ} (hf : Injective f) {g₁ g₂ : α → β} :
    f ∘ g₁ = f ∘ g₂ ↔ g₁ = g₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  ext x
  by_contra hx
  have h' : f ∘ g₁ ≠ f ∘ g₂ := by
    simp only [ne_eq, funext_iff, comp_apply, not_forall]
    exact ⟨x, fun a => hx (hf a)⟩
  exact h' h

theorem RingHom.Injective.right_cancellable {α β γ : Type*} [Ring α] [Ring β] [Ring γ]
    {f : β →+* γ} (hf : Injective f) {g₁ g₂ : α →+* β} :
    f.comp g₁ = f.comp g₂ ↔ g₁ = g₂ := by
  simp only [comp, mk.injEq, MonoidHom.mk.injEq, OneHom.mk.injEq]
  rw [Function.Injective.right_cancellable hf]
  simp only [DFunLike.coe_fn_eq]


def foo [IsDiscrete v] (A : Type) [CommRing A] [Algebra A F] [hA: IsCoeffRing F v A] :
    A ≃+* (coeffRing F v) := by
  refine RingEquiv.ofBijective (foo' v A) ?_
  obtain ⟨f, hf⟩ := (coeffRing_isCoeffRing F v).3 A hA.2
  obtain ⟨g, hg⟩ := hA.3 _ (coeffRing_isCoeffRing F v).2
  have : foo' v A = f := by
    simp only [foo'];
    ext
    simp only [hf, RingHom.codRestrict_apply, RingHom.coe_comp, comp_apply]
    rfl
  rw [this]
  refine bijective_iff_has_inverse.mpr ?_
  use g
  constructor
  · have : g.comp f = RingHom.id _ := by
      rw [hg, RingHom.comp_assoc] at hf
      nth_rewrite 1 [← RingHom.comp_id (algebraMap A F)] at hf
      rw [eq_comm]
      exact (RingHom.Injective.right_cancellable hA.inj).mp hf
    rw [Function.leftInverse_iff_comp]
    -- essentially done
    sorry
  · -- Same
    sorry

def w : Valuation (RatFunc Fq) ℤₘ₀ where
  toFun := fun f ↦ v (algebraMap (RatFunc Fq) F f)
  map_zero'       := sorry
  map_one'        := sorry
  map_mul'        := sorry
  map_add_le_max' := sorry

omit [Fintype Fq] [FunctionField Fq F] in
lemma w_def (f : RatFunc Fq) : w Fq v f = v (algebraMap (RatFunc Fq) F f) := rfl

-- This is isomorphic to Fq[t]
def R_aux : Subring (RatFunc Fq) := coeffRing (RatFunc Fq) (w Fq v)


instance : IsDomain (coeffRing F v) := sorry

open Classical

-- NOTE: I have changed `Type*` to `Type` because of problems with universes (TODO: revert)

--attribute [-instance] SubsemiringClass.toCommSemiring Subring.toCommRing

-- Get inspiration from `Polynomial.instEuclideanDomain`
instance : EuclideanDomain ↥(R_aux Fq v) :=
{(inferInstance : CommRing ↥(R_aux Fq v)) with
  quotient := sorry
  remainder := sorry
  quotient_zero := sorry
  quotient_mul_add_remainder_eq := sorry
  r := sorry
  r_wellFounded := sorry
  remainder_lt := sorry
  mul_left_not_lt := sorry}

instance inst_algebra : Algebra (R_aux Fq v) (coeffRing F v) := by
  apply RingHom.toAlgebra
  refine RingHom.codRestrict ((algebraMap (RatFunc Fq) F).comp (Subring.subtype (R_aux Fq v)))
   (coeffRing F v) ?_
  intro x v' hv'
  have hn : ¬(w Fq v').IsEquiv (w Fq v) := by
    -- by uniqueness of valuation extensions
    sorry --TODO
  exact (coeffRing_isCoeffRing (RatFunc Fq) (w Fq v)).1 x (w Fq v') hn

instance : Infinite ↥(R_aux Fq v) := sorry

--instance : IsPrincipalIdealRing (R_aux Fq v) := sorry

instance : IsDedekindDomain ↥(coeffRing F v) := sorry

instance inst : Algebra.IsAlgebraic (R_aux Fq v) (coeffRing F v) := sorry

def classGroup_equiv_of_ringEquiv {R S : Type} [CommRing R] [IsDomain R] [CommRing S]
    [IsDomain S] :
    ClassGroup R ≃* ClassGroup S :=
  sorry

-- w' is an AbsoluteValue version of w
-- Need to find how to define the basis.
def fintype_classGroup' {ι : Type*} [DecidableEq ι] [Fintype ι]
  (bS : Basis ι (R_aux Fq v) (coeffRing F v))
  (w' : AbsoluteValue ↥(R_aux Fq v) ℤ) :
    Fintype (ClassGroup (coeffRing F v)) := by
  classical
  have hw' : AbsoluteValue.IsAdmissible w' := sorry
  -- I am not sure how hard this will be.
  exact ClassGroup.fintypeOfAdmissibleOfAlgebraic  bS hw'

--TODO: add `[IsDomain A]` everywhere.
-- This should be immediate from the two previous defs.
def fintype_classGroup [IsDiscrete v] (A : Type) [CommRing A] [IsDomain A]
    [Algebra A F] [IsCoeffRing F v A] :
  Fintype (ClassGroup A) := sorry

--  {A : Type} [CommRing A] [Algebra A F] [IsCoeffRing F v A]

end ClassGroup

--TODO: move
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

/- TODO: Think about name -/
open IsDedekindDomain.HeightOneSpectrum in
lemma coeffRing_univ_denom (B : Type) [CommRing B] [Algebra B (RatFunc Fq)]
    [DecidableEq (RatFunc Fq)]
    (hB : ∀ (x : B) (w : Valuation (RatFunc Fq) ℤₘ₀)
      (_ : ¬ w.IsEquiv (FunctionField.inftyValuation Fq)), w (algebraMap B (RatFunc Fq) x) ≤ 1) :
    ∀ (x : B), (algebraMap B (RatFunc Fq) x).denom = 1 := by
  revert hB
  contrapose!
  rintro ⟨b, hb⟩
  have hb0 : ((algebraMap B (RatFunc Fq)) b).denom ≠ 0 :=
    RatFunc.denom_ne_zero ((algebraMap B (RatFunc Fq)) b)
  use b
  obtain ⟨p, hpi, hpdvd⟩ := WfDvdMonoid.exists_irreducible_factor
    (mt (fun hb ↦ (Monic.eq_one_of_isUnit (RatFunc.monic_denom _) hb)) hb) hb0
  set mp' := ofPrime (.span {p}) (by aesop (add safe Irreducible.prime)) --X: Maybe use this
  set mp := ofIrreducible_element hpi
  use mp.valuation _
  sorry
  /- refine ⟨?_, FunctionField.inftyValuation_ne_adic mp, ?_⟩
  · sorry -- This is done in local fields, I am pretty sure
  · rw [← RatFunc.num_div_denom ((algebraMap B (RatFunc Fq)) b), Valuation.map_div,
      div_eq_mul_inv]
    have : 1 ≤ mp.valuation ((algebraMap _ (RatFunc Fq)) ((algebraMap B (RatFunc Fq)) b).num) := by
      rw [← not_lt, valuation_lt_one_iff_dvd, of_irreducible_asIdeal,
          span_singleton_dvd_span_singleton_iff_dvd]
      exact fun this ↦ Irreducible.not_unit hpi
        (IsCoprime.isUnit_of_dvd' (RatFunc.isCoprime_num_denom _) this hpdvd)
    rw [eq_of_le_of_le (valuation_le_one mp _) this, one_mul,
      one_lt_inv₀ (by simp [Valuation.pos_iff, hb0]), valuation_lt_one_iff_dvd,
      of_irreducible_asIdeal, span_singleton_dvd_span_singleton_iff_dvd]
    exact hpdvd -/

lemma polynomialRing_isCoeffRing [DecidableEq (RatFunc Fq)] :
    IsCoeffRing (RatFunc Fq) (FunctionField.inftyValuation Fq) (Polynomial Fq) where
  inj := sorry
  reg p w hw hwv := by
   sorry/-  obtain ⟨u, rfl⟩ := RatFunc.OstrowskiFqT_regular _ hwv
    exact IsDedekindDomain.HeightOneSpectrum.valuation_le_one u p -/
  univ B _ _ hB := by
    have hdenom : ∀ (x : B), (algebraMap B (RatFunc Fq) x).denom = 1 := coeffRing_univ_denom _ _ hB
    have hnum (x : B) : (algebraMap B (RatFunc Fq) x).num = (algebraMap B (RatFunc Fq) x) := by
      conv_rhs => rw [← RatFunc.num_div_denom (algebraMap B (RatFunc Fq) x)]
      simp only [hdenom, _root_.map_one, div_one, RatFunc.coePolynomial]
    set f : B →+* Polynomial Fq := {
      toFun     := fun x ↦ (algebraMap B (RatFunc Fq) x).num
      map_one'  := by simp only [_root_.map_one, RatFunc.num_one]
      map_mul'  := fun x y ↦ by simpa using RatFunc.mul_num_of_denom_eq_one (hdenom x) (hdenom y)
      map_zero' := by simp only [_root_.map_zero, RatFunc.num_zero]
      map_add'  := fun x y ↦ by simpa using RatFunc.add_num_of_denom_eq_one (hdenom x) (hdenom y)
    } with hf
    use f
    ext x
    simp only [hf, RingHom.coe_comp, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
      Function.comp_apply]
    rw [← RatFunc.coePolynomial, hnum x]

end CoeffRing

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

/- structure DrinfeldModule (γ : (coeffRing F v) →+* R) extends
    (coeffRing F v) →+* (SkewPolynomial R) where
  derivative := (coeff · 0).comp toFun = γ
  nontrivial := toFun ≠ C.comp γ -/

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

lemma _root_.Valuation.IsEquiv_iff (v w : Valuation R ℤₘ₀) :
    v.IsEquiv w ↔ ∃ (n : ℤ) (d : ℕ), n ≠ 0 ∧ d ≠ 0 ∧ ∀ (r : R), v r^d = w r ^ n := by
  rw [Valuation.IsEquiv]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · sorry -- TODO
  · obtain ⟨n, d, hn0, hd0, h⟩ := h
    intro r s
    have hv : v r ≤ v s ↔ (v r)^d ≤ (v s)^d := by
      rw [pow_le_pow_iff_left₀ (WithZero.zero_le _) (WithZero.zero_le _) hd0]
    have hw : w r ≤ w s ↔ (w r)^n ≤ (w s)^n := sorry
    rw [hv, hw, h r, h s]

variable {A v}

-- We need API for degrees of skew polynomials.
-- This is a lemma about equivalence of valuations; we should postpone the proof until the
-- refactor of `IsDiscrete` is done.
-- Goss, Lemma 4.5.1.
lemma exists_nonzero_rank : -- TODO: r should be in ℚ, so we need to rephrase this.
    ∃ (n : ℤ) (d : ℕ), n ≠ 0 ∧ d ≠ 0 ∧
      ∀ (a : A), (ofAdd (- (ϕ.toFun a).natDegree : ℤ))^d = v (algebraMap A F a) ^ n := sorry

-- Goss, Proposition 4.5.3. This seems hard to formalize.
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
