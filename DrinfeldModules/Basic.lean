import DrinfeldModules.CoeffRing.Basic
import DrinfeldModules.ForMathlib.Algebra.SkewPolynomial.Degree.Units
import DrinfeldModules.ForMathlib.NumberTheory.FunctionField.Rosen.PrimeDegreeFinite
import DrinfeldModules.ForMathlib.NumberTheory.FunctionField
import Mathlib.Analysis.AbsoluteValue.Equivalence
import Mathlib.Topology.Algebra.Valued.NormedValued
import Mathlib.RingTheory.Valuation.Extension

set_option autoImplicit false -- DO NOT DELETE BEFORE PRing
set_option linter.unusedSectionVars false -- TODO: Delete and reorganize

universe u

noncomputable section

section PRs

section Submonoid

variable {R : Type*} [Monoid R] (S : Submonoid R)

-- TODO : PR?
theorem IsUnit.of_submonoid (a : S) (h : IsUnit a) : IsUnit (a : R) := by
  rw [isUnit_iff_exists] at *
  obtain ⟨b, left, right⟩ := h
  refine ⟨b, by simpa [Subtype.ext_iff] using left, by simpa [Subtype.ext_iff] using right⟩

end Submonoid

end PRs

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

@[nolint unusedArguments]
instance iterateFrobenius.MulSemiringAction [RingFrobData R p k] :
    MulSemiringAction (Multiplicative ℕ) R :=
  MulSemiringAction.compHom _ (powersHom _ (iterateFrobenius R p k))

lemma smul_def {c : Multiplicative ℕ} {x : R} :
    c • x = (iterateFrobenius R p k)^[toAdd c] x := rfl

instance [RingFrobData R p k] [IsReduced R] : NoZeroSMulDivisors' (Multiplicative ℕ) R where
  eq_zero_of_smul_eq_zero {c} {x} h := by
    rwa [smul_def, ← iterate_map_zero (iterateFrobenius R p k) (toAdd c),
      (Function.Injective.iterate (iterateFrobenius_inj R p k) (toAdd c) ).eq_iff] at h

-- TODO: delete one of the duplicates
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
structure DrinfeldModule {A : Type u} [CommRing A] [Algebra A F] [FaithfulSMul A F]
    [IsCoeffRing Fq v A] (γ : A →+* R) extends A →+* (SkewPolynomial R) where
  derivative : (coeff · 0).comp toFun = γ
  nontrivial : toFun ≠ C.comp γ

namespace DrinfeldModule

variable {A : Type u} [CommRing A] [Algebra A F] [FaithfulSMul A F] [IsCoeffRing Fq v A] {γ : A →+* R}

variable {p k v}

variable (ϕ : DrinfeldModule p k Fq v γ)

instance : FunLike (DrinfeldModule p k Fq v γ) A (SkewPolynomial R) where
  coe ϕ := ϕ.toFun
  coe_injective' ϕ₁ ϕ₂ h := by ext; simp at h; simp [h];

initialize_simps_projections DrinfeldModule (toFun → apply)

-- X : This would be nice but the data is missing `Fq` and `F`.

-- attribute [coe] DrinfeldModule.toRingHom

-- instance : Coe (DrinfeldModule p k Fq v γ) (A →+* SkewPolynomial R) :=
--   ⟨DrinfeldModule.toRingHom⟩

-- theorem toRingHom_eq_coe : ϕ.toRingHom = ϕ := rfl

omit [v.IsRankOneDiscrete] in
lemma apply (a : A) : ϕ a = ϕ.toFun a := rfl


@[simp]
theorem derivative_apply (a : A) : (ϕ a).coeff 0 = γ a :=
  funext_iff.mp ϕ.derivative a

instance : RingHomClass (DrinfeldModule p k Fq v γ) A (SkewPolynomial R) where
  map_zero := by simp [apply]
  map_one  := by simp [apply]
  map_mul  := by simp [apply]
  map_add  := by simp [apply]

@[simp]
lemma toFun_coe (a : A) : ϕ.toFun a = ϕ a := rfl

@[simp]
lemma toRingHom_coe (a : A) : ϕ.toRingHom a = ϕ a := rfl

section Rank

variable (ϕ : DrinfeldModule p k Fq v γ)

variable (A) [Algebra.IsSeparable (K_aux Fq v) F]
variable [NoZeroDivisors R] [NoZeroSMulDivisors' (Multiplicative ℕ) R] [Nontrivial R]

-- TODO: move to [SkewPolynomial]
instance : NoZeroDivisors (SkewPolynomial R) where
  eq_zero_or_eq_zero_of_mul_eq_zero {p} {q} hpq := by
    simp_all only [← leadingCoeff_eq_zero, leadingCoeff_mul, mul_eq_zero,
      φ_iterate_apply]
    rcases hpq with hp | hq
    · exact Or.inl hp
    · exact Or.inr (NoZeroSMulDivisors'.eq_zero_of_smul_eq_zero hq)

-- TODO: move to [SkewPolynomial]
instance [Nontrivial R] : IsDomain (SkewPolynomial R) :=
  NoZeroDivisors.to_isDomain _

-- TODO : optimize
open RingHom in
include Fq in
lemma injective : Injective ϕ := by
  by_contra!
  have h : IsField (A ⧸ (ker ϕ.toRingHom)) := by
    rw [← Ideal.Quotient.maximal_ideal_iff_isField_quotient]
    letI instD := IsCoeffRing.isDedekindDomain Fq v A
    apply Ideal.IsPrime.isMaximal
    · exact RingHom.ker_isPrime ..
    · simpa [← RingHom.injective_iff_ker_eq_bot ..] using this
  replace h : IsField (ϕ.range) := by
    apply MulEquiv.isField h (RingHom.quotientKerEquivRange ϕ.toRingHom).symm
  replace h (a : A) (h0 : (⟨ϕ a, ϕ.mem_range_self _⟩  : ϕ.range) ≠ 0) :
    IsUnit (⟨ϕ a, ϕ.mem_range_self _⟩  : ϕ.range) := by
    rw [isUnit_iff_exists]
    obtain ⟨b ,left⟩ := h.mul_inv_cancel h0
    refine ⟨b, left, by rwa [h.mul_comm] at left⟩
  replace h (a : A) (h0 : ϕ a ≠ 0) : IsUnit (ϕ a) :=
    IsUnit.of_submonoid _ _ (h a (by simp [h0, Subtype.ext_iff]))
  simp [SkewPolynomial.isUnit_iff] at h
  obtain ⟨x, hx⟩ := by simpa [funext_iff] using DrinfeldModule.nontrivial ϕ
  by_cases h0 : ϕ x = 0
  · simp [← ϕ.derivative_apply Fq x, h0] at hx
  · obtain ⟨r, hr, heq⟩ := h x h0
    rw [← heq] at hx
    rw [SkewPolynomial.ext_iff] at heq
    replace heq := by simpa using heq 0
    aesop

instance inst_isFractionRing : IsFractionRing (coeffRing Fq v) F :=
  letI : FiniteDimensional (↥(K_aux Fq v)) F := by exact
    instFiniteDimensionalSubtypeMemIntermediateFieldK_aux Fq v
  IsIntegralClosure.isFractionRing_of_finite_extension
    (R_aux Fq v) (K_aux Fq v) F (coeffRing Fq v)

variable {Fq} [DecidableEq (SkewPolynomial R)]

def deg_tau_valuation  :
    Valuation A ℤᵐ⁰ where
  toFun a := if ϕ a = 0 then 0 else exp ((ϕ a).natDegree : ℤ)
  map_zero' := by simp only [map_zero, ↓reduceIte]
  map_one'  := by simp only [map_one, one_ne_zero, ↓reduceIte, natDegree_one, CharP.cast_eq_zero,
    exp_zero]
  map_mul' a b := by
    have (hb : ϕ b ≠ 0) : (⇑φ)^[(ϕ a).natDegree] (ϕ b).leadingCoeff ≠ 0 := by
      have hinj : Injective (φ)^[(ϕ a).natDegree] := (iterateFrobenius_inj R p k).iterate (ϕ a).natDegree
      contrapose! hb
      rw [← leadingCoeff_eq_zero, ← hinj.eq_iff, iterate_map_zero φ (ϕ a).natDegree, hb]
    split_ifs <;> simp_all
  map_add_le_max' a b := by
    aesop (add norm [natDegree_add_le_or])

theorem deg_tau_valuation_nontrivial : ∃ a, 1 < deg_tau_valuation A ϕ a := by
  simp [deg_tau_valuation]
  by_contra!
  have (a : A) : ϕ a = (C ∘ γ) a := by
    ext n
    by_cases h0 : ϕ a = 0
    · by_cases hn : n = 0
      · simp [hn]
      · simp_all [SkewPolynomial.coeff_C]
    · specialize this a
      simp only [if_neg h0, ← exp_zero, exp_le_exp, Int.natCast_nonpos_iff] at this
      rw [SkewPolynomial.eq_C_of_natDegree_eq_zero this]
      simp
  apply DrinfeldModule.nontrivial ϕ
  simpa [funext_iff] using this

variable (v)
def deg_valuation : Valuation A ℤᵐ⁰ where
  toFun a   := v (algebraMap A F a)
  map_zero' := by simp
  map_one'  := by simp
  map_mul'  := by simp
  map_add_le_max' := by simp

variable (Fq) in
def IsCoeffRing.isFractionRing : IsFractionRing A F := by
  rw [IsFractionRing.isFractionRing_iff_of_base_ringEquiv F (isCoeffRingEquivCoeffRing Fq v A)]
  convert inst_isFractionRing Fq
  congr 1
  simp only [RingEquiv.toRingHom_eq_coe, Algebra.algebraMap_self, Subalgebra.toSubsemiring_subtype,
    RingHomCompTriple.comp_eq]
  ext x
  obtain ⟨y, hy⟩ := (isCoeffRingEquivCoeffRing Fq v A).surjective x
  rw [show x = isCoeffRingEquivCoeffRing Fq v A y by rw [hy]]
  simp only [RingHom.coe_comp, RingHom.coe_coe, comp_apply, RingEquiv.symm_apply_apply,
    Subalgebra.coe_val]
  rw [isCoeffRingEquivCoeffRing_apply]
  all_goals aesop

def deg_tau_valuation_lift [DecidableEq (SkewPolynomial R)] [NoZeroDivisors R] [Nontrivial R] :
    Valuation F ℤᵐ⁰ := by
  obtain hFrac : IsFractionRing A F := IsCoeffRing.isFractionRing Fq v A
  apply Valuation.extendToLocalization (S := nonZeroDivisors A) (deg_tau_valuation A ϕ) _ F
  intro x hx
  simp [deg_tau_valuation]
  suffices ¬ϕ x = ϕ 0 by simp_all
  letI : Nontrivial A := IsCoeffRing.nontrivial F A
  refine Injective.ne (DrinfeldModule.injective ..) (nonZeroDivisors.ne_zero hx)

@[simp]
theorem deg_tau_valuation_lift_apply_algebraMap (a : A) :
    deg_tau_valuation_lift v A ϕ (algebraMap _ F a) = deg_tau_valuation A ϕ a := by
  simp [deg_tau_valuation_lift]

instance : (deg_valuation v A).HasExtension v := by
  refine { val_isEquiv_comap := ?_ }
  simp [deg_valuation, Valuation.IsEquiv]

variable [Algebra.IsSeparable (RatFunc Fq) F] [Nontrivial R]

theorem deg_tau_valuation_lift_nontrivial :
    ∃ a : A, 1 < deg_tau_valuation_lift v A ϕ (algebraMap _ F a) := by
  obtain ⟨a, ha⟩ := deg_tau_valuation_nontrivial A ϕ
  use a
  simp [ha]

instance deg_tau_valuation_lift.isRankOneDiscrete :
    (deg_tau_valuation_lift v A ϕ).IsRankOneDiscrete := by
    have : Nontrivial ↥(MonoidWithZeroHom.valueGroup (deg_tau_valuation_lift v A ϕ)) := by
      obtain ⟨x, hx⟩ := deg_tau_valuation_lift_nontrivial v A ϕ
      use 1
      use (⟨( Units.mk0 ((deg_tau_valuation_lift v A ϕ) (algebraMap A F x))
        (by intro h; simp [h] at hx) : ℤᵐ⁰ˣ), by
          apply MonoidWithZeroHom.mem_valueGroup
          simp [- deg_tau_valuation_lift_apply_algebraMap]⟩ :
          (MonoidWithZeroHom.valueGroup (deg_tau_valuation_lift v A ϕ)))
      simpa [Subtype.ext_iff, ← Units.val_inj] using hx.ne
    apply Valuation.IsRankOneDiscrete.mk' (deg_tau_valuation_lift v A ϕ)

lemma deg_tau_valuation_equiv_deg_valuation [NoZeroDivisors R] [Nontrivial A]
    [DecidableEq (SkewPolynomial R)] :
    (deg_tau_valuation_lift v A ϕ).IsEquiv v := by
  by_contra! hnEquiv
  obtain ⟨a, ha⟩ := deg_tau_valuation_lift_nontrivial v A ϕ
  obtain hreg := IsCoeffRing.reg Fq (v := v) (A := A) a (deg_tau_valuation_lift v A ϕ)
  specialize hreg hnEquiv
  grind only

lemma _root_.Valuation.exists_surjective_isEquiv_of_isRankOneDiscrete {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation K Γ) [IsRankOneDiscrete v] :
    ∃ (w : Valuation K ℤᵐ⁰) (hw : Surjective w), v.IsEquiv w := by
  sorry


theorem IsEquiv.log_pos_iff_log_pos {K Γ : Type*} [Field K] {v w : Valuation K ℤᵐ⁰}
    (hv : IsRankOneDiscrete v) (hw : IsRankOneDiscrete w) (h : v.IsEquiv w) {a : K} (ha₀ : a ≠ 0)
    (ha₁ : w a ≠ 1) :
    0 < (w a).log ↔ 0 < (v a).log := by
  rw [WithZero.lt_log_iff_exp_lt]
  rw [WithZero.lt_log_iff_exp_lt]
  simp only [exp_zero]
  rw [← le_iff_le_iff_lt_iff_lt]
  exact h.symm.le_one_iff_le_one
  sorry
  sorry

theorem _root_.Valuation.IsEquiv.log_mul_log_eq_log_mul_log' {K : Type*} [Field K]
    {v w : Valuation K ℤᵐ⁰} [IsRankOneDiscrete v] [IsRankOneDiscrete w] (h : v.IsEquiv w)
    {a b : K} (ha₀ : a ≠ 0) (ha₁ : v a ≠ 1) (hb₀ : b ≠ 0) (hb₁ : v b ≠ 1) :
    (w a).log * (v b).log = (v a).log * (w b).log := by
  by_contra! h_ne
  wlog ha : 1 < v a generalizing a b
  · apply this (inv_ne_zero ha₀) (by simpa) hb₀ hb₁ (by simpa)
    simpa using one_lt_inv_iff₀.mpr ⟨v.pos_iff.mpr ha₀, ha₁.lt_of_le (not_lt.1 ha)⟩
  wlog hb : 1 < v b generalizing a b
  · apply this ha₀ ha₁ (inv_ne_zero hb₀) (by simpa) (by simpa) ha
    simpa using one_lt_inv_iff₀.mpr ⟨v.pos_iff.mpr hb₀, hb₁.lt_of_le (not_lt.1 hb)⟩
  wlog h_lt : (w a).log * (v b).log < (v a).log * (w b).log generalizing a b
  · sorry
  --have hwa := h.one_lt_one_iff.1 ha
  --have hwb := h.one_lt_iff.1 hb
  sorry

theorem _root_.Valuation.IsEquiv.log_mul_log_eq_log_mul_log {K : Type*} [Field K]
    {v w : Valuation K ℤᵐ⁰} [IsRankOneDiscrete v] [IsRankOneDiscrete w] (h : v.IsEquiv w)
    {a b : K} (ha₀ : a ≠ 0) (ha₁ : v a ≠ 1) (hb₀ : b ≠ 0) (hb₁ : v b ≠ 1) :
    (w a).log * (v b).log = (v a).log * (w b).log := by
  by_contra! h_ne
  wlog ha : v a < 1 generalizing a b
  · apply this (inv_ne_zero ha₀) (by simpa) hb₀ hb₁ (by simpa)
    simp only [map_inv₀, inv_lt_one_iff₀, le_zero_iff, map_eq_zero]
    right
    simp only [not_lt] at ha
    sorry
    --simpa using one_lt_inv_iff₀.mpr ⟨v.pos_iff.mpr ha₀, by apply?⟩
  wlog hb : v b < 1generalizing a b
  · apply this ha₀ ha₁ (inv_ne_zero hb₀) (by simpa) (by simpa) ha
    sorry --simpa using one_lt_inv_iff₀.mpr ⟨v.pos_iff.mpr hb₀, hb₁.lt_of_le (not_lt.1 hb)⟩
  wlog h_lt : (w a).log * (v b).log < (v a).log * (w b).log generalizing a b
  · sorry
  have hwa := h.lt_one_iff_lt_one.1 ha
  have hwb := h.lt_one_iff_lt_one.1 hb
  sorry

lemma _root_.WithZero.log_eq_log {M : Type*} [AddMonoid M] {x y : Mᵐ⁰} (hx : x ≠ 0) (hy : y ≠ 0) :
    log x = log y ↔ x = y := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  rwa [← WithZero.exp_inj, WithZero.exp_log hx, WithZero.exp_log hy] at h

lemma _root_.WithZero.log_eq_zero_iff {M : Type*} [AddMonoid M] (x : Mᵐ⁰):
    log x = 0 ↔ x = 0 ∨ x = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rcases h with h | h <;> simp [h]⟩
  by_cases hx : x = 0
  · exact Or.inl hx
  · rw [← WithZero.exp_inj, WithZero.exp_log hx, WithZero.exp_zero] at h
    exact Or.inr h

section

variable {L : Type*} [Field L] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
  (v : Valuation L Γ₀)

/-- The norm function determined by a rank one valuation on a field `L`. -/
def _root_.Valuation.norm [hv : RankOne v] : L → ℝ := fun x : L => hv.hom (v x)

lemma _root_.Valuation.norm_def [hv : RankOne v] (x : L) : v.norm x = hv.hom (v x) := rfl

def _root_.Valuation.IsRankOneDiscrete.rankOne {v : Valuation L ℤᵐ⁰} [hv : IsRankOneDiscrete v]
    {e : NNReal} (he : 1 < e) : RankOne v where
  exists_val_nontrivial := sorry
  hom :=  WithZeroMulInt.toNNReal (ne_of_gt (lt_trans zero_lt_one he))
  strictMono' := WithZeroMulInt.toNNReal_strictMono he

@[simps]
def _root_.Valuation.IsRankOneDiscrete.absoluteValue {v : Valuation L ℤᵐ⁰}
    [hv : IsRankOneDiscrete v] {e : NNReal} (he : 1 < e) : AbsoluteValue L ℝ :=
  letI : v.RankOne := hv.rankOne he
  {
    toFun    := v.norm
    map_mul' := sorry
    nonneg'  := sorry
    eq_zero' := sorry
    add_le'  := sorry
  }

end

lemma _root_.Valuation.IsEquiv_iff_norm_isEquiv {K : Type*} [Field K]
    {v w : Valuation K ℤᵐ⁰} [hv : IsRankOneDiscrete v] [hw : IsRankOneDiscrete w]
    {e : NNReal} (he : 1 < e) :
    v.IsEquiv w ↔ (hv.absoluteValue he).IsEquiv (hw.absoluteValue he) := by
  letI : v.RankOne := hv.rankOne he
  letI : w.RankOne := hw.rankOne he
  simp only [Valuation.IsEquiv, AbsoluteValue.IsEquiv, IsRankOneDiscrete.absoluteValue_apply,
    v.norm_def, NNReal.coe_le_coe, w.norm_def, StrictMono.le_iff_le (RankOne.strictMono v),
    StrictMono.le_iff_le (RankOne.strictMono w)]

lemma _root_.Valuation.IsEquiv_iff {K : Type*} [Field K]
    {v w : Valuation K ℤᵐ⁰} [hv : IsRankOneDiscrete v] [hw : IsRankOneDiscrete w] :
    v.IsEquiv w ↔ ∃ (n : ℤ) (d : ℤ), 0 < n ∧ 0 < d ∧ ∀ (r : K), v r ^ d = w r ^ n := by
  letI : v.RankOne := hv.rankOne one_lt_two
  letI : w.RankOne := hw.rankOne one_lt_two
  obtain ⟨a, ha0, ha1⟩  : w.IsNontrivial := inferInstance
  refine ⟨fun h ↦ ?_, fun ⟨n, d, hn0, hd0, h⟩ r s ↦ ?_⟩
  · rw [v.IsEquiv_iff_norm_isEquiv one_lt_two, AbsoluteValue.isEquiv_iff_exists_rpow_eq] at h
    obtain ⟨c, hc_pos, h_eq⟩ := h
    simp only [IsRankOneDiscrete.absoluteValue_apply, funext_iff, v.norm_def, w.norm_def] at h_eq
    specialize h_eq a -- take log_2 and deduce c is rational
    sorry
  · sorry --easy direction

lemma _root_.Valuation.IsEquiv_iff' {K : Type*} [Field K]
    {v w : Valuation K ℤᵐ⁰} [IsRankOneDiscrete v] [IsRankOneDiscrete w] :
    v.IsEquiv w ↔ ∃ (n : ℤ) (d : ℤ), 0 < n ∧ 0 < d ∧ ∀ (r : K), v r ^ d = w r ^ n := by
  refine ⟨fun h ↦ ?_, fun ⟨n, d, hn0, hd0, h⟩ r s ↦ ?_⟩
  · --let a : Uniformizer v := v.instNonemptyUniformizer.some
    obtain ⟨a, ha0, ha1⟩  : w.IsNontrivial := inferInstance
    set n := WithZero.log (v a) with hn
    set d := WithZero.log (w a) with hd
    have hn0 : n ≠ 0 := by
      simp only [hn, ne_eq]
      simp only [log_eq_zero_iff, map_eq_zero, not_or]
      sorry
    have hd0 : d ≠ 0 := sorry
    refine ⟨|n|, |d|, ?_, ?_, ?_⟩
    · simp only [abs_pos, ne_eq]
      sorry
    · sorry
    · intro x
      rcases eq_or_ne x 0 with rfl | hx0
      · simp only [map_zero]
        rw [zero_zpow, zero_zpow]
        · simp [hn0]
        · simp [hd0]
      · rcases eq_or_ne (w x) 1 with hb1 | hb1
        · simp [hb1, h.eq_one_iff_eq_one.2]
        · have hv_log : max (v a).log 0 = (v a).log := sorry
          have hw_log : max (w a).log 0 = (w a).log := sorry
          simp only [hd, hn]
          rw [← WithZero.log_eq_log]
          simp only [log_zpow, Int.zsmul_eq_mul]
          suffices (w a).log * (v x).log = (v a).log * (w x).log by
            sorry
          exact h.log_mul_log_eq_log_mul_log (w.ne_zero_iff.mp ha0)
            (by rwa [ne_eq, h.eq_one_iff_eq_one]) hx0 (by rwa [ne_eq, h.eq_one_iff_eq_one])
          · rw [ne_eq]
            rw [zpow_eq_zero_iff]
            sorry
            sorry
          · sorry
  · sorry/- have hv : v r ≤ v s ↔ (v r)^d ≤ (v s)^d := by
      rw [pow_le_pow_iff_left₀ zero_le' zero_le' ]
    have hw : w r ≤ w s ↔ (w r)^n ≤ (w s)^n := by
      rw [pow_le_pow_iff_left₀ zero_le' zero_le' hn0]
    rw [hv, hw, h r, h s] -/

#exit


lemma _root_.Valuation.IsEquiv_iff {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
    {v w : Valuation K Γ} (hv : IsRankOneDiscrete v) (hw : IsRankOneDiscrete w) :
    v.IsEquiv w ↔ ∃ (n : ℕ) (d : ℕ), n ≠ 0 ∧ d ≠ 0 ∧ ∀ (r : K), v r ^ d = w r ^ n := by
  refine ⟨fun h ↦ ?_, fun ⟨n, d, hn0, hd0, h⟩ r s ↦ ?_⟩
  · obtain ⟨a, ha0, ha1⟩  : w.IsNontrivial := inferInstance
    let n := WithZero.log (w a)
    sorry
  · have hv : v r ≤ v s ↔ (v r)^d ≤ (v s)^d := by
      rw [pow_le_pow_iff_left₀ zero_le' zero_le' hd0]
    have hw : w r ≤ w s ↔ (w r)^n ≤ (w s)^n := by
      rw [pow_le_pow_iff_left₀ zero_le' zero_le' hn0]
    rw [hv, hw, h r, h s]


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

instance : Algebra Fq ↥v.valuationSubring := sorry

instance : IsScalarTower Fq (↥v.valuationSubring) F := sorry

instance : FiniteDimensional Fq (IsLocalRing.ResidueField ↥v.valuationSubring) := inferInstance

variable (v Fq)

-- TODO: this is in PrimeDegreeFinite file
def d_v : ℕ := Valuation.degree Fq v.valuationSubring

variable {v}

lemma d_v_pos : 0 < d_v Fq v := by sorry

-- TODO: define I-torsion

-- Goss, Lemma 4.5.1. / Rosen Proposition 13.7
lemma exists_nonzero_rank :
    ∃ (n : ℕ) (d : ℕ), n ≠ 0 ∧ d ≠ 0 ∧
      ∀ (a : A), (deg_tau_valuation A ϕ a)^d = v (algebraMap A F a) ^ (n * (d_v Fq v)) := sorry

-- Goss, Proposition 4.5.3. This seems hard to formalize.
-- See also proof of Theorem 13.1 in Rosen
lemma exists_nat_rank :
    ∃ (r : ℕ), 0 < r ∧
      ∀ (a : A), deg_tau_valuation A ϕ a = v (algebraMap A F a) ^ (r * d_v Fq v) := by
  obtain ⟨n, d, hn0, hd0, hndA⟩ := exists_nonzero_rank Fq ϕ
  have hd1 : d = 1 := sorry -- Goss, Proposition 4.5.3.
  use n, Nat.zero_lt_of_ne_zero hn0
  simp only [hd1, pow_one] at hndA
  simp [hndA, ← zpow_natCast]

/-- The rank of a Drinfeld module `ϕ` is the positive natural number `r` such that, for all `a`
  in the coefficient ring `A`, `deg_τ (ϕₐ) = r * addv(a)`, where `addv` denotes the additive
  valuation associated to `v`. -/
def rank : ℕ := (exists_nat_rank Fq ϕ).choose

lemma rank_pos : 0 < rank Fq ϕ := (exists_nat_rank Fq ϕ).choose_spec.1

lemma deg_tau_valuation_eq_valuation_pow_rank :
    ∀ (a : A), deg_tau_valuation A ϕ a = v (algebraMap A F a) ^ (rank Fq ϕ * d_v Fq v) :=
  (exists_nat_rank Fq ϕ).choose_spec.2

end Rank

section Morphism

variable (ϕ₁ ϕ₂ : DrinfeldModule p k Fq v γ)

variable {Fq} in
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
  [Algebra.IsSeparable (K_aux Fq v) F] -- X : I needed to add this.

-- Goss, Remarks. 4.5.5 - 3
lemma rank_eq_of_nonzero_morphism [NoZeroDivisors R] {P : Morphism ϕ₁ ϕ₂} (hP : P ≠ 0) :
    ϕ₁.rank Fq = ϕ₂.rank Fq := by
  have h₁ := deg_tau_valuation_eq_valuation_pow_rank Fq ϕ₁
  have h₂ := deg_tau_valuation_eq_valuation_pow_rank Fq ϕ₂
  have heq : ∀ a : A, deg_tau_valuation A ϕ₁ a = deg_tau_valuation A ϕ₂ a := by
    intro a
    have h : (P.poly * ϕ₁ a).degree = (ϕ₂ a * P.poly).degree := by
      rw [P.comm a]
    rw [SkewPolynomial.degree_mul, SkewPolynomial.degree_mul, add_comm] at h
    have : IsRightCancelAdd ℕ := inferInstance
    rw [WithBot.add_right_inj (by simp [(Morphism.ne_zero_iff _ _ _).mp hP])] at h
    simp only [deg_tau_valuation, coe_mk, MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk]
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

end DrinfeldModule

--#lint
