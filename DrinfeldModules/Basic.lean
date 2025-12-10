import DrinfeldModules.CoeffRing.Basic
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

universe u

noncomputable section

open Function Multiplicative Set Valuation WithZero

/-- An auxiliary class packing together a type `R` and two natural numbers `p` and `k`, which
allows a ring `R` to be endowed with a `MulSemiringAction` instance induced by the `k`th iterated
Frobenius map (see `RingFrobData.mulSemiringAction`). -/
class RingFrobData (R : Type*) (p k : outParam ℕ) where

namespace RingFrobData

variable (R : Type*) (p k : ℕ) [CommRing R] [RingFrobData R p k] [CharP R p] [Fact (Nat.Prime p)]
  (Fq : Type*) [Field Fq] [Fintype Fq] [h_card : Fact (Fintype.card Fq = p^k)] [Algebra Fq R]

/-- The `MulSemiringAction` of `Multiplicative ℕ` on `R` induced by the `k`th iterated
  Frobenius map. -/
@[nolint unusedArguments]
instance mulSemiringAction [RingFrobData R p k] :
    MulSemiringAction (Multiplicative ℕ) R :=
  MulSemiringAction.compHom _ (powersHom _ (iterateFrobenius R p k))

lemma smul_def {c : Multiplicative ℕ} {x : R} :
    c • x = (iterateFrobenius R p k)^[toAdd c] x := rfl

instance [RingFrobData R p k] [IsReduced R] : NoZeroSMulDivisors' (Multiplicative ℕ) R where
  eq_zero_of_smul_eq_zero {c} {x} h := by
    rwa [smul_def, ← iterate_map_zero (iterateFrobenius R p k) (toAdd c),
      (Function.Injective.iterate (iterateFrobenius_inj R p k) (toAdd c) ).eq_iff] at h

instance : SMulCommClass (Multiplicative ℕ) Fq R where
  smul_comm m a r := by
    simp_all only [Algebra.smul_def, smul_mul', smul_def]
    congr
    rw [← iterateFrobenius_mul_apply, iterateFrobenius_def, ← RingHom.map_pow]
    congr
    rw [pow_mul]
    convert FiniteField.pow_card_pow (Multiplicative.toAdd m) a
    simp [h_card.out]

end RingFrobData

section DrinfeldModule

open SkewPolynomial

variable {R : Type u} (p k : ℕ) [CommRing R] [RingFrobData R p k] [CharP R p] [Fact (Nat.Prime p)]
  (Fq : Type u) [Field Fq] {F : Type u} [Field F] [Algebra Fq F] (v : Valuation F ℤᵐ⁰)
  -- [Algebra Fq R]
  --[Fintype Fq] [h_card : Fact (Fintype.card Fq = p^k)]
  --[Algebra (RatFunc Fq) F] [IsScalarTower Fq (RatFunc Fq) F]
  --[FunctionField Fq F]

-- TODO: maybe `IsCoeffRing` should extend `FaithfulSMul`.
@[ext]
structure DrinfeldModule {A : Type u} [CommRing A] [Algebra A F] [FaithfulSMul A F]
    [IsCoeffRing Fq v A] (γ : A →+* R) extends A →+* (SkewPolynomial R) where
  coeff_zero' : (coeff · 0).comp toFun = γ
  nontrivial : toFun ≠ C.comp γ

namespace DrinfeldModule

variable {A : Type u} [CommRing A] [Algebra A F] [FaithfulSMul A F] [IsCoeffRing Fq v A]
  {γ : A →+* R} (ϕ : DrinfeldModule p k Fq v γ)

variable {Fq p k v}

instance : FunLike (DrinfeldModule p k Fq v γ) A (SkewPolynomial R) where
  coe ϕ := ϕ.toFun
  coe_injective' ϕ₁ ϕ₂ h := by ext; simp at h; simp [h];

@[simp]
theorem coeff_zero (a : A) : (ϕ a).coeff 0 = γ a := funext_iff.mp ϕ.coeff_zero' a

--initialize_simps_projections DrinfeldModule (toFun → apply)

attribute [coe] DrinfeldModule.toRingHom

instance : CoeOut (DrinfeldModule p k Fq v γ) (A →+* SkewPolynomial R) :=
  ⟨DrinfeldModule.toRingHom⟩

lemma toFun_apply (a : A) : ϕ.toFun a = ϕ a := rfl

lemma toRingHom_apply (a : A) : ϕ.toRingHom a = ϕ a := rfl

instance : RingHomClass (DrinfeldModule p k Fq v γ) A (SkewPolynomial R) where
  map_zero := by simp [← toFun_apply]
  map_one  := by simp [← toFun_apply]
  map_mul  := by simp [← toFun_apply]
  map_add  := by simp [← toFun_apply]

-- TODO : optimize
open RingHom in
lemma injective [NoZeroDivisors R] [NoZeroSMulDivisors' (Multiplicative ℕ) R] [Nontrivial R]
    [v.IsRankOneDiscrete] [Algebra.IsSeparable (K_aux Fq v) F] [Fintype Fq]
    [Algebra (RatFunc Fq) F] [FunctionField Fq F] [IsScalarTower Fq (RatFunc Fq) F] :
    Injective ϕ := by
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
  · simp [toRingHom_apply, h0, ← ϕ.coeff_zero] at hx
  · obtain ⟨r, hr, heq⟩ := h x h0
    rw [toRingHom_apply, ← heq] at hx
    rw [SkewPolynomial.ext_iff] at heq
    replace heq := by simpa using heq 0
    aesop

section Valuation

variable [NoZeroDivisors R] [NoZeroSMulDivisors' (Multiplicative ℕ) R] [Nontrivial R]

variable (v A) in
/-- The valuation induced by `v` on the coefficient ring `A`, sending `a : A` to
  `v (algebraMap A F a)`. -/
def vA : Valuation A ℤᵐ⁰ where
  toFun a   := v (algebraMap A F a)
  map_zero' := by simp
  map_one'  := by simp
  map_mul'  := by simp
  map_add_le_max' := by simp

instance : (vA v A).HasExtension v where
  val_isEquiv_comap := by simp [vA, Valuation.IsEquiv]

variable [DecidableEq (SkewPolynomial R)]

/- MI : I am removing the aesop from this proof because it is very slow.
  The simp_all is quite slow too, it might be wort it to also remove it. -/

/-- The valuation on `A` associated to the Drinfeld module `ϕ`, defined by sending `a : A` to
  `exp ((ϕ a).natDegree : ℤ)`. -/
def deg_tau_valuation' : Valuation A ℤᵐ⁰ where
  toFun a := if ϕ a = 0 then 0 else exp ((ϕ a).natDegree : ℤ)
  map_zero' := by simp
  map_one'  := by simp
  map_mul' a b := by
    have (hb : ϕ b ≠ 0) : (⇑φ)^[(ϕ a).natDegree] (ϕ b).leadingCoeff ≠ 0 := by
      have hinj : Injective (φ)^[(ϕ a).natDegree] :=
        (iterateFrobenius_inj R p k).iterate (ϕ a).natDegree
      contrapose! hb
      rw [← leadingCoeff_eq_zero, ← hinj.eq_iff, iterate_map_zero φ (ϕ a).natDegree, hb]
    split_ifs <;> simp_all
  map_add_le_max' a b := by
    --aesop (add norm [natDegree_add_le_or]) --takes about 2 seconds longer
    split_ifs with hab _ _ _ ha hb hb
    all_goals try exact WithZero.zero_le _
    · simp [map_add, ha, hb] at hab
    · simp [ha]
    · simp [hb]
    · simp [natDegree_add_le_or]

theorem deg_tau_valuation'_exists_pole : ∃ a, 1 < deg_tau_valuation' ϕ a := by
  simp only [deg_tau_valuation', coe_mk, MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk]
  by_contra! hle
  have heq (a : A) : ϕ a = (C ∘ γ) a := by
    ext n
    by_cases h0 : ϕ a = 0
    · by_cases hn : n = 0
      · simp [hn]
      · simp [h0, hn, SkewPolynomial.coeff_C]
    · specialize hle a
      simp only [if_neg h0, ← exp_zero, exp_le_exp, Int.natCast_nonpos_iff] at hle
      rw [SkewPolynomial.eq_C_of_natDegree_eq_zero hle, coeff_zero, comp_apply]
  exact DrinfeldModule.nontrivial ϕ (funext_iff.mpr heq)

variable [Fintype Fq] [Algebra (RatFunc Fq) F] [FunctionField Fq F]
  [IsScalarTower Fq (RatFunc Fq) F] [v.IsRankOneDiscrete] [Algebra.IsSeparable (↥(K_aux Fq v)) F]

theorem nonZeroDivisors_le_supp_primeCompl :
    nonZeroDivisors A ≤ ϕ.deg_tau_valuation'.supp.primeCompl := by
  intro x hx
  simp only [deg_tau_valuation', Ideal.mem_primeCompl_iff, mem_supp_iff, coe_mk,
    MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk, ite_eq_left_iff, exp_ne_zero, imp_false,
    Decidable.not_not]
  suffices ¬ϕ x = ϕ 0 by simp_all
  have : Nontrivial A := IsCoeffRing.nontrivial F A
  exact Injective.ne (DrinfeldModule.injective ..) (nonZeroDivisors.ne_zero hx)

/-- The `deg_tau_valuation` of `x = r/s ∈ K` is the `deg_tau_valuation'` of r divided by the
  `deg_tau_valuation'` of `s`.-/
def deg_tau_valuation : Valuation F ℤᵐ⁰ :=
  have : IsFractionRing A F := IsCoeffRing.isFractionRing Fq v
  (deg_tau_valuation' ϕ).extendToLocalization (nonZeroDivisors_le_supp_primeCompl ϕ) F

@[simp]
theorem deg_tau_valuation_apply_algebraMap (a : A) :
    deg_tau_valuation ϕ (algebraMap _ F a) = deg_tau_valuation' ϕ a := by
  simp [deg_tau_valuation]

theorem deg_tau_valuation_exists_pole :
    ∃ a : A, 1 < deg_tau_valuation ϕ (algebraMap _ F a) := by
  obtain ⟨a, ha⟩ := deg_tau_valuation'_exists_pole ϕ
  exact ⟨a, by simp [ha]⟩

lemma deg_tau_valuation_valueGroup_nontrivial :
    Nontrivial ↥(MonoidWithZeroHom.valueGroup (deg_tau_valuation ϕ)) := by
  obtain ⟨x, hx⟩ := deg_tau_valuation_exists_pole ϕ
  use 1
  use (⟨( Units.mk0 ((deg_tau_valuation ϕ) (algebraMap A F x))
    (by intro h; simp [h] at hx) : ℤᵐ⁰ˣ), by
      apply MonoidWithZeroHom.mem_valueGroup
      simp [- deg_tau_valuation_apply_algebraMap]⟩ :
      (MonoidWithZeroHom.valueGroup (deg_tau_valuation ϕ)))
  simpa [Subtype.ext_iff, ← Units.val_inj] using hx.ne

instance deg_tau_valuation_isRankOneDiscrete :
    (deg_tau_valuation ϕ).IsRankOneDiscrete :=
  have : Nontrivial ↥(MonoidWithZeroHom.valueGroup (deg_tau_valuation ϕ)) :=
    deg_tau_valuation_valueGroup_nontrivial _
  Valuation.IsRankOneDiscrete.mk' (deg_tau_valuation ϕ)

lemma deg_tau_valuation_equiv_vA :
    (deg_tau_valuation ϕ).IsEquiv v := by
  by_contra! hnEquiv
  obtain ⟨a, ha⟩ := deg_tau_valuation_exists_pole ϕ
  -- TODO: rename IsCoeffRing.reg
  obtain hreg := IsCoeffRing.reg Fq (v := v) (A := A) a (deg_tau_valuation ϕ)
  specialize hreg hnEquiv
  grind only

end Valuation

#exit

section Rank

variable {A v} [Nontrivial A] [DecidableEq (SkewPolynomial R)] [NoZeroDivisors R]

instance : Algebra Fq ↥v.valuationSubring := sorry

instance : IsScalarTower Fq (↥v.valuationSubring) F := sorry

instance : FiniteDimensional Fq (IsLocalRing.ResidueField ↥v.valuationSubring) := sorry --inferInstance

variable (v Fq)

-- TODO: this is in PrimeDegreeFinite file
def d_v : ℕ := Valuation.degree Fq v.valuationSubring

variable {v}

lemma d_v_pos : 0 < d_v Fq v := Module.finrank_pos

-- TODO: define I-torsion

-- Goss, Lemma 4.5.1. / Rosen Proposition 13.7
lemma exists_nonzero_rank :
    ∃ (n : ℤ) (d : ℤ), 0 < n ∧ 0 < d ∧
      ∀ (a : F), (deg_tau_valuation v A ϕ a) ^ d = v a ^ (n * (d_v Fq v)) := by
  have : (0 : ℤ) < d_v Fq v := Int.natCast_pos.mpr (d_v_pos Fq)
  obtain ⟨n, d, hn, hd, h⟩ :=
    Valuation.isEquiv_iff.mp (deg_tau_valuation_equiv_vA v A ϕ)
  exact ⟨n, d * (d_v Fq v), hn, by positivity, by simp [zpow_mul, h]⟩

local instance : IsDomain A := by sorry

-- Goss, Proposition 4.5.3. This seems hard to formalize.
-- See also proof of Theorem 13.1 in Rosen
lemma exists_nat_rank' :
    ∃ (r : ℕ), 0 < r ∧
      ∀ (a : F), deg_tau_valuation v A ϕ a = v a ^ (r * d_v Fq v) := by
  obtain ⟨n, d, hn0, hd0, hndA⟩ := exists_nonzero_rank Fq ϕ
  have hd1 : d = 1 := by -- Goss, Proposition 4.5.3.
    let h := IsCoeffRing.classNumber Fq v A
    sorry
  use n.toNat, by simp [hn0]
  simp only [hd1, zpow_one] at hndA
  simp only [hndA, ← zpow_natCast, Nat.cast_mul, Int.ofNat_toNat]
  rw [max_eq_left_of_lt hn0]
  exact fun a ↦ rfl

-- Goss, Proposition 4.5.3/ Theorem 13.1 in Rosen (textbook formulation)
-- TODO: think whether we should just use the version above everywhere.
lemma exists_nat_rank :
    ∃ (r : ℕ), 0 < r ∧
      ∀ (a : A), deg_tau_valuation A ϕ a = v (algebraMap A F a) ^ (r * d_v Fq v) := by
  obtain ⟨r, hr, h⟩ := exists_nat_rank' Fq ϕ
  refine ⟨r, hr, ?_⟩
  intro a
  rw [← h, deg_tau_valuation_apply_algebraMap]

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
