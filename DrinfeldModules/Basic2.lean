import DrinfeldModules.CoeffRing.Basic
import DrinfeldModules.ForMathlib.Algebra.Group.Submonoid.Basic
import DrinfeldModules.ForMathlib.Algebra.SkewPolynomial.Degree.Domain
import DrinfeldModules.ForMathlib.Algebra.SkewPolynomial.Degree.Operations
import DrinfeldModules.ForMathlib.Algebra.SkewPolynomial.Degree.Units
import DrinfeldModules.ForMathlib.Algebra.SkewPolynomial.PhiEval.Defs
--import DrinfeldModules.ForMathlib.Algebra.SkewPolynomial.AlgebraMap
import DrinfeldModules.ForMathlib.RingTheory.Valuation.Discrete.Equiv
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

section FiniteDimensional

variable {Fq F : Type u} [Field Fq] [Fintype Fq] [Field F] [Algebra Fq F] (v : Valuation F ℤᵐ⁰)

instance : SMul Fq ↥v.valuationSubring where
  smul r x := ⟨r • ↑x,
    by simp [Algebra.smul_def, mul_le_one' (FiniteField.valuation_algebraMap_le_one v r) x.2]⟩

@[simp]
lemma coe_smul (r : Fq) (x : ↥v.valuationSubring) :
  ((r • x : ↥v.valuationSubring) : F) = r • (x : F) := rfl

instance : Algebra Fq ↥v.valuationSubring where
  smul r x   := r • x
  algebraMap := RingHom.codRestrict (algebraMap Fq F) _ (FiniteField.valuation_algebraMap_le_one v)
  commutes' r x := by rw [mul_comm]
  smul_def' r x := by ext; simp [Algebra.smul_def]

instance : IsScalarTower Fq (↥v.valuationSubring) F where
  smul_assoc r a x := by
    simp only [Algebra.smul_def, ValuationSubring.algebraMap_apply, MulMemClass.coe_mul, mul_assoc]
    rfl

variable [v.IsRankOneDiscrete] [Algebra (RatFunc Fq) F] [FunctionField Fq F]
    [IsScalarTower Fq (RatFunc Fq) F]

instance : FiniteDimensional Fq (IsLocalRing.ResidueField ↥v.valuationSubring) := inferInstance

end FiniteDimensional

section DrinfeldModule

open SkewPolynomial

variable {R : Type u} (p k : ℕ) [CommRing R] [RingFrobData R p k] [CharP R p] [Fact (Nat.Prime p)]
  (Fq : Type u) [Field Fq] [Fintype Fq] [h_card : Fact (Fintype.card Fq = p ^ k)] [Algebra Fq R]
  {F : Type u} [Field F] [Algebra Fq F] (v : Valuation F ℤᵐ⁰)

-- TODO: maybe `IsCoeffRing` should extend `FaithfulSMul`.

-- TODO: replace `γ : A →+* R` by [Algebra A R] and use the algebraMap

/-- Let `R` be a commutative ring of characteristic `p`, and let `A` be a coefficient ring for
  a valuation `v` on an `Fq`-algebra `F`, and let `γ : A →+* R` be a ring homomorphism.
  A Drinfeld `A`-module over `R` is an `Fq`-algebra morphism from `A` to `SkewPolynomial R` such
  that for all `a : A` `(ϕ a).coeff 0 = γ a`, and which is different from the map `C.comp γ`. -/
@[ext]
structure DrinfeldModule {A : Type u} [CommRing A] [Algebra Fq A] [Algebra A F]
    [IsScalarTower Fq A F] [FaithfulSMul A F] [IsCoeffRing Fq v A] (γ : A →+* R) extends
    A →ₐ[Fq] (SkewPolynomial R) where
  coeff_zero' : (coeff · 0).comp toFun = γ
  nontrivial : toFun ≠ C.comp γ

namespace DrinfeldModule

variable {A : Type u} [CommRing A] [Algebra Fq A] [Algebra A F] [IsScalarTower Fq A F]
  [FaithfulSMul A F] [IsCoeffRing Fq v A] {γ : A →+* R} (ϕ : DrinfeldModule p k Fq v γ)

variable {Fq p k v}

instance : FunLike (DrinfeldModule p k Fq v γ) A (SkewPolynomial R) where
  coe ϕ := ϕ.toFun
  coe_injective' ϕ₁ ϕ₂ h := by ext; simp at h; simp [h];

@[simp]
theorem coeff_zero (a : A) : (ϕ a).coeff 0 = γ a := funext_iff.mp ϕ.coeff_zero' a

-- TODO: check if needed
--initialize_simps_projections DrinfeldModule (toFun → apply)

attribute [coe] DrinfeldModule.toAlgHom

-- TODO: check if needed
/- instance : CoeOut (DrinfeldModule p k Fq v γ) (A →ₐ[Fq] SkewPolynomial R) :=
  ⟨DrinfeldModule.toAlgHom⟩ -/

lemma toFun_apply (a : A) : ϕ.toFun a = ϕ a := rfl

lemma toRingHom_apply (a : A) : ϕ.toRingHom a = ϕ a := rfl

lemma toAlgHom_apply (a : A) : ϕ.toAlgHom a = ϕ a := rfl

instance : AlgHomClass (DrinfeldModule p k Fq v γ) Fq A (SkewPolynomial R) where
  map_zero := by simp [← toFun_apply]
  map_one  := by simp [← toFun_apply]
  map_mul  := by simp [← toFun_apply]
  map_add  := by simp [← toFun_apply]
  commutes := by simp [← toFun_apply]

variable [IsCoeffRing.ExistsPole v ↥(coeffRing Fq v)]

-- TODO : optimize
open RingHom in
lemma injective [NoZeroDivisors R] [NoZeroSMulDivisors' (Multiplicative ℕ) R] [Nontrivial R]
    [v.IsRankOneDiscrete] [Algebra.IsSeparable (K_aux Fq v) F] [Algebra (RatFunc Fq) F]
    [FunctionField Fq F] [IsScalarTower Fq (RatFunc Fq) F] :
    Injective ϕ := by
  by_contra!
  have h : IsField (A ⧸ (ker ϕ.toRingHom)) := by
    rw [← Ideal.Quotient.maximal_ideal_iff_isField_quotient]
    letI instD := IsCoeffRing.isDedekindDomain Fq v A
    apply Ideal.IsPrime.isMaximal
    · exact RingHom.ker_isPrime ..
    · simpa [← RingHom.injective_iff_ker_eq_bot ..] using this
  replace h : IsField (ϕ.range) :=
    MulEquiv.isField h (RingHom.quotientKerEquivRange ϕ.toRingHom).toMulEquiv.symm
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
  · simp [toAlgHom_apply, h0, ← ϕ.coeff_zero] at hx
  · obtain ⟨r, hr, heq⟩ := h x h0
    rw [toAlgHom_apply, ← heq] at hx
    rw [SkewPolynomial.ext_iff] at heq
    replace heq := by simpa using heq 0
    aesop

#print axioms IsCoeffRing.isDedekindDomain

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
    split_ifs <;> simp_all;
  map_add_le_max' a b := by
    --aesop (add norm [natDegree_add_le_or]) --takes about 2 seconds longer
    split_ifs with hab _ _ _ ha hb hb
    all_goals try exact WithZero.zero_le _
    · simp [map_add, ha, hb] at hab
    · simp [ha]
    · simp [hb]
    · simp [natDegree_add_le_or]

omit [IsCoeffRing.ExistsPole v ↥(coeffRing Fq v)] in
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

variable [Algebra (RatFunc Fq) F] [FunctionField Fq F] [IsScalarTower Fq (RatFunc Fq) F]
  [v.IsRankOneDiscrete] [Algebra.IsSeparable (↥(K_aux Fq v)) F]

lemma nonZeroDivisors_le_supp_primeCompl :
    nonZeroDivisors A ≤ ϕ.deg_tau_valuation'.supp.primeCompl := by
  intro x hx
  simp only [deg_tau_valuation', Ideal.mem_primeCompl_iff, mem_supp_iff, coe_mk,
    MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk, ite_eq_left_iff, exp_ne_zero, imp_false,
    Decidable.not_not]
  suffices ¬ϕ x = ϕ 0 by simp_all
  have : Nontrivial A := IsCoeffRing.nontrivial F A
  exact Injective.ne (DrinfeldModule.injective ..) (nonZeroDivisors.ne_zero hx)

#print axioms DrinfeldModule.injective

/-- The `deg_tau_valuation` of `x = r/s ∈ K` is the `deg_tau_valuation'` of r divided by the
  `deg_tau_valuation'` of `s`.-/
def deg_tau_valuation : Valuation F ℤᵐ⁰ :=
  have : IsFractionRing A F := IsCoeffRing.isFractionRing Fq v
  (deg_tau_valuation' ϕ).extendToLocalization (nonZeroDivisors_le_supp_primeCompl ϕ) F

#print axioms nonZeroDivisors_le_supp_primeCompl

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

section Torsion

--instance : Module A (AlgebraicClosure F) := by sorry


-- [Algebra R S]; replace the AlgClosure by S
-- We need evaluation of `SkewPolynomial`s.
/- def torsion [IsDomain R] [Nontrivial R] (I : Ideal A) : AddSubgroup (AlgebraicClosure (FractionRing R)) where
  carrier   := {x | ∀ a : I, SkewPolynomial.eval₂ (algebraMap _ _ ) x (ϕ a) = 0}
  add_mem' {x} {y} hx hy := by
    simp only [Subtype.forall, mem_setOf_eq] at *
    intro a ha
    simp? [eval₂_def] at *
    sorry
  zero_mem' := sorry
  neg_mem'  := sorry -/

def torsion (S : Type*) [Ring S] [Algebra R S] [MulSemiringAction (Multiplicative ℕ) S]
    (I : Ideal A) : AddSubgroup S where
  carrier   := {x | ∀ a : I, eval₂ (algebraMap _ _ ) x (ϕ a) = 0}
  add_mem' {x} {y} hx hy := by
    simp only [Subtype.forall, mem_setOf_eq] at *
    intro a ha
    simp only [eval₂_def] at *
    simp [iterate_map_add, mul_add, sum_add, hx a ha, hy a ha]
  zero_mem' := by simp [eval₂_def]
  neg_mem' {x} hx  := by
    simp only [Subtype.forall, mem_setOf_eq] at hx ⊢
    intro a ha
    simp only [eval₂_def] at *
    simp [iterate_map_neg, sum_neg, hx a ha]

@[simps]
def smul (ϕ : DrinfeldModule p k Fq v γ) (S : Type*) [Ring S] [Algebra R S]
    [MulSemiringAction (Multiplicative ℕ) S] :
    SMul A S where
  smul a s  := eval₂ (algebraMap _ _ ) s (ϕ a)

variable {S : Type*} [Ring S] [Algebra R S] [MulSemiringAction (Multiplicative ℕ) S]

omit [IsCoeffRing.ExistsPole v ↥(coeffRing Fq v)] in
lemma smul_def (ϕ : DrinfeldModule p k Fq v γ) (a : A) (s : S) :
    (smul ϕ S).smul a s = eval₂ (algebraMap _ _ ) s (ϕ a) := rfl

omit [IsCoeffRing.ExistsPole v ↥(coeffRing Fq v)] in
lemma one_smul (ϕ : DrinfeldModule p k Fq v γ) (s : S) :
    (smul ϕ S).smul 1 s = s := by
  simp [smul_def]

omit [IsCoeffRing.ExistsPole v ↥(coeffRing Fq v)] in
lemma zero_smul (ϕ : DrinfeldModule p k Fq v γ) (s : S) :
    (smul ϕ S).smul 0 s = 0 := by
  simp [smul_def]

omit [IsCoeffRing.ExistsPole v ↥(coeffRing Fq v)] in
lemma smul_zero (ϕ : DrinfeldModule p k Fq v γ) (a : A) :
    (smul ϕ S).smul a 0 = 0 := by
  simp [smul_def, eval₂_def]

--TODO: move
theorem  _root_.SkewPolynomial.eval₂_mul (f : R →+* S) (p q : SkewPolynomial R) (s : S) :
    eval₂ f s (p * q) = eval₂ f (eval₂ f s q) p := by
  simp only [eval₂_def]
  induction p using SkewPolynomial.induction_on with
  | C a =>
    induction q using SkewPolynomial.induction_on with
    | C b => simp [← C_mul, mul_assoc]
    | add p q hp hq =>

      sorry
    | monomial n b hnb => sorry
  | add => sorry
  | monomial => sorry


--TODO: move
theorem  _root_.SkewPolynomial.eval₂_mul' (f : R →+* S) (p q : SkewPolynomial R) (s : S) :
    eval₂ f s (p * q) = eval₂ f (eval₂ f s q) p := by
  --simp only [eval₂_def]
  induction p using SkewPolynomial.induction_on with
  | C a =>
    --simp? [C_mul'] TODO: Add eval₂_smul ?
    simp only [eval₂_def, C_mul', map_zero, iterate_zero, id_eq, zero_mul, sum_C_index]
    rw [sum_smul_index _ _ _ (by simp)]
    simp only [map_mul, mul_assoc]
    simp [sum_def, Finset.mul_sum] --TODO: add mul_sum
  | add p p' hp hp' => simp [add_mul, hp, hp']
  | monomial n r h =>
    by_cases hr : r = 0
    · simp [hr]
    · have : C (φ r) * X = X * (C r) := by -- TODO: add lemma
        rw [← pow_one X, X_pow_eq_monomial, C_mul_monomial, monomial_mul_C]
        simp
      --simp only [add_comm n, pow_add, pow_one, ← mul_assoc]
      simp only [mul_assoc] at h ⊢
      simp only [C_mul', eval₂_def] at h ⊢
      rw [sum_smul_index _ _ _ (by simp)] at h ⊢
      rw [sum_smul_index _ _ _ (by simp)] at h ⊢
      simp only [add_comm n, pow_add, pow_one, mul_assoc]
      rw [sum_def]
      have : ∑ n_1 ∈ (X * (X ^ n * q)).support, f (r * (X * (X ^ n * q)).coeff n_1) * (⇑φ)^[n_1] s =
          ∑ n_1 ∈ {1} ∪ ((X ^ n * q)).support, f (r * (X * (X ^ n * q)).coeff n_1) * (⇑φ)^[n_1] s := by
        rw [Finset.sum_subset]
        · sorry
        · intro m hm hm'
          simp only [Finset.singleton_union, Finset.mem_insert, mem_support_iff, ne_eq] at hm
          simp only [mem_support_iff, ne_eq, not_not] at hm'
          simp only [map_mul]
          simp [hm']
      rw [this]
      clear this
      by_cases hn0 : n = 0
      · simp only [hn0, pow_zero, one_mul, map_mul, Finset.singleton_union, mul_one, map_zero,
          mul_zero, zero_mul, sum_X_index, map_one] at h ⊢
        rw [Finset.sum_insert']

        sorry
        sorry
      · by_cases hn1 : n = 1
        · sorry

        · simp only [Finset.singleton_union, map_mul]
          rw [Finset.sum_insert']
          sorry
          sorry
      /- simp only [sum_def, iterate_map_sum, iterate_map_mul, coeff_C_mul, coeff_X_pow, mul_ite,
        mul_one, mul_zero] at h ⊢
      simp only [support_C_mul_X_pow _ hr, Finset.sum_singleton, ↓reduceIte] at h ⊢
      --rw [support_mul]
      sorry -/

#exit

theorem  _root_.SkewPolynomial.eval₂_mul'' (f : R →+* S) (p q : SkewPolynomial R) (s : S) :
    eval₂ f s (p * q) = eval₂ f (eval₂ f s q) p := by
  --simp only [eval₂_def]
  induction p using SkewPolynomial.induction_on with
  | C a =>
    --simp? [C_mul'] TODO: Add eval₂_smul ?
    simp only [eval₂_def, C_mul', map_zero, iterate_zero, id_eq, zero_mul, sum_C_index]
    rw [sum_smul_index _ _ _ (by simp)]
    simp only [map_mul, mul_assoc]
    simp [sum_def, Finset.mul_sum] --TODO: add mul_sum
  | add p p' hp hp' => simp [add_mul, hp, hp']
  | monomial n r h =>
    by_cases hr : r = 0
    · simp [hr]
    · by_cases hn0  : n = 0
      · simp? [hn0] at h ⊢
        simp only [mul_assoc] at h ⊢
        simp only [C_mul', eval₂_def] at h ⊢
        rw [sum_smul_index _ _ _ (by simp)] at h ⊢
        sorry
      · by_cases hn1 : n = 1
        · sorry

        · have : C (φ r) * X = X * (C r) := by -- TODO: add lemma
            rw [← pow_one X, X_pow_eq_monomial, C_mul_monomial, monomial_mul_C]
            simp
          --simp only [add_comm n, pow_add, pow_one, ← mul_assoc]
          simp only [mul_assoc] at h ⊢
          simp only [C_mul', eval₂_def] at h ⊢
          rw [sum_smul_index _ _ _ (by simp)] at h ⊢
          rw [sum_smul_index _ _ _ (by simp)] at h ⊢
          simp only [add_comm n, pow_add, pow_one, mul_assoc]
          rw [sum_def]
          have : ∑ n_1 ∈ (X * (X ^ n * q)).support, f (r * (X * (X ^ n * q)).coeff n_1) * (⇑φ)^[n_1] s =
              ∑ n_1 ∈ {1} ∪ ((X ^ n * q)).support, f (r * (X * (X ^ n * q)).coeff n_1) * (⇑φ)^[n_1] s := by
            rw [Finset.sum_subset]
            · sorry
            · intro m hm hm'
              simp only [Finset.singleton_union, Finset.mem_insert, mem_support_iff, ne_eq] at hm
              simp only [mem_support_iff, ne_eq, not_not] at hm'
              simp only [map_mul]
              simp [hm']
          rw [this]
          simp only [Finset.singleton_union, map_mul]
          rw [Finset.sum_insert']
          sorry
          sorry


      /- simp only [sum_def, iterate_map_sum, iterate_map_mul, coeff_C_mul, coeff_X_pow, mul_ite,
        mul_one, mul_zero] at h ⊢
      simp only [support_C_mul_X_pow _ hr, Finset.sum_singleton, ↓reduceIte] at h ⊢
      --rw [support_mul]
      sorry -/

omit [IsCoeffRing.ExistsPole v ↥(coeffRing Fq v)] in
theorem mul_smul' (ϕ : DrinfeldModule p k Fq v γ) (a b : A) (s : S) :
    (smul ϕ S).smul (a * b) s = (smul ϕ S).smul a ((smul ϕ S).smul b s) := by
  simp only [smul_def]
  --simp only [eval₂_def, sum_def, map_mul, coeff_mul]

  sorry

omit [IsCoeffRing.ExistsPole v ↥(coeffRing Fq v)] in
theorem mul_smul (ϕ : DrinfeldModule p k Fq v γ) (a b : A) (s : S) :
    (smul ϕ S).smul (a * b) s = (smul ϕ S).smul a ((smul ϕ S).smul b s) := by
  simp [smul_def, eval₂_mul]

--TODO: move
@[simp]
theorem _root_.SkewPolynomial.eval₂_add' (f : R →+* S) (p : SkewPolynomial R) (s t : S) :
    eval₂ f (s + t) p = eval₂ f s p + eval₂ f t p := by
  simp [eval₂_def, iterate_map_add, ← SkewPolynomial.sum_add, mul_add]

omit [IsCoeffRing.ExistsPole v ↥(coeffRing Fq v)] in
theorem smul_add (ϕ : DrinfeldModule p k Fq v γ) (a : A) (s t : S) :
    (smul ϕ S).smul a (s + t) = (smul ϕ S).smul a s + (smul ϕ S).smul a t := by
  simp [smul_def]

omit [IsCoeffRing.ExistsPole v ↥(coeffRing Fq v)] in
theorem add_smul (ϕ : DrinfeldModule p k Fq v γ) (a b : A) (s : S) :
    (smul ϕ S).smul (a + b) s = (smul ϕ S).smul a s + (smul ϕ S).smul b s := by
  simp [smul_def]

--TODO: rename
def mod' (ϕ : DrinfeldModule p k Fq v γ) (S : Type*) [Ring S] [Algebra R S]
    [MulSemiringAction (Multiplicative ℕ) S] :
    Module A S where
  smul a s  := (smul ϕ S).smul a s
  one_smul  := one_smul ϕ
  mul_smul  := mul_smul ϕ
  smul_zero := smul_zero ϕ
  smul_add  := smul_add ϕ
  add_smul  := add_smul ϕ
  zero_smul := zero_smul ϕ

instance (S : Type*) [Ring S] [Algebra R S] [MulSemiringAction (Multiplicative ℕ) S] (I : Ideal A) :
    Module A (torsion ϕ S I) where
  smul a s := ⟨(smul ϕ S).smul a s, by
    letI : Module A S := mod' ϕ S
    have hs := s.2
    simp only [torsion, Subtype.forall, AddSubgroup.mem_mk, AddSubmonoid.mem_mk,
      AddSubsemigroup.mem_mk, mem_setOf_eq] at hs ⊢
    intro b hb
    simp_rw [← smul_smul] at hs ⊢
    rw [SMul.smul_eq_hSMul, ← smul_assoc, smul_eq_mul, mul_comm, ← smul_eq_mul, smul_assoc, hs b hb]
    convert smul_zero ϕ a⟩
  one_smul s := by
    ext

    sorry
  mul_smul  := sorry
  smul_zero := sorry
  smul_add  := sorry
  add_smul  := sorry
  zero_smul := sorry

-- Option 2 (probably worse)

def torsion' (S : Type*) [Ring S] [Algebra R S] [MulSemiringAction (Multiplicative ℕ) S]
    (I : Ideal A) :
    letI : Module A S := mod' ϕ S
    Submodule A S :=
  letI : Module A S := mod' ϕ S
  { carrier   := {x | ∀ a : I, eval₂ (algebraMap _ _ ) x (ϕ a) = 0}
    add_mem' {x} {y} hx hy := by
      simp only [Subtype.forall, mem_setOf_eq] at *
      intro a ha
      simp only [eval₂_def] at *
      simp [iterate_map_add, mul_add, sum_add, hx a ha, hy a ha]
    zero_mem' := by simp [eval₂_def]
    smul_mem' a s hs  := by
      simp only [Subtype.forall, mem_setOf_eq, smul_smul] at hs ⊢
      intro b hb
      sorry }

end Torsion


section Rank

variable [v.IsRankOneDiscrete] [Algebra (RatFunc Fq) F] [FunctionField Fq F]
    [IsScalarTower Fq (RatFunc Fq) F]

variable (v Fq) in
/-- `deg_v` is the degree of the place `v` over `Fq`, that is, the rank of the residue field
  of `v.valuationSubring` as an `Fq`-vector space. -/
def deg_v : ℕ := Valuation.degree Fq v.valuationSubring

lemma deg_v_pos : 0 < deg_v Fq v := Module.finrank_pos

variable [DecidableEq (SkewPolynomial R)] [NoZeroDivisors R] [Nontrivial R]
  [Algebra.IsSeparable (↥(K_aux Fq v)) F]

-- Goss, Lemma 4.5.1. / Rosen Proposition 13.7
lemma exists_nonzero_rank :
    ∃ (n : ℤ) (d : ℤ), 0 < n ∧ 0 < d ∧
      ∀ (a : F), (deg_tau_valuation ϕ a) ^ d = v a ^ (n * (deg_v Fq v)) := by
  have : (0 : ℤ) < deg_v Fq v := Int.natCast_pos.mpr deg_v_pos
  obtain ⟨n, d, hn, hd, h⟩ :=
    Valuation.isEquiv_iff.mp (deg_tau_valuation_equiv_vA ϕ)
  exact ⟨n, d * (deg_v Fq v), hn, by positivity, by simp [zpow_mul, h]⟩

--#print axioms exists_nonzero_rank

-- Goss, Proposition 4.5.3. This seems hard to formalize.
-- See also proof of Theorem 13.1 in Rosen
lemma exists_nat_rank' :
    ∃ (r : ℕ), 0 < r ∧
      ∀ (a : F), deg_tau_valuation ϕ a = v a ^ (r * deg_v Fq v) := by
  have : IsDomain A := sorry
  obtain ⟨n, d, hn0, hd0, hndA⟩ := exists_nonzero_rank ϕ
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
      ∀ (a : A), deg_tau_valuation' ϕ a = v (algebraMap A F a) ^ (r * deg_v Fq v) := by
  obtain ⟨r, hr, h⟩ := exists_nat_rank' ϕ
  exact ⟨r, hr, fun _ ↦ by rw [← h, deg_tau_valuation_apply_algebraMap]⟩

/-- The rank of a Drinfeld module `ϕ` is the positive natural number `r` such that, for all `a`
  in the coefficient ring `A`, `deg_τ (ϕₐ) = r * addv(a)`, where `addv` denotes the additive
  valuation associated to `v`. -/
def rank : ℕ := (exists_nat_rank ϕ).choose

lemma rank_pos : 0 < rank ϕ := (exists_nat_rank ϕ).choose_spec.1

lemma deg_tau_valuation_eq_valuation_pow_rank :
    ∀ (a : A), deg_tau_valuation' ϕ a = v (algebraMap A F a) ^ (rank ϕ * deg_v Fq v) :=
  (exists_nat_rank ϕ).choose_spec.2

end Rank

end DrinfeldModule

end DrinfeldModule
