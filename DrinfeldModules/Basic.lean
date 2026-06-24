import DrinfeldModules.AdditivePolynomial
import DrinfeldModules.CoeffRing.BasicP
import DrinfeldModules.ForMathlib.Algebra.SkewPolynomial.Degree.Units
import DrinfeldModules.ForMathlib.RingTheory.Valuation.Discrete.Equiv
import DrinfeldModules.ForMathlib.RingTheory.Valuation.Discrete.Normalized
import Mathlib.RingTheory.Valuation.Extension
import DrinfeldModules.ForMathlib.NumberTheory.FunctionField.Rosen.PrimeDegreeFinite

universe u

noncomputable section

open Function Multiplicative Set Valuation WithZero

-- TODO : Check if we can delete this
-- section FiniteDimensional

-- variable {Fq F : Type u} [Field Fq] [Fintype Fq] [Field F] [Algebra Fq F] (v : Valuation F ℤᵐ⁰)

-- instance : SMul Fq ↥v.valuationSubring where
--   smul r x := ⟨r • ↑x,
--     by simp [Algebra.smul_def, mul_le_one' (FiniteField.valuation_algebraMap_le_one v r) x.2]⟩

-- @[simp]
-- lemma coe_smul (r : Fq) (x : ↥v.valuationSubring) :
--   ((r • x : ↥v.valuationSubring) : F) = r • (x : F) := rfl

-- instance : Algebra Fq ↥v.valuationSubring where
--   smul r x   := r • x
--   algebraMap := RingHom.codRestrict (algebraMap Fq F) _
--     (FiniteField.valuation_algebraMap_le_one v)
--   commutes' r x := by rw [mul_comm]
--   smul_def' r x := by ext; simp [Algebra.smul_def]

-- instance : IsScalarTower Fq (↥v.valuationSubring) F where
--   smul_assoc r a x := by
--     simp only [Algebra.smul_def, ValuationSubring.algebraMap_apply,
--       MulMemClass.coe_mul, mul_assoc]
--     rfl

-- variable [v.IsRankOneDiscrete] [Algebra (RatFunc Fq) F] [FunctionField Fq F]
--     [IsScalarTower Fq (RatFunc Fq) F]

-- instance : FiniteDimensional Fq (IsLocalRing.ResidueField ↥v.valuationSubring) :=
--   -- TODO : Use `Place Fq F` instead of `v`.
--   sorry

-- end FiniteDimensional

section DrinfeldModule

open SkewPolynomial

variable (A R : Type u) (p k : ℕ) [CommRing A] [CommRing R] [Algebra A R] [RingFrobData R p k]
  [CharP R p] [Fact (Nat.Prime p)]
  (Fq : Type u) [Field Fq] [Fintype Fq] [h_card : Fact (Fintype.card Fq = p ^ k)] [Algebra Fq R]
  {F : Type u} [Field F] [Algebra Fq F] (v : Place Fq F) [Algebra Fq A] [Algebra A F]
  [FaithfulSMul A F]

/-- Let `R` be a commutative ring of characteristic `p`, and let `A` be a coefficient ring for
  a valuation `v` on an `Fq`-algebra `F`, and let `γ : A →+* R` be a ring homomorphism.
  A Drinfeld `A`-module over `R` is an `Fq`-algebra morphism from `A` to `SkewPolynomial R` such
  that for all `a : A` `(ϕ a).coeff 0 = γ a`, and which is different from the map `C.comp γ`. -/
@[ext]
structure DrinfeldModule [IsCoeffRing Fq v A] extends
    A →ₐ[Fq] (SkewPolynomial R) where
  coeff_zero' : (coeff · 0).comp toFun = algebraMap A R
  nontrivial : toFun ≠ C.comp (algebraMap A R)

namespace DrinfeldModule

variable {A R} [IsCoeffRing Fq v A] (ϕ : DrinfeldModule A R p k Fq v)

variable {Fq p k v}

instance : FunLike (DrinfeldModule A R p k Fq v) A (SkewPolynomial R) where
  coe ϕ := ϕ.toFun
  coe_injective' ϕ₁ ϕ₂ h := by ext; simp at h; simp [h];

@[simp]
theorem coeff_zero (a : A) : (ϕ a).coeff 0 = algebraMap A R a := funext_iff.mp ϕ.coeff_zero' a

-- TODO: check if needed
--initialize_simps_projections DrinfeldModule (toFun → apply)

attribute [coe] DrinfeldModule.toAlgHom

-- TODO: check if needed
/- instance : CoeOut (DrinfeldModule A R p k Fq v) (A →ₐ[Fq] SkewPolynomial R) :=
  ⟨DrinfeldModule.toAlgHom⟩ -/

lemma toFun_apply (a : A) : ϕ.toFun a = ϕ a := rfl

lemma toRingHom_apply (a : A) : ϕ.toRingHom a = ϕ a := rfl

lemma toAlgHom_apply (a : A) : ϕ.toAlgHom a = ϕ a := rfl

instance : AlgHomClass (DrinfeldModule A R p k Fq v) Fq A (SkewPolynomial R) where
  map_zero := by simp [← toFun_apply]
  map_one  := by simp [← toFun_apply]
  map_mul  := by simp [← toFun_apply]
  map_add  := by simp [← toFun_apply]
  commutes := by simp [← toFun_apply]

--variable [v.ExistsPole ↥(coeffRing Fq v)]

-- TODO : optimize
set_option backward.isDefEq.respectTransparency false in
open RingHom in
lemma injective [v.ExistsPole ↥(coeffRing Fq v)] [NoZeroDivisors R]
    [InjectiveSMul (Multiplicative ℕ) R] [Nontrivial R]
    [Algebra.IsSeparable (Polynomial.fieldAdjoinPole Fq v) F] [Algebra (RatFunc Fq) F]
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
    (h a (by simp [h0, Subtype.ext_iff])).map ϕ.range.subtype
    /- IsUnit.of_submonoid _ _ (h a (by simp [h0, Subtype.ext_iff])) -/
  simp only [ne_eq, SkewPolynomial.isUnit_iff] at h
  obtain ⟨x, hx⟩ := by simpa [funext_iff] using DrinfeldModule.nontrivial ϕ
  by_cases h0 : ϕ x = 0
  · simp [toAlgHom_apply, h0, ← ϕ.coeff_zero] at hx
  · obtain ⟨r, hr, heq⟩ := h x h0
    rw [toAlgHom_apply, ← heq] at hx
    rw [SkewPolynomial.ext_iff] at heq
    replace heq := by simpa using heq 0
    aesop

section Valuation

variable [NoZeroDivisors R] [InjectiveSMul (Multiplicative ℕ) R] [Nontrivial R]

variable (v A) in
/-- The valuation induced by `v` on the coefficient ring `A`, sending `a : A` to
  `v (algebraMap A F a)`. -/
def vA : Valuation A v.ValueGroup where
  toFun a   := v.valuation (algebraMap A F a)
  map_zero' := by simp
  map_one'  := by simp
  map_mul'  := by simp
  map_add_le_max' := by simp

instance : (vA A v).HasExtension v.valuation where
  val_isEquiv_comap := by simp [vA, Valuation.IsEquiv]

variable [DecidableEq (SkewPolynomial R)]

/- MI : I am removing the aesop from this proof because it is very slow.
  The simp_all is quite slow too, it might be worth it to also remove it. -/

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

theorem deg_tau_valuation'_exists_pole : ∃ a, 1 < deg_tau_valuation' ϕ a := by
  simp only [deg_tau_valuation', coe_mk, MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk]
  by_contra! hle
  have heq (a : A) : ϕ a = (C ∘ (algebraMap A R)) a := by
    ext n
    by_cases h0 : ϕ a = 0
    · by_cases hn : n = 0
      · simp [hn]
      · simp [h0, hn, SkewPolynomial.coeff_C]
    · specialize hle a
      simp only [if_neg h0, ← exp_zero, exp_le_exp, Int.natCast_nonpos_iff] at hle
      rw [SkewPolynomial.eq_C_of_natDegree_eq_zero hle, coeff_zero, comp_apply]
  exact DrinfeldModule.nontrivial ϕ (funext_iff.mpr heq)

set_option backward.isDefEq.respectTransparency false

variable [Algebra (RatFunc Fq) F] [FunctionField Fq F] [IsScalarTower Fq (RatFunc Fq) F]
  [v.ExistsPole ↥(coeffRing Fq v)]
  [Algebra.IsSeparable (↥(Polynomial.fieldAdjoinPole Fq v)) F]

lemma nonZeroDivisors_le_supp_primeCompl :
    nonZeroDivisors A ≤ ϕ.deg_tau_valuation'.supp.primeCompl := by
  intro x hx
  simp only [deg_tau_valuation', Ideal.mem_primeCompl_iff, mem_supp_iff, coe_mk,
    MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk, ite_eq_left_iff, exp_ne_zero, imp_false,
    Decidable.not_not]
  suffices ¬ϕ x = ϕ 0 by simp_all
  have : Nontrivial A := by
    use 0, 1
    have : algebraMap A F 0 ≠ algebraMap A F 1 := by simp
    exact fun a => this (congrArg (⇑(algebraMap A F)) a)
  exact Injective.ne (DrinfeldModule.injective ..) (nonZeroDivisors.ne_zero hx)

/-- The `deg_tau_valuation` of `x = r/s ∈ K` is the `deg_tau_valuation'` of r divided by the
  `deg_tau_valuation'` of `s`. -/
def deg_tau_valuation : Valuation F ℤᵐ⁰ :=
  have : IsFractionRing A F := IsCoeffRing.isFractionRing Fq v A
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

/-- Goss, Lemma 4.5.1 / Rosen, Proposition 13.7: the place `v` and the degree-of-τ valuation of
  `ϕ` cut out the same valuation subring of `F`. -/
theorem deg_tau_valuation_valuationSubring_eq :
    v.toValuationSubring = (deg_tau_valuation ϕ).valuationSubring := by
  suffices hSv : Place.ofValuationSubring Fq (deg_tau_valuation ϕ).valuationSubring = v by
    grind only
  by_contra hne
  obtain ⟨a, ha⟩ := deg_tau_valuation'_exists_pole ϕ
  have hmem := IsCoeffRing.reg (P := v) a _ hne
  simp at hmem
  grind

/-- The place `v` and the degree-of-τ valuation of `ϕ` are equivalent. -/
lemma valuation_isEquiv_deg_tau_valuation :
    v.valuation.IsEquiv (deg_tau_valuation ϕ) := by
  rw [Valuation.isEquiv_iff_valuationSubring, ValuationSubring.valuationSubring_valuation]
  exact deg_tau_valuation_valuationSubring_eq ϕ

-- TODO : Check if we can delete this old code

-- lemma deg_tau_valuation_compatible_v :
--     @v.Compatible _ _ _ _ (ValuativeRel.ofValuation (deg_tau_valuation ϕ)) := by
--   by_contra! h
--   obtain ⟨a, ha⟩ := deg_tau_valuation_exists_pole ϕ
--   -- TODO: rename IsCoeffRing.reg
--   let wr := (ValuativeRel.ofValuation (deg_tau_valuation ϕ))
--   have : ϕ.deg_tau_valuation.Compatible := Compatible.ofValuation ϕ.deg_tau_valuation
--   have : wr.IsNontrivial := by
--     rw [ValuativeRel.isNontrivial_iff_isNontrivial (deg_tau_valuation ϕ)]
--     infer_instance
--   obtain hreg := IsCoeffRing.reg Fq (v := v) (A := A) a
--     (ValuativeRel.ofValuation (deg_tau_valuation ϕ))
--   specialize hreg h
--   have : ϕ.deg_tau_valuation ((algebraMap A F) a) ≤ 1 := by
--     have : ϕ.deg_tau_valuation.IsEquiv wr.valuation :=
--       ValuativeRel.isEquiv_ofValuation ϕ.deg_tau_valuation
--     rwa [isEquiv_iff_val_le_one.mp this]
--   grind

/- lemma deg_tau_valuation_equiv_vA : -- TODO: replace by `Compatible` statement (DONE above)
    (deg_tau_valuation ϕ).IsEquiv v := by
  by_contra! hnEquiv
  obtain ⟨a, ha⟩ := deg_tau_valuation_exists_pole ϕ
  -- TODO: rename IsCoeffRing.reg
  let wr := (ValuativeRel.ofValuation (deg_tau_valuation ϕ))
  have : wr.IsNontrivial := sorry
  obtain hreg := IsCoeffRing.reg Fq (v := v) (A := A) a
    (ValuativeRel.ofValuation (deg_tau_valuation ϕ))
  have hneq :  ¬v.Compatible := sorry
  specialize hreg hneq
  sorry
  /- specialize hreg hnEquiv
  grind only -/
  -- DO NOT DELETE: Keep comment for when we switch to importing `Basic3`.
  /- obtain hreg := IsCoeffRing.reg Fq (v := v) (A := A) a
    (ValuativeRel.ofValuation (deg_tau_valuation ϕ))
  have hneq :  ¬Valuation.IsEquiv
    (ValuativeRel.ofValuation (deg_tau_valuation ϕ)).valuation v := sorry
  specialize hreg hneq
  sorry --doable
  --grind only -/ -/


end Valuation

section Torsion

variable (S : Type*) [CommRing S] [Algebra R S] [CharP S p] [RingFrobData S p k]

def torsion (I : Ideal A) : AddSubgroup S where
  carrier := {x | ∀ a : I, eval₂ (algebraMap _ _ ) x (ϕ a) = 0}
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

@[simps, implicit_reducible]
def smul (ϕ : DrinfeldModule A R p k Fq v) :
    SMul A S where
  smul a s  := eval₂ (algebraMap _ _ ) s (ϕ a)

variable {S}

lemma smul_def (ϕ : DrinfeldModule A R p k Fq v) (a : A) (s : S) :
    (smul S ϕ).smul a s = eval₂ (algebraMap _ _ ) s (ϕ a) := rfl

lemma one_smul (ϕ : DrinfeldModule A R p k Fq v) (s : S) :
    (smul S ϕ).smul 1 s = s := by simp [smul_def]

lemma zero_smul (ϕ : DrinfeldModule A R p k Fq v) (s : S) :
    (smul S ϕ).smul 0 s = 0 := by simp [smul_def]

lemma smul_zero (ϕ : DrinfeldModule A R p k Fq v) (a : A) :
    (smul S ϕ).smul a 0 = 0 := by simp [smul_def, eval₂_def]

theorem mul_smul [Nontrivial R] [IsReduced R] [IsLeftCancelMulZero S] [FaithfulSMul R S]
    (ϕ : DrinfeldModule A R p k Fq v) (a b : A) (s : S) :
    (smul S ϕ).smul (a * b) s = (smul S ϕ).smul a ((smul S ϕ).smul b s) := by
  simp only [smul_def, map_mul]
  rw [eval₂_mul]
  · exact (faithfulSMul_iff_algebraMap_injective R S).mp inferInstance
  · intro n r
    simp [RingFrobData.smul_def, iterateFrobenius, powMonoidHom]
  · exact (iterateFrobenius_inj R p k)

theorem smul_add (ϕ : DrinfeldModule A R p k Fq v) (a : A) (s t : S) :
    (smul S ϕ).smul a (s + t) = (smul S ϕ).smul a s + (smul S ϕ).smul a t := by simp [smul_def]

theorem add_smul (ϕ : DrinfeldModule A R p k Fq v) (a b : A) (s : S) :
    (smul S ϕ).smul (a + b) s = (smul S ϕ).smul a s + (smul S ϕ).smul b s := by simp [smul_def]

variable (S) in
--TODO: rename
@[implicit_reducible]
def mod' [Nontrivial R] [IsReduced R] [IsLeftCancelMulZero S] [FaithfulSMul R S]
    (ϕ : DrinfeldModule A R p k Fq v) : Module A S where
  smul a s  := (smul S ϕ).smul a s
  one_smul  := one_smul ϕ
  mul_smul  := mul_smul ϕ
  smul_zero := smul_zero ϕ
  smul_add  := smul_add ϕ
  add_smul  := add_smul ϕ
  zero_smul := zero_smul ϕ

set_option backward.isDefEq.respectTransparency false in
instance [Nontrivial R] [IsReduced R] [IsLeftCancelMulZero S] [FaithfulSMul R S] (I : Ideal A) :
    SMul A (torsion ϕ S I) where
  smul a s := ⟨(smul S ϕ).smul a s, by
    letI : Module A S := mod' S ϕ
    have hs := s.2
    simp only [torsion, Subtype.forall, AddSubgroup.mem_mk, AddSubmonoid.mem_mk,
      AddSubsemigroup.mem_mk, mem_setOf_eq] at hs ⊢
    intro b hb
    simp_rw [← smul_smul] at hs ⊢
    rw [SMul.smul_eq_hSMul, ← smul_assoc, smul_eq_mul, mul_comm, ← smul_eq_mul, smul_assoc, hs b hb]
    convert smul_zero ϕ a⟩

lemma smul_coe [Nontrivial R] [IsReduced R] [IsLeftCancelMulZero S] [FaithfulSMul R S] (I : Ideal A)
    (a : A) (s : torsion ϕ S I) :
    (a • s).1 = (smul S ϕ).smul a s := rfl

instance torsionModule [Nontrivial R] [IsReduced R] [IsLeftCancelMulZero S] [FaithfulSMul R S]
    (I : Ideal A) : Module A (torsion ϕ S I) where
  one_smul s     := by ext; rw [smul_coe, one_smul ϕ s.1]
  mul_smul a b s := by ext; simp [smul_coe, mul_smul ϕ a b s.1]
  smul_zero a    := by ext; simp [smul_coe, smul_zero ϕ a]
  smul_add a s t := by ext; simp [smul_coe, smul_add ϕ a s.1 t.1]
  add_smul a b s := by ext; simp [smul_coe, add_smul ϕ a b s.1]
  zero_smul s    := by ext; simp [smul_coe, zero_smul ϕ s.1]

-- TODO: golf
instance isTorsionBySet [Nontrivial R] [IsReduced R] [IsLeftCancelMulZero S] [FaithfulSMul R S]
    (I : Ideal A) : Module.IsTorsionBySet A (torsion ϕ S I) I := by
  intro ⟨x, hx⟩ a
  ext
  simp only [smul_coe, smul_def, ZeroMemClass.coe_zero]
  simpa only [torsion, Subtype.forall, AddSubgroup.mem_mk, AddSubmonoid.mem_mk,
    AddSubsemigroup.mem_mk, mem_setOf_eq] using hx a

-- Should be using `torsionBySet_span_singleton_eq`.
-- (or `torsionBySet_ideal_span_singleton_eq` if live)
theorem Ideal.span_smul_eq (a : A) (x : S) [Nontrivial R] [IsReduced R] [IsLeftCancelMulZero S]
    [FaithfulSMul R S] : (∀ b : Ideal.span {a}, (smul S ϕ).smul b x = (0 : S))
    ↔ (smul S ϕ).smul a x = (0 : S) := by
  constructor
  · exact fun hb ↦ hb ⟨a, Ideal.mem_span_singleton_self _⟩
  · intro ha ⟨b, hmem⟩
    rw [Ideal.mem_span_singleton'] at hmem
    obtain ⟨q, rfl⟩ := hmem
    rw [mul_smul, ha, smul_zero]

theorem Ideal.span_eval₂_eq (a : A) (x : S) [Nontrivial R] [IsReduced R] [IsLeftCancelMulZero S]
    [FaithfulSMul R S] : (∀ b ∈ Ideal.span {a}, eval₂ (algebraMap R S) x (ϕ b) = 0)
      ↔ eval₂ (algebraMap R S) x (ϕ a) = 0 := by simpa using Ideal.span_smul_eq ϕ a x

theorem Ideal.span_eval_set_eq (a : A) [Nontrivial R] [IsReduced R] [IsLeftCancelMulZero R] :
    {x : R | ∀ b ∈ Ideal.span {a}, SkewPolynomial.eval x (ϕ b) = 0}
      = {x | eval x (ϕ a) = 0} := by
  ext x
  simpa using Ideal.span_smul_eq ϕ a x

theorem torsion_le_torsion_principal [Nontrivial R] [IsReduced R] [IsLeftCancelMulZero S]
    [FaithfulSMul R S] (P : Ideal A) (b : A) (hmem : b ∈ P) :
    ϕ.torsion S P ≤ ϕ.torsion S (Ideal.span {b}) := by
  simp only [torsion, Subtype.forall, Ideal.span_eval₂_eq, AddSubgroup.mk_le_mk,
    AddSubmonoid.mk_le_mk, AddSubsemigroup.mk_le_mk, setOf_subset_setOf]
  exact fun _ hx ↦ hx b hmem

end Torsion

section Roots

set_option backward.isDefEq.respectTransparency false

variable {M : Type*} [Field M] [Algebra R M] [FaithfulSMul R M] [CharP M p] [RingFrobData M p k]

variable [IsDomain R] [v.ExistsPole ↥(coeffRing Fq v)]
  [Algebra.IsSeparable (↥(Polynomial.fieldAdjoinPole Fq v)) F] [Algebra (RatFunc Fq) F]
  [FunctionField Fq F] [IsScalarTower Fq (RatFunc Fq) F]

-- TODO: use k ≠ 0
theorem torsion_principal_eq_rootSet_toPolynomial [NeZero k] (b : A) (h0 : b ≠ 0) :
    (torsion ϕ M (Ideal.span {b})) = (ϕ b).toPolynomial.rootSet M := by
  unfold torsion
  have : ϕ b ≠ 0 := by
    contrapose! h0
    apply DrinfeldModule.injective ϕ
    simp [h0]
  have hp : 2 ≤ p := Nat.Prime.two_le Fact.out
  have hk : k ≠ 0 := NeZero.ne k
  ext x
  simp only [Subtype.forall, AddSubgroup.coe_set_mk, AddSubmonoid.coe_set_mk,
    AddSubsemigroup.coe_set_mk, mem_setOf_eq]
  rw [Polynomial.mem_rootSet, Ideal.span_eval₂_eq, SkewPolynomial.eval₂_eq_toPolynomial]
  rw [ne_eq, SkewPolynomial.toPolynomial_eq_zero_iff _ hp hk]
  simp_all [Polynomial.aeval]
  rfl

variable [Algebra (FractionRing R) M] [IsScalarTower R (FractionRing R) M]
variable [IsAlgClosed M]

omit [Fact (Nat.Prime p)] in
variable (p k Fq) in
theorem k_neZero [h_card : Fact (Fintype.card Fq = p ^ k)] : NeZero k := by
  have : 2 ≤ p ^ k := by
    rw [← h_card.out]
    refine IsPrimePow.two_le ?_
    exact FiniteField.isPrimePow_card Fq
  refine { out := ?_ }
  by_cases k = 0 <;> aesop

-- TODO move
theorem _root_.Polynomial.rootSet_algebraMap {R S : Type*} (R' : Type*) [CommRing R] [CommRing R']
    [CommRing S] [IsDomain R] [IsDomain R'] [IsDomain S] [Algebra R S] [FaithfulSMul R S]
    [Algebra R' S] [FaithfulSMul R' S] [Algebra R R'] [FaithfulSMul R R'] [IsScalarTower R R' S]
    {p : Polynomial R} : p.rootSet S = (p.map (algebraMap R R')).rootSet S := by
  by_cases hp : p = 0
  · aesop
  · have hfp : p.map (algebraMap R R') ≠ 0 := by
      simp [Polynomial.map_eq_zero_iff (FaithfulSMul.algebraMap_injective R R') (p := p), hp]
    aesop (add norm Polynomial.mem_rootSet_of_ne)

theorem card_torsion_principal (b : A) (hb : b ∉ RingHom.ker (algebraMap A R)) :
    Nat.card (torsion ϕ M (Ideal.span {b})) = (p ^ k) ^ (ϕ b).natDegree := by
  let := k_neZero p k Fq
  have h0 : b ≠ 0 := by contrapose! hb; simp [hb]
  have : ϕ b ≠ 0 := by
    contrapose! h0
    apply DrinfeldModule.injective ϕ
    simp [h0]
  have hp : 2 ≤ p := Nat.Prime.two_le Fact.out
  have hk : k ≠ 0 := NeZero.ne k
  rw [show Nat.card (ϕ.torsion M (Ideal.span {b})) =
    Nat.card (ϕ.torsion M (Ideal.span {b}) : Set M) by simp,
    torsion_principal_eq_rootSet_toPolynomial _ _ h0,
    ← SkewPolynomial.toPolynomial_degree hp hk this,
    Polynomial.rootSet_algebraMap (FractionRing R)]
  have hdeg : ((ϕ b).toPolynomial.map (algebraMap R (FractionRing R))).natDegree
      = ((ϕ b).toPolynomial).natDegree := by aesop
  simp only [Nat.card_eq_fintype_card, ← hdeg]
  apply Polynomial.card_rootSet_eq_natDegree
  · use 0, Polynomial.C (algebraMap R (FractionRing R) ((algebraMap A R) b))⁻¹
    simp only [zero_mul, Polynomial.derivative_map,
      SkewPolynomial.toPolynomial_derivative (ϕ b) hp hk, coeff_zero, Polynomial.map_C,
      zero_add]
    rw [← Polynomial.C_mul, inv_mul_cancel₀ (by simp_all), map_one]
  · exact
    IsAlgClosed.splits
      (Polynomial.map (algebraMap (FractionRing R) M)
        (Polynomial.map (algebraMap R (FractionRing R)) (ϕ b).toPolynomial))

theorem torsion_principal_finite (b : A) (hb : b ∉ RingHom.ker (algebraMap A R)) :
    Finite (torsion ϕ M (Ideal.span {b})) := by
  apply Nat.finite_of_card_ne_zero
  rw [card_torsion_principal _ _ hb]
  simp only [ne_eq, Nat.pow_eq_zero, not_and, Decidable.not_not, and_imp]
  intro h
  exfalso
  apply Nat.Prime.ne_zero (n := p) (Fact.out) h

end Roots

section Rank

variable [Algebra (RatFunc Fq) F] [FunctionField Fq F] [IsScalarTower Fq (RatFunc Fq) F]

variable (v Fq) in
/-- `deg_v` is the degree of the place `v` over `Fq`, that is, the rank of the residue field
  of `v.valuationSubring` as an `Fq`-vector space. -/
def deg_v : ℕ := Place.degree v

attribute [local instance] FunctionField.residueField_finite

omit [Fintype Fq] in
lemma deg_v_pos : 0 < deg_v Fq v := Module.finrank_pos

set_option backward.isDefEq.respectTransparency false

variable [DecidableEq (SkewPolynomial R)] [NoZeroDivisors R] [Nontrivial R]
  [v.ExistsPole ↥(coeffRing Fq v)] [Algebra.IsSeparable (Polynomial.fieldAdjoinPole Fq v) F]

-- Goss, Lemma 4.5.1. / Rosen Proposition 13.7
lemma exists_nonzero_rank :
    ∃ (n : ℤ) (d : ℤ), 0 < n ∧ 0 < d ∧
      ∀ (a : F), (deg_tau_valuation ϕ a) ^ d
        = (v.valuation.normalized a) ^ (n * (deg_v Fq v)) := by
  have : (0 : ℤ) < deg_v Fq v := Int.natCast_pos.mpr deg_v_pos
  obtain ⟨n, d, hn, hd, h⟩ :=
    Valuation.isEquiv_iff_of_withZeroMulInt.mp
    ((valuation_isEquiv_deg_tau_valuation ϕ).symm.trans v.valuation.normalized_isEquiv)
  exact ⟨n, d * (deg_v Fq v), hn, by positivity, by simp [zpow_mul, h]⟩

end Rank

end DrinfeldModule

end DrinfeldModule
