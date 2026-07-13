/-
Copyright (c) 2026 María Inés de Frutos-Fernández, Xavier Généreux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: María Inés de Frutos-Fernández, Xavier Généreux
-/
import DrinfeldModules.AdditivePolynomial
import DrinfeldModules.CoeffRing.Basic
import DrinfeldModules.CoeffRing.Equiv
import DrinfeldModules.ForMathlib.Algebra.SkewPolynomial.Degree.Units
import DrinfeldModules.ForMathlib.RingTheory.Valuation.Discrete.Equiv
import Mathlib.GroupTheory.Divisible
import Mathlib.RingTheory.Valuation.Extension
import DrinfeldModules.ForMathlib.NumberTheory.FunctionField.Rosen.PrimeDegreeFinite

/-! # Drinfeld modules -/

universe u

noncomputable section

open Function Multiplicative Set Valuation WithZero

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

open MonoidWithZeroHom SkewPolynomial

variable (A R : Type u) (p k : ℕ) [CommRing A] [CommRing R] [Algebra A R] [RingFrobData R p k]
  [CharP R p] [Fact (Nat.Prime p)]
  (Fq : Type u) [Field Fq] [hF : Finite Fq] [h_card : Fact (Nat.card Fq = p ^ k)] [Algebra Fq R]
  {F : Type u} [Field F] [Algebra Fq F] (v : Valuation F ℤᵐ⁰)
  [Algebra Fq A] [Algebra A F] [FaithfulSMul A F]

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
  coe_injective ϕ₁ ϕ₂ h := by ext; simp at h; simp [h];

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

--variable [Place.ExistsPole v ↥(coeffRing Fq v)]

-- TODO : optimize
open RingHom Algebra in
lemma injective [(v).ExistsPole ↥(coeffRing Fq v)] [NoZeroDivisors R]
    [InjectiveSMul (Multiplicative ℕ) R] [Nontrivial R]
    [h : ∀ x : F, Module.Finite Fq[x] (integralClosure Fq[x] F)]
    [Algebra (RatFunc Fq) F] [FunctionField Fq F] [IsScalarTower Fq (RatFunc Fq) F] :
    Injective ϕ := by
  by_contra!
  have h : IsField (A ⧸ (ker ϕ.toRingHom)) := by
    rw [← Ideal.Quotient.maximal_ideal_iff_isField_quotient]
    have instD := IsCoeffRing.isDedekindDomain Fq v A
    apply Ideal.IsPrime.isMaximal
    · exact RingHom.ker_isPrime ..
    · simp only [RingHom.injective_iff_ker_eq_bot] at this
      exact this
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
def vA : Valuation A ℤᵐ⁰ where
  toFun a   := v (algebraMap A F a)
  map_zero' := by simp
  map_one'  := by simp
  map_mul'  := by simp
  map_add_le_max' := by simp

instance : (vA A v).HasExtension v where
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
    all_goals try exact zero_le
    · simp [map_add, ha, hb] at hab
    · simp [ha]
    · simp [hb]
    · simp [natDegree_add_le_or]

@[simp]
theorem deg_tau_valuation'_apply_of_ne_zero {a : A} (ha : ϕ a ≠ 0) :
    deg_tau_valuation' ϕ a = exp ((ϕ a).natDegree : ℤ) := by
  simp [deg_tau_valuation', ha]

theorem deg_tau_valuation'_exists_pole : ∃ a, 1 < deg_tau_valuation' ϕ a := by
  simp only [deg_tau_valuation', Valuation.coe_mk, MonoidWithZeroHom.coe_mk,
    ZeroHom.coe_mk]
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

open Algebra

variable [Algebra (RatFunc Fq) F] [FunctionField Fq F] [IsScalarTower Fq (RatFunc Fq) F]
  [v.ExistsPole ↥(coeffRing Fq v)]
  [h : ∀ x : F, Module.Finite Fq[x] (integralClosure Fq[x] F)]

lemma nonZeroDivisors_le_supp_primeCompl :
    nonZeroDivisors A ≤ ϕ.deg_tau_valuation'.supp.primeCompl := by
  intro x hx
  simp only [deg_tau_valuation', Ideal.mem_primeCompl_iff, mem_supp_iff, Valuation.coe_mk,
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
    Nontrivial ↥(MonoidWithZeroHom.valueGroup (ofClass (deg_tau_valuation ϕ))) := by
  obtain ⟨x, hx⟩ := deg_tau_valuation_exists_pole ϕ
  use 1
  use (⟨( Units.mk0 ((deg_tau_valuation ϕ) (algebraMap A F x))
    (by intro h; simp [h] at hx) : ℤᵐ⁰ˣ), by
      apply MonoidWithZeroHom.mem_valueGroup
      simp [- deg_tau_valuation_apply_algebraMap]⟩ :
      (MonoidWithZeroHom.valueGroup (ofClass (deg_tau_valuation ϕ))))
  simpa [Subtype.ext_iff, ← Units.val_inj] using hx.ne

instance deg_tau_valuation_isRankOneDiscrete :
    (deg_tau_valuation ϕ).IsRankOneDiscrete :=
  have : Nontrivial ↥(MonoidWithZeroHom.valueGroup (ofClass (deg_tau_valuation ϕ))) :=
    deg_tau_valuation_valueGroup_nontrivial _
  Valuation.IsRankOneDiscrete.mk' (deg_tau_valuation ϕ)

/-- Goss, Lemma 4.5.1 / Rosen, Proposition 13.7: the valuation `v` and the degree-of-τ
  valuation of `ϕ` are equivalent. -/
lemma valuation_isEquiv_deg_tau_valuation :
    v.IsEquiv (deg_tau_valuation ϕ) := by
  refine Valuation.IsEquiv.symm ?_
  by_contra hne
  obtain ⟨a, ha⟩ := deg_tau_valuation_exists_pole ϕ
  have hmem : algebraMap A F a ∈ coeffRing Fq v :=
    (mem_coeffRing_iff v).mpr (IsCoeffRing.reg (v := v) a)
  rw [mem_coeffRing_iff_valuation] at hmem
  exact absurd (hmem (deg_tau_valuation ϕ) hne) (not_le.mpr ha)

end Valuation

section Torsion

variable (S : Type*) [CommRing S] [Algebra R S] [CharP S p] [RingFrobData S p k]

-- Question : Do we still need this? The alternative would be to use
-- `Submodule.torsionBySet A (asModule S ϕ) I` everywhere.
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

-- WIP : Will something like this work?
variable (S) in
/-- If `ϕ : DrinfeldModule A R p k Fq v`, then `ϕ.asModule S` is a type synonym for `S`, which we
equip with the canonical instance `Module A (ϕ.asModule S)` given by the Drinfeld action `mod' S ϕ`
(i.e. `a • s = ϕ_a s`, evaluated via `eval₂`).

This mirrors `Representation.asModule`, the type synonym carrying the `MonoidAlgebra k G`-module
structure of a `k`-linear representation of `G`. -/
@[nolint unusedArguments]
def asModule (_ : DrinfeldModule A R p k Fq v) := S

instance : AddCommGroup (asModule S ϕ) := inferInstanceAs (AddCommGroup S)

instance [Nontrivial R] [IsReduced R] [IsLeftCancelMulZero S] [FaithfulSMul R S] :
    Module A (asModule S ϕ) := mod' S ϕ

variable (S) in
/-- The additive equivalence from `ϕ.asModule S` to the underlying `S`. This is just the identity,
but it is helpful for typechecking and keeping track of instances. Mirrors
`Representation.asModuleEquiv`. -/
def asModuleEquiv (ϕ : DrinfeldModule A R p k Fq v) : asModule S ϕ ≃+ S := AddEquiv.refl _

lemma asModuleEquiv_smul [Nontrivial R] [IsReduced R] [IsLeftCancelMulZero S] [FaithfulSMul R S]
    (a : A) (s : asModule S ϕ) :
    asModuleEquiv S ϕ (a • s) = eval₂ (algebraMap R S) (asModuleEquiv S ϕ s) (ϕ a) := rfl

lemma mem_torsionBySet_asModule_iff [Nontrivial R] [IsReduced R] [IsLeftCancelMulZero S]
    [FaithfulSMul R S] (I : Ideal A) (x : asModule S ϕ) :
    x ∈ Submodule.torsionBySet A (asModule S ϕ) I ↔ asModuleEquiv S ϕ x ∈ torsion ϕ S I := by
  simp only [Submodule.mem_torsionBySet_iff, torsion, AddSubgroup.mem_mk, AddSubmonoid.mem_mk,
    AddSubsemigroup.mem_mk, mem_setOf_eq, SetLike.mem_coe, Subtype.forall]
  exact forall₂_congr fun a _ ↦ by
    rw [← (asModuleEquiv S ϕ).map_eq_zero_iff, asModuleEquiv_smul]

variable (S) in
def torsionBySetEquivTorsion [Nontrivial R] [IsReduced R] [IsLeftCancelMulZero S]
    [FaithfulSMul R S] (ϕ : DrinfeldModule A R p k Fq v) (I : Ideal A) :
    Submodule.torsionBySet A (asModule S ϕ) I ≃ torsion ϕ S I :=
  (asModuleEquiv S ϕ).toEquiv.subtypeEquiv fun x ↦ mem_torsionBySet_asModule_iff ϕ I x

lemma card_torsion_eq_card_torsionBySet [Nontrivial R] [IsReduced R] [IsLeftCancelMulZero S]
    [FaithfulSMul R S] (I : Ideal A) :
    Nat.card (torsion ϕ S I) = Nat.card (Submodule.torsionBySet A (asModule S ϕ) I) :=
  Nat.card_congr (torsionBySetEquivTorsion S ϕ I).symm

set_option backward.isDefEq.respectTransparency false in
instance [Nontrivial R] [IsReduced R] [IsLeftCancelMulZero S] [FaithfulSMul R S] (I : Ideal A) :
    SMul A (torsion ϕ S I) where
  smul a s := by
    refine ⟨(smul S ϕ).smul a s, ?_⟩
    let : Module A S := mod' S ϕ
    have hs := s.2
    simp only [torsion, Subtype.forall, AddSubgroup.mem_mk, AddSubmonoid.mem_mk,
      AddSubsemigroup.mem_mk, mem_setOf_eq] at hs ⊢
    intro b hb
    simp_rw [← smul_smul] at hs ⊢
    rw [SMul.smul_eq_hSMul, ← smul_assoc, smul_eq_mul, mul_comm, ← smul_eq_mul, smul_assoc,
      hs b hb]
    -- exact smul_zero ϕ a -- Now fails
    conv_rhs => rw [← smul_zero ϕ a]
    rfl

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

-- Module.IsTorsionBySet is not a class
-- TODO: golf
lemma isTorsionBySet [Nontrivial R] [IsReduced R] [IsLeftCancelMulZero S] [FaithfulSMul R S]
    (I : Ideal A) : Module.IsTorsionBySet A (torsion ϕ S I) I := by
  intro ⟨x, hx⟩ a
  ext
  simp only [smul_coe, smul_def, ZeroMemClass.coe_zero]
  simpa only [torsion, Subtype.forall, AddSubgroup.mem_mk, AddSubmonoid.mem_mk,
    AddSubsemigroup.mem_mk, mem_setOf_eq] using hx a

/-- The `I`-torsion of `ϕ` is a module over `A ⧸ I`, since it is killed by `I`. -/
instance [Nontrivial R] [IsReduced R] [IsLeftCancelMulZero S] [FaithfulSMul R S] (I : Ideal A) :
    Module (A ⧸ I) (torsion ϕ S I) :=
  Module.IsTorsionBySet.module (isTorsionBySet ϕ I)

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
    [FaithfulSMul R S] :
    (∀ b ∈ Ideal.span {a}, eval₂ (algebraMap R S) x (ϕ b) = 0) ↔
      eval₂ (algebraMap R S) x (ϕ a) = 0 := by simpa [smul_def] using Ideal.span_smul_eq ϕ a x

theorem Ideal.span_eval_set_eq (a : A) [Nontrivial R] [IsReduced R] [IsLeftCancelMulZero R] :
    {x : R | ∀ b ∈ Ideal.span {a}, SkewPolynomial.eval x (ϕ b) = 0} = {x | eval x (ϕ a) = 0} := by
  ext x
  simpa [smul_def] using Ideal.span_smul_eq ϕ a x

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

open Algebra

variable [v.ExistsPole (coeffRing Fq v)]
  [h : ∀ x : F, Module.Finite Fq[x] (integralClosure Fq[x] F)]
  [IsDomain R] [Algebra (RatFunc Fq) F] [FunctionField Fq F] [IsScalarTower Fq (RatFunc Fq) F]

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

-- TODO: reorganize variables
omit [Fact (Nat.Prime p)] in
include p k Fq in
variable (p k Fq) in
theorem k_neZero : NeZero k := by
  have : 2 ≤ p ^ k := by
    rw [← h_card.out]
    have : Fintype Fq := .ofFinite Fq
    simp only [Nat.card_eq_fintype_card]
    exact IsPrimePow.two_le (FiniteField.isPrimePow_card Fq)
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

/-- The `I`-torsion is finite as soon as `I` contains an element away from the characteristic:
it embeds in the finite `(b)`-torsion. -/
theorem torsion_finite (I : Ideal A) {b : A} (hmem : b ∈ I)
    (hb : b ∉ RingHom.ker (algebraMap A R)) : Finite (torsion ϕ M I) :=
  have : Finite (torsion ϕ M (Ideal.span {b})) := torsion_principal_finite ϕ b hb
  .of_injective (AddSubgroup.inclusion (torsion_le_torsion_principal ϕ I b hmem))
    (AddSubgroup.inclusion_injective _)

omit [Algebra (FractionRing R) M] [IsScalarTower R (FractionRing R) M] in
theorem asModule_smul_surjective (a : A) (ha : a ≠ 0) :
    Function.Surjective (a • · : asModule M ϕ → asModule M ϕ) := by
  have := k_neZero p k Fq
  have hp : 2 ≤ p := Nat.Prime.two_le Fact.out
  have hk : k ≠ 0 := NeZero.ne k
  have hϕa : ϕ a ≠ 0 := by
    contrapose! ha
    apply DrinfeldModule.injective ϕ
    simp [ha]
  intro y
  have hdeg : 0 < ((ϕ a).toPolynomial.map (algebraMap R M)).degree := by
    rw [Polynomial.degree_map_eq_of_injective (FaithfulSMul.algebraMap_injective R M),
      ← Polynomial.natDegree_pos_iff_degree_pos, SkewPolynomial.toPolynomial_degree hp hk hϕa]
    grind
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root
    ((ϕ a).toPolynomial.map (algebraMap R M) - Polynomial.C (asModuleEquiv M ϕ y))
    (by rw [Polynomial.degree_sub_C hdeg]; exact hdeg.ne')
  refine ⟨(asModuleEquiv M ϕ).symm x, (asModuleEquiv M ϕ).injective ?_⟩
  rw [asModuleEquiv_smul, AddEquiv.apply_symm_apply, SkewPolynomial.eval₂_eq_toPolynomial,
    Polynomial.eval₂_eq_eval_map]
  simpa [Polynomial.IsRoot, sub_eq_zero] using hx

noncomputable instance : DivisibleBy (asModule M ϕ) A :=
  divisibleByOfSMulRightSurj _ _ fun ha ↦ asModule_smul_surjective ϕ _ ha

end Roots

section Rank

variable [Algebra (RatFunc Fq) F] [FunctionField Fq F] [IsScalarTower Fq (RatFunc Fq) F]
  [v.IsRankOneDiscrete]

open Algebra

variable [DecidableEq (SkewPolynomial R)] [NoZeroDivisors R] [Nontrivial R]
  [v.ExistsPole ↥(coeffRing Fq v)]
  [h : ∀ x : F, Module.Finite Fq[x] (integralClosure Fq[x] F)]

-- Goss, Lemma 4.5.1. / Rosen Proposition 13.7
lemma exists_nonzero_rank :
    ∃ (n : ℤ) (d : ℤ), 0 < n ∧ 0 < d ∧
      ∀ (a : F), (deg_tau_valuation ϕ a) ^ d = v a ^ (n * (v.degree Fq)) := by
  have : (0 : ℤ) < v.degree Fq := Int.natCast_pos.mpr (v.degree_pos Fq)
  obtain ⟨n, d, hn, hd, h⟩ :=
    Valuation.isEquiv_iff_of_withZeroMulInt.mp (valuation_isEquiv_deg_tau_valuation ϕ).symm
  exact ⟨n, d * (v.degree Fq), hn, by positivity, by simp [zpow_mul, h]⟩

lemma exists_nonzero_rank_normalized :
    ∃ (n : ℤ) (d : ℤ), 0 < n ∧ 0 < d ∧
      ∀ (a : F), (deg_tau_valuation ϕ a) ^ d = v.normalized a ^ (n * (v.degree Fq)) := by
  have : (0 : ℤ) < v.degree Fq := Int.natCast_pos.mpr (v.degree_pos Fq)
  obtain ⟨n, d, hn, hd, h⟩ := Valuation.isEquiv_iff_of_withZeroMulInt.mp
    ((valuation_isEquiv_deg_tau_valuation ϕ).symm.trans v.normalized_isEquiv)
  exact ⟨n, d * (v.degree Fq), hn, by positivity, by simp [zpow_mul, h]⟩

end Rank

end DrinfeldModule

end DrinfeldModule
