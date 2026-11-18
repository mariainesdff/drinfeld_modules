/-
Copyright (c) 2026 María Inés de Frutos-Fernández, Xavier Généreux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: María Inés de Frutos-Fernández, Xavier Généreux
-/
import DrinfeldModules.CoeffRing.Basic
import DrinfeldModules.CoeffRing.Equiv
import DrinfeldModules.ForMathlib.Algebra.Polynomial.Roots
import DrinfeldModules.ForMathlib.Algebra.SkewPolynomial.Additive
import DrinfeldModules.ForMathlib.Algebra.SkewPolynomial.Degree.Units
import Mathlib.FieldTheory.Finite.Valuation
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs

/-! # Drinfeld modules

In this file we introduce Drinfeld modules, the module structure they induce and their torsion
submodules.

Let `Fq` be a finite field with `p ^ n` elements, let `R` be a commutative ring of
characteristic `p`, let `A` be a coefficient ring for a valuation `v` on a field extension `F`
of `Fq`, and let `γ : A →+* R` be a ring homomorphism.

## Main definitions

* `DrinfeldModule`: a Drinfeld `A`-module over `R` is an `Fq`-algebra morphism `ϕ` from `A` to
  `SkewPolynomial R` different from the map `C.comp γ` and such that `(ϕ a).coeff 0 = γ a` for
  all `a : A`.
* `DrinfeldModule.valuation`: the valuation on `F` given by sending `r/s : F`, where `r, s : A`
  to the quotient of `exp ((ϕ r).natDegree : ℤ)` by `exp ((ϕ s).natDegree : ℤ)`.
* `DrinfeldModule.asModule`: given `S : Type*` and `ϕ : DrinfeldModule A R Fq v`, `ϕ.asModule S`
  is a type synonym for `S`, which we equip with the module instance induced by `ϕ`
  (see `DrinfeldModule.module`).
* `DrinfeldModule.smul`: the action of `A` on an `R`-algebra `S` induced by the Drinfeld module `ϕ`,
  given by `a • s = (ϕ a) (s)` for `a : A, s : S`.
* `DrinfeldModule.module` : the module structure on an `R`-algebra `S` with scalar multiplication
  given by `DrinfeldModule.smul`.
* `DrinfeldModule.torsion` : given an ideal `I` of `A`, the `I`-torsion points of the Drinfeld
   module `ϕ` in an `R`-algebra `S` are all the `s : S` such that `(ϕ a) s = 0` for all `a : S`.
  They form an `A`-submodule of `ϕ.asModule S`.

## Main results

* `DrinfeldModule.injective`: the underlying map of a Drinfeld module is injective.
* `DrinfeldModule.valuation_isRankOneDiscrete` : the valuation induced by a Drinfeld module is
  discrete.
* `DrinfeldModule.v_isEquiv_valuation`: the valuation `v` is equivalent to the valuation
  induced by an `A`-Drinfeld module.
* `DrinfeldModule.torsion_principal_eq_rootSet_toPolynomial`: given a nonzero `a : A`, the
  `(a)`-torsion points of `ϕ` on an `R`-algebra `M` are the `M`-roots of the additive polynomial
  induced by `ϕ a`.
* `DrinfeldModule.card_torsion_principal`: given a nonzero `a : A`, there are
  `(p ^ n) ^ (ϕ a).natDegree` `(a)`-torsion points of `ϕ` on an algebraically closed `R`-algebra.
* `DrinfeldModule.torsion_finite`: given an ideal `I` of `A` which contains an element away from
  `RingHom.ker (algebraMap A R)`, the `I`-torsion submodule of `ϕ : DrinfeldModule A R Fq v` is
  finite.

## References

* D. Goss (1998), *Basic Structures of Function Field Arithmetic*.
* M. Rosen (2002), *Number Theory in Function Fields*.

## Tags
Drinfeld module, module, torsion, rank.
-/

universe u

noncomputable section

open Algebra Function MonoidWithZeroHom Set Valuation coeffRing WithZero

section DrinfeldModule

open SkewPolynomial

variable (A R : Type u) {p n : ℕ} [CommRing A] [CommRing R] [Algebra A R]
  [RingFrobData R p n] [CharP R p] [Fact (Nat.Prime p)]
  (Fq : Type u) [Field Fq] [hF : Finite Fq] [h_card : Fact (Nat.card Fq = p ^ n)] [Algebra Fq R]
  {F : Type u} [Field F] [Algebra Fq F] [Algebra Fq A] [Algebra A F] [FaithfulSMul A F]
  (v : Valuation F ℤᵐ⁰)

/-- Let `Fq` be a finite field with `p ^ n` elements, let `R` be a commutative ring of
  characteristic `p`, let `A` be a coefficient ring for a valuation `v` on an `Fq`-algebra `F`,
  and let `γ : A →+* R` be a ring homomorphism.
  A Drinfeld `A`-module over `R` is an `Fq`-algebra morphism `ϕ` from `A` to `SkewPolynomial R`
  different from the map `C.comp γ` and such that `(ϕ a).coeff 0 = γ a` for all `a : A`. -/
@[ext]
structure DrinfeldModule [IsCoeffRing Fq v A] extends
    A →ₐ[Fq] (SkewPolynomial R) where
  coeff_zero' : (coeff · 0).comp toFun = algebraMap A R
  nontrivial : toFun ≠ C.comp (algebraMap A R)

namespace DrinfeldModule

variable {A R Fq v} [IsCoeffRing Fq v A] (ϕ : DrinfeldModule A R Fq v)

instance : FunLike (DrinfeldModule A R Fq v) A (SkewPolynomial R) where
  coe ϕ := ϕ.toFun
  coe_injective ϕ₁ ϕ₂ h := by ext; simp at h; simp [h];

@[simp]
theorem coeff_zero (a : A) : (ϕ a).coeff 0 = algebraMap A R a := funext_iff.mp ϕ.coeff_zero' a

attribute [coe] DrinfeldModule.toAlgHom

lemma toFun_apply (a : A) : ϕ.toFun a = ϕ a := rfl

lemma toRingHom_apply (a : A) : ϕ.toRingHom a = ϕ a := rfl

lemma toAlgHom_apply (a : A) : ϕ.toAlgHom a = ϕ a := rfl

instance : AlgHomClass (DrinfeldModule A R Fq v) Fq A (SkewPolynomial R) where
  map_zero := by simp [← toFun_apply]
  map_one  := by simp [← toFun_apply]
  map_mul  := by simp [← toFun_apply]
  map_add  := by simp [← toFun_apply]
  commutes := by simp [← toFun_apply]

open RatFunc

/-- The underlying map of a Drinfeld module is injective. -/
lemma injective [v.Pole (coeffRing Fq v)] [NoZeroDivisors R] [InjectiveSMul (Multiplicative ℕ) R]
    [Nontrivial R] [Module.Finite Fq[pole Fq v] (integralClosure (Fq[pole Fq v]) F)]
    [Algebra Fq⟮X⟯ F] [FunctionField Fq F] [IsScalarTower Fq Fq⟮X⟯ F] :
    Injective ϕ := by
  by_contra! hϕ
  /- If `ϕ` is not injective, then for every `a : A` such that `ϕ a ≠ 0`, we
    deduce that `ϕ a` is a unit. That is, the image of `ϕ` is a subfield of the
    skew polynomial ring `R{τ}`.-/
  have h (a : A) (h0 : ϕ a ≠ 0) : IsUnit (ϕ a) := by
    suffices IsUnit (⟨ϕ a, ϕ.mem_range_self _⟩ : ϕ.range) by
      exact this.map ϕ.range.subtype
    have h : IsField ϕ.range :=
      /- The key idea is that if `ϕ` is not injective, then `ϕ.range ≃+* A/ker ϕ` is a field,
      since the kernel is a nonzero maximal ideal of the Dedekind domain `A`. -/
      have := IsCoeffRing.isDedekindDomain Fq v A
      ϕ.toRingHom.quotientKerEquivRange.toMulEquiv.symm.isField
        ((Ideal.Quotient.maximal_ideal_iff_isField_quotient _).mp
          ((RingHom.ker_isPrime ..).isMaximal (by rwa [RingHom.injective_iff_ker_eq_bot] at hϕ)))
    exact isUnit_iff_exists_inv.mpr (h.mul_inv_cancel (Subtype.coe_ne_coe.mp h0))
  simp only [ne_eq, SkewPolynomial.isUnit_iff] at h
  /- However, the units of `R{τ}` agree with the units of `R`. Therefore the nontriviality
  condition in the definition of the Drinfeld module leads to a contradiction. -/
  obtain ⟨x, hx⟩ := by simpa [funext_iff] using DrinfeldModule.nontrivial ϕ
  by_cases h0 : ϕ x = 0
  · simp [toAlgHom_apply, h0, ← ϕ.coeff_zero] at hx
  · obtain ⟨r, hr, heq⟩ := h x h0
    rw [toAlgHom_apply, ← heq] at hx
    rw [SkewPolynomial.ext_iff] at heq
    specialize heq 0
    simp_all

section Valuation

variable [NoZeroDivisors R] [InjectiveSMul (Multiplicative ℕ) R] [Nontrivial R]
  [DecidableEq (SkewPolynomial R)]

/-- The valuation on `A` associated to the Drinfeld module `ϕ`, defined by sending `a : A` to
  `exp ((ϕ a).natDegree : ℤ)`. -/
def valuationIsCoeffRing : Valuation A ℤᵐ⁰ where
  toFun a      := if ϕ a = 0 then 0 else exp ((ϕ a).natDegree : ℤ)
  map_zero'    := by simp
  map_one'     := by simp
  map_mul' a b := by
    have (hb : ϕ b ≠ 0) : (⇑φ)^[(ϕ a).natDegree] (ϕ b).leadingCoeff ≠ 0 := by
      have hinj : Injective (φ)^[(ϕ a).natDegree] :=
        (iterateFrobenius_inj R p n).iterate (ϕ a).natDegree
      contrapose! hb
      rw [← leadingCoeff_eq_zero, ← hinj.eq_iff, iterate_map_zero φ (ϕ a).natDegree, hb]
    split_ifs <;> simp_all;
  map_add_le_max' a b := by
   -- aesop (add norm [natDegree_add_le_or]) --takes about 0.6 seconds longer
    split_ifs with hab _ _ _ ha hb hb
    all_goals try exact zero_le
    · simp [map_add, ha, hb] at hab
    · simp [ha]
    · simp [hb]
    · simp [natDegree_add_le_or]

@[simp]
theorem valuationIsCoeffRing_apply_of_ne_zero {a : A} (ha : ϕ a ≠ 0) :
    valuationIsCoeffRing ϕ a = exp ((ϕ a).natDegree : ℤ) := by
  simp [valuationIsCoeffRing, ha]

theorem exists_one_lt_valuationIsCoeffRing : ∃ a, 1 < valuationIsCoeffRing ϕ a := by
  simp only [valuationIsCoeffRing, Valuation.coe_mk, MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk]
  by_contra! hle
  have heq (a : A) : ϕ a = (SkewPolynomial.C ∘ (algebraMap A R)) a := by
    ext n
    by_cases h0 : ϕ a = 0
    · by_cases hn : n = 0
      · simp [hn]
      · simp [h0, hn, SkewPolynomial.coeff_C]
    · specialize hle a
      simp only [ite_eq_right h0, ← exp_zero, exp_le_exp, Int.natCast_nonpos_iff] at hle
      rw [SkewPolynomial.eq_C_of_natDegree_eq_zero hle, coeff_zero, comp_apply]
  exact DrinfeldModule.nontrivial ϕ (funext_iff.mpr heq)

variable [Algebra Fq⟮X⟯ F] [FunctionField Fq F] [IsScalarTower Fq Fq⟮X⟯ F] [v.Pole (coeffRing Fq v)]
  [Module.Finite Fq[pole Fq v] (integralClosure (Fq[pole Fq v]) F)]

lemma nonZeroDivisors_le_supp_primeCompl :
    nonZeroDivisors A ≤ ϕ.valuationIsCoeffRing.supp.primeCompl := by
  intro x hx
  simp only [valuationIsCoeffRing, Ideal.mem_primeCompl_iff, mem_supp_iff, Valuation.coe_mk,
    MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk, ite_eq_left_iff, exp_ne_zero, imp_false,
    Decidable.not_not]
  suffices ¬ϕ x = ϕ 0 by simp_all
  have : Nontrivial A := by
    use 0, 1
    have : algebraMap A F 0 ≠ algebraMap A F 1 := by simp
    exact fun a => this (congrArg (⇑(algebraMap A F)) a)
  exact Injective.ne (DrinfeldModule.injective ..) (nonZeroDivisors.ne_zero hx)

/-- The `DrinfeldModule.valuation` of `x = r/s : F` is the quotient of `exp ((ϕ r).natDegree : ℤ)`
  by `exp ((ϕ s).natDegree : ℤ)`. -/
def valuation : Valuation F ℤᵐ⁰ :=
  have : IsFractionRing A F := IsCoeffRing.isFractionRing Fq v A
  (valuationIsCoeffRing ϕ).extendToLocalization (nonZeroDivisors_le_supp_primeCompl ϕ) F

@[simp]
theorem valuation_apply_algebraMap (a : A) :
    ϕ.valuation (algebraMap _ F a) = valuationIsCoeffRing ϕ a := by
  simp [valuation]

/-- There exists an element in the coefficient ring `A` whose `ϕ.valuation` is greater than one. -/
theorem exists_one_lt_valuation :
    ∃ a : A, 1 < ϕ.valuation (algebraMap _ F a) := by
  obtain ⟨a, ha⟩ := exists_one_lt_valuationIsCoeffRing ϕ
  exact ⟨a, by simp [ha]⟩

lemma valuation_valueGroup_nontrivial :
    Nontrivial (valueGroup (ofClass ϕ.valuation)) := by
  obtain ⟨x, hx⟩ := exists_one_lt_valuation ϕ
  use 1, ⟨(Units.mk0 (ϕ.valuation (algebraMap A F x)) (by aesop)),
    mem_valueGroup _ (by simp [- valuation_apply_algebraMap])⟩
  simpa [Subtype.ext_iff, ← Units.val_inj] using hx.ne

/-- The valuation induced by a Drinfeld module is discrete. -/
instance valuation_isRankOneDiscrete :
    ϕ.valuation.IsRankOneDiscrete :=
  have : Nontrivial (valueGroup (ofClass ϕ.valuation)) := valuation_valueGroup_nontrivial _
  IsRankOneDiscrete.mk' ϕ.valuation

/-- The valuation `v` is equivalent to `ϕ.valuation`.
  [Goss, Lemma 4.5.1], [Rosen, Proposition 13.7]. -/
lemma v_isEquiv_valuation : v.IsEquiv ϕ.valuation := by
  refine IsEquiv.symm ?_
  by_contra hne
  obtain ⟨a, ha⟩ := exists_one_lt_valuation ϕ
  have hmem : algebraMap A F a ∈ coeffRing Fq v := (mem_coeffRing_iff v).mpr (IsCoeffRing.reg a)
  rw [mem_coeffRing_iff_valuation] at hmem
  exact absurd (hmem ϕ.valuation hne) (not_le.mpr ha)

end Valuation

section asModule

/-- If `ϕ : DrinfeldModule A R Fq v`, then `ϕ.asModule S` is a type synonym for `S`, which we
equip below with the `Module A (ϕ.asModule S)` instance given by the Drinfeld action
`DrinfeldModule.module S ϕ` (i.e. `a • s = (ϕ a) (s)`, evaluated via `eval₂`).

This mirrors `Representation.asModule`, the type synonym carrying the `MonoidAlgebra k G`-module
structure of a `k`-linear representation of `G`. -/
@[nolint unusedArguments]
def asModule (S : Type*) (_ : DrinfeldModule A R Fq v) := S

variable (S : Type*) [Ring S]

instance : AddCommGroup (asModule S ϕ) := inferInstanceAs (AddCommGroup S)

/-- The additive equivalence from `ϕ.asModule S` to the underlying `S`. This is just the identity,
  but it is helpful for typechecking and keeping track of instances. Mirrors
  `Representation.asModuleEquiv`. -/
def asModuleEquiv (ϕ : DrinfeldModule A R Fq v) : asModule S ϕ ≃+ S := AddEquiv.refl _

variable {S}

/-- The underlying set of a set-like object over `ϕ.asModule S`, returned as a `Set S` via
  `(asModuleEquiv S ϕ).symm`. -/
def asModule.toSet {ϕ : DrinfeldModule A R Fq v} {σ : Type*} [SetLike σ (asModule S ϕ)] (T : σ) :
    Set S :=
  (asModuleEquiv S ϕ).symm ⁻¹' (T : Set (asModule S ϕ))

/-- Any set-like object over `ϕ.asModule S` coerces to a set in `S`.
  This instance is scoped in the `DrinfeldModule` namespace. -/
scoped instance {ϕ : DrinfeldModule A R Fq v} {σ : Type*} [SetLike σ (asModule S ϕ)] :
    CoeHead σ (Set S) := ⟨asModule.toSet⟩

@[simp]
lemma asModule.mem_coe {ϕ : DrinfeldModule A R Fq v} {σ : Type*} [SetLike σ (asModule S ϕ)]
    {T : σ} {x : S} : x ∈ (T : Set S) ↔ (asModuleEquiv S ϕ).symm x ∈ T := Iff.rfl

/-- A set-like object over `ϕ.asModule S` is in bijection with its underlying set in `S`. -/
def asModule.equivCoe {ϕ : DrinfeldModule A R Fq v} {σ : Type*} [SetLike σ (asModule S ϕ)]
    (T : σ) : T ≃ (T : Set S) :=
  (asModuleEquiv S ϕ).toEquiv.subtypeEquiv fun _ ↦ Iff.rfl

end asModule

section Torsion

variable (S : Type*) [CommRing S] [Algebra R S] [CharP S p] [RingFrobData S p n]

/-- The action of `A` on an `R`-algebra `S` induced by the Drinfeld module `ϕ`,
  given by `a • s = (ϕ a) (s)` for `a : A, s : S`. -/
@[simps, implicit_reducible]
def smul (ϕ : DrinfeldModule A R Fq v) : SMul A S where
  smul a s := eval₂ (algebraMap _ _ ) s (ϕ a)

variable {S}

lemma smul_def (ϕ : DrinfeldModule A R Fq v) (a : A) (s : S) :
    (smul S ϕ).smul a s = eval₂ (algebraMap _ _ ) s (ϕ a) := rfl

lemma one_smul (ϕ : DrinfeldModule A R Fq v) (s : S) :
    (smul S ϕ).smul 1 s = s := by simp [smul_def]

lemma zero_smul (ϕ : DrinfeldModule A R Fq v) (s : S) :
    (smul S ϕ).smul 0 s = 0 := by simp [smul_def]

lemma smul_zero (ϕ : DrinfeldModule A R Fq v) (a : A) :
    (smul S ϕ).smul a 0 = 0 := by simp [smul_def, eval₂_def]

theorem smul_add (ϕ : DrinfeldModule A R Fq v) (a : A) (s t : S) :
    (smul S ϕ).smul a (s + t) = (smul S ϕ).smul a s + (smul S ϕ).smul a t := by simp [smul_def]

theorem add_smul (ϕ : DrinfeldModule A R Fq v) (a b : A) (s : S) :
    (smul S ϕ).smul (a + b) s = (smul S ϕ).smul a s + (smul S ϕ).smul b s := by simp [smul_def]
section FaithfulSMul

variable [Nontrivial R] [IsReduced R] [IsLeftCancelMulZero S] [FaithfulSMul R S]

theorem mul_smul (ϕ : DrinfeldModule A R Fq v) (a b : A) (s : S) :
    (smul S ϕ).smul (a * b) s = (smul S ϕ).smul a ((smul S ϕ).smul b s) := by
  simp only [smul_def, map_mul]
  rw [eval₂_mul]
  · exact (faithfulSMul_iff_algebraMap_injective R S).mp inferInstance
  · intro n r
    simp [RingFrobData.smul_def, iterateFrobenius, powMonoidHom]
  · exact (iterateFrobenius_inj R p n)

variable (S) in
/-- The `A`-module structure on an `R`-algebra `S` induced by the Drinfeld module `ϕ`. -/
@[implicit_reducible]
def module (ϕ : DrinfeldModule A R Fq v) : Module A S where
  smul a s  := (smul S ϕ).smul a s
  one_smul  := one_smul ϕ
  mul_smul  := mul_smul ϕ
  smul_zero := smul_zero ϕ
  smul_add  := smul_add ϕ
  add_smul  := add_smul ϕ
  zero_smul := zero_smul ϕ

instance : Module A (asModule S ϕ) := module S ϕ

@[simp]
lemma asModuleEquiv_smul (a : A) (s : asModule S ϕ) :
    asModuleEquiv S ϕ (a • s) = eval₂ (algebraMap R S) (asModuleEquiv S ϕ s) (ϕ a) :=
  rfl

@[simp]
lemma smul_asModuleEquiv_symm (a : A) (x : S) :
    a • (asModuleEquiv S ϕ).symm x = (asModuleEquiv S ϕ).symm (eval₂ (algebraMap R S) x (ϕ a)) :=
  rfl

variable (S) in
/-- Given an ideal `I` of `A`, the `I`-torsion points of the Drinfeld module `ϕ` in an `R`-algebra
  `S` are all the `s : S` such that `(ϕ a) s = 0` for all `a : S`.
  They form an `A`-submodule of `S` when `S` is endowed with the `A`-action induced by `ϕ`. -/
def torsion (I : Ideal A) : Submodule A (asModule S ϕ) := Submodule.torsionBySet A (asModule S ϕ) I

variable {ϕ} in
lemma torsion_smul_def (I : Ideal A) (a : A) (s : ϕ.torsion S I) :
    (a • s : ϕ.torsion S I) =
      (asModuleEquiv S ϕ).symm (eval₂ (algebraMap R S) (asModuleEquiv S ϕ s) (ϕ a)) := rfl

lemma isTorsionBySet (I : Ideal A) : Module.IsTorsionBySet A (ϕ.torsion S I) I :=
  Submodule.torsionBySet_isTorsionBySet _

/-- The `I`-torsion of `ϕ` is a module over `A ⧸ I`, since it is killed by `I`. -/
instance (I : Ideal A) : Module (A ⧸ I) (ϕ.torsion S I) :=
  Module.IsTorsionBySet.module (isTorsionBySet ϕ I)

variable {ϕ}

theorem torsion_le_torsion_principal {I : Ideal A} {a : A} (ha : a ∈ I) :
    ϕ.torsion S I ≤ ϕ.torsion S (Ideal.span {a}) := by
  intro x
  simp only [torsion, Submodule.mem_torsionBySet_iff, SetLike.coe_sort_coe, Subtype.forall,
    Submodule.torsionBySet_ideal_span_singleton_eq, Submodule.mem_torsionBy_iff]
  exact fun hx ↦ hx _ ha

end FaithfulSMul

variable {M : Type*} [Field M] [Algebra R M] [FaithfulSMul R M] [CharP M p] [RingFrobData M p n]
  [v.Pole (coeffRing Fq v)] [Module.Finite Fq[pole Fq v] (integralClosure (Fq[pole Fq v]) F)]
  [IsDomain R] [Algebra Fq⟮X⟯ F] [FunctionField Fq F] [IsScalarTower Fq Fq⟮X⟯ F] {ϕ}

private lemma n_ne_zero (p n : ℕ) (Fq : Type*) [Field Fq] [Finite Fq]
    [h_card : Fact (Nat.card Fq = p ^ n)] : n ≠ 0 := by
  have : 2 ≤ p ^ n := by
    rw [← h_card.out]
    have : Fintype Fq := .ofFinite Fq
    simp only [Nat.card_eq_fintype_card]
    exact IsPrimePow.two_le (FiniteField.isPrimePow_card Fq)
  aesop

/-- Given a nonzero `a : A`, the `(a)`-torsion points of `ϕ` on an `R`-algebra `M` are the
 `M`-roots of the additive polynomial induced by `ϕ a`. -/
theorem torsion_principal_eq_rootSet_toPolynomial {a : A} (ha : a ≠ 0) :
    ϕ.torsion M (Ideal.span {a}) = (ϕ a).toPolynomial.rootSet M := by
  have hn : n ≠ 0 := n_ne_zero p n Fq
  have : ϕ a ≠ 0 := (map_ne_zero_iff ϕ ϕ.injective).mpr ha
  have hp : 2 ≤ p := Nat.Prime.two_le Fact.out
  ext x
  simp [torsion, SkewPolynomial.eval₂_eq_toPolynomial, Polynomial.mem_rootSet,
    SkewPolynomial.toPolynomial_eq_zero_iff _ hp hn, Polynomial.aeval_def, and_iff_right this]

theorem torsion_principal_finite {a : A} (ha : a ≠ 0) :
    Finite (ϕ.torsion M (Ideal.span {a})) := by
  have := (ϕ a).toPolynomial.rootSet_finite M
  rwa [← torsion_principal_eq_rootSet_toPolynomial ha] at this

/-- Given an ideal `I` of `A` which contains an element `b` away from
  `RingHom.ker (algebraMap A R)`, `ϕ.torsion M I` is finite, since it embeds in the finite
  `(b)`-torsion. -/
theorem torsion_finite (I : Ideal A) {a : A} (haI : a ∈ I) (ha0 : a ≠ 0) :
    Finite (ϕ.torsion M I) :=
  have : Finite (ϕ.torsion M (Ideal.span {a})) := torsion_principal_finite ha0
  .of_injective (β := ϕ.torsion M (Ideal.span {a}))
    (Submodule.inclusion (M := (asModule M ϕ)) (torsion_le_torsion_principal haI))
    (Submodule.inclusion_injective _)

variable [IsAlgClosed M]

theorem asModule_smul_surjective {a : A} (ha : a ≠ 0) :
    Function.Surjective (a • · : asModule M ϕ → asModule M ϕ) := by
  have hp : 2 ≤ p := Nat.Prime.two_le Fact.out
  have hϕa : ϕ a ≠ 0 := by
    contrapose! ha
    apply DrinfeldModule.injective ϕ
    simp [ha]
  intro y
  have hdeg : 0 < ((ϕ a).toPolynomial.map (algebraMap R M)).degree := by
    rw [Polynomial.degree_map_eq_of_injective (FaithfulSMul.algebraMap_injective R M),
      ← Polynomial.natDegree_pos_iff_degree_pos,
      SkewPolynomial.toPolynomial_degree hp (n_ne_zero p n Fq) hϕa]
    grind
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root
    ((ϕ a).toPolynomial.map (algebraMap R M) - Polynomial.C (asModuleEquiv M ϕ y))
    (by rw [Polynomial.degree_sub_C hdeg]; exact hdeg.ne')
  refine ⟨(asModuleEquiv M ϕ).symm x, (asModuleEquiv M ϕ).injective ?_⟩
  simpa [SkewPolynomial.eval₂_eq_toPolynomial, Polynomial.eval₂_eq_eval_map, sub_eq_zero] using hx

noncomputable instance : DivisibleBy (asModule M ϕ) A :=
  divisibleByOfSMulRightSurj _ _ fun ha ↦ asModule_smul_surjective ha

variable [Algebra (FractionRing R) M] [IsScalarTower R (FractionRing R) M]

theorem card_torsion_principal {a : A} (ha : a ∉ RingHom.ker (algebraMap A R)) :
    Nat.card (ϕ.torsion M (Ideal.span {a})) = (p ^ n) ^ (ϕ a).natDegree := by
  have h0 : a ≠ 0 := by contrapose! ha; simp [ha]
  have : ϕ a ≠ 0 := by
    contrapose! h0
    exact DrinfeldModule.injective ϕ (by simp [h0])
  have hp : 2 ≤ p := Nat.Prime.two_le Fact.out
  have hn : n ≠ 0 := n_ne_zero p n Fq
  rw [Nat.card_congr (asModule.equivCoe _), torsion_principal_eq_rootSet_toPolynomial h0,
    ← SkewPolynomial.toPolynomial_degree hp hn this, Polynomial.rootSet_algebraMap (FractionRing R)]
  have hdeg : ((ϕ a).toPolynomial.map (algebraMap R (FractionRing R))).natDegree =
      ((ϕ a).toPolynomial).natDegree := by aesop
  simp only [Nat.card_eq_fintype_card, ← hdeg]
  apply Polynomial.card_rootSet_eq_natDegree
  · use 0, Polynomial.C (algebraMap R (FractionRing R) (algebraMap A R a))⁻¹
    simp only [zero_mul, Polynomial.derivative_map,
      SkewPolynomial.toPolynomial_derivative (ϕ a) hp hn, coeff_zero, Polynomial.map_C,
      zero_add]
    rw [← Polynomial.C_mul, inv_mul_cancel₀ (by simp_all), map_one]
  · exact IsAlgClosed.splits
      (Polynomial.map (algebraMap (FractionRing R) M)
        (Polynomial.map (algebraMap R (FractionRing R)) (ϕ a).toPolynomial))

end Torsion

end DrinfeldModule

end DrinfeldModule
