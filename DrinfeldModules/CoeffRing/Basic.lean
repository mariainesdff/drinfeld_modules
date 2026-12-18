/-
Copyright (c) 2026 María Inés de Frutos-Fernández, Xavier Généreux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: María Inés de Frutos-Fernández, Xavier Généreux
-/
import DrinfeldModules.CoeffRing.Defs
import DrinfeldModules.ForMathlib.RingTheory.Adjoin.Polynomial.Transcendental
import DrinfeldModules.ForMathlib.RingTheory.DedekindDomain.ComapMaximalIdeal
import DrinfeldModules.ForMathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.NumberTheory.ClassNumber.AdmissibleCardPowDegree
import Mathlib.NumberTheory.ClassNumber.Finite
import Mathlib.RingTheory.ClassGroup.ExtendedHom

/-! # Coefficient rings of Drinfeld modules

We show that the coefficient ring of a Drinfeld module is a Dedekind domain with finite class
number. Let `k, F` be fields, let `v` be a valuation on `F` and let `π : v.coeffRing k`
denote an element that is non-integral at `v`.

## Main definitions
* `Valuation.coeffRing.polynomialAlgEquivAdjoinNonInteger`: the `k`-algebra isomorphism between
  `k[X]` and `k[π]`sending `X` to `π`.
* `ratFuncAlgEquivFieldAdjoinNonInteger`: the `k`-algebra isomorphism between `k⟮X⟯` and
  `k⟮algebraMap (v.coeffRing k) F π⟯` sending `X` to `π`.

## Main results
* `Valuation.coeffRing.transcendental_nonInteger`: `π` is transcendental over `k`.
* `Valuation.coeffRing.instIsDedekindDomain`:`v.coeffRing k` is a Dedekind domain.
* `Valuation.coeffRing.instIsFractionRing`: `F` is a fraction ring of the coefficient ring.
* `Valuation.coeffRing.fintypeClassGroup`: the class group of the coefficient ring
  is finite.
We transport these result to any `A` satisfying `IsCoeffRing k v`:
* `Valuation.IsCoeffRing.isDedekindDomain`: `A` is a Dedekind domain.
* `Valuation.IsCoeffRing.isFractionRing`: `F` is a fraction ring for `A`.
* `Valuation.IsCoeffRing.finite_classGroup`: the class group of `A` is finite.

## Declaration of AI use
In this file, Xavier Généreux used the following tool(s):
`Gemini 3 / 3.1 Pro (chat)`: proof ideas and lemma suggestions.
-/

universe u

noncomputable section

open Algebra Function Valuation IntermediateField RatFunc

variable (k : Type*) [Field k] {F : Type u} [Field F] [Algebra k F]
  {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ)

/- We assume that the coefficient ring contains an element that is non-integral at `v`, although
  this is actually a consequence of the Riemann-Roch theorem.
  See also the file `Examples/NonInteger.lean.` for explicit examples of non-integers. -/
variable [v.NonInteger (v.coeffRing k)]

local notation "π" => coeffRing.nonInteger k v

namespace Valuation.coeffRing

section AdjoinNonInteger

open coeffRing Polynomial

variable [v.IsTrivialOn k]

lemma aeval_nointegral_injective : Injective (aeval (R := k) π) := by
  set x := π with hx_def
  rw [injective_iff_map_eq_zero]
  intro p hp
  by_cases hd : p.natDegree = 0
  · rw [eq_C_of_natDegree_eq_zero hd] at hp ⊢
    simpa [aeval_C, map_eq_zero, C_eq_zero] using hp
  · by_contra hp0
    have hlt : 1 < v x.val := coeffRing.one_lt_valuation_nonInteger k v
    have hp_val : v ((aeval x.val).toRingHom p) = 0 := by simp_all
    have hpv0 : v x.val ≠ 0 := ne_of_gt (lt_trans zero_lt_one hlt)
    have hvd {d : ℕ} (hd : d ∈ p.support) :
        v (algebraMap k F (p.coeff d) * x.val ^ d) = v x.val ^ d := by
      rw [map_mul, map_pow, IsTrivialOn.eq_one _ (mem_support_iff.mp hd), one_mul]
    have hlc : v (algebraMap k F (p.coeff p.natDegree) * x.val ^ p.natDegree) =
        (v x.val) ^ p.natDegree := hvd (natDegree_mem_support_of_ne_zero hp0)
    have hp_val' : v (algebraMap k F p.leadingCoeff * x.val ^ p.natDegree) =
        v ((aeval x.val).toRingHom p) := by
      rw [eq_comm]
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_def, eval₂_eq_sum]
      apply map_sum_eq_of_lt _ (natDegree_mem_support_of_ne_zero hp0)
      intro d hd
      have hd' : d ∈ p.support := by
        rw [← Finset.mem_coe] at hd ⊢
        exact Set.mem_of_subset_of_mem (by simp only [Finset.coe_sdiff, Set.sdiff_subset]) hd
      rw [hvd hd', hlc, pow_lt_pow_iff_right₀ hlt]
      simp only [Finset.mem_sdiff, mem_support_iff, ne_eq, Finset.mem_singleton] at hd
      exact lt_of_le_of_ne (le_natDegree_of_mem_supp d hd') hd.2
    simp_all [pow_eq_zero_iff hd]

lemma aeval_algebraMap_nonInteger_injective :
    Injective (aeval (R := k) (algebraMap _ F π)).toRingHom := by
  intro a₁ a₂ h
  apply aeval_nointegral_injective k v (FaithfulSMul.algebraMap_injective _ F _)
  simpa [aeval_algebraMap_apply] using h

lemma transcendental_nonInteger : Transcendental k π :=
    transcendental_iff_injective.mpr (aeval_nointegral_injective ..)

section HeightOneSpectrum

open IsDedekindDomain

instance : Fact (Transcendental k π) := ⟨transcendental_nonInteger k v⟩

lemma prime_nonInteger : Prime (⟨π, Algebra.self_mem_adjoin_singleton k π⟩ : k[π]) := by
  let x : k[π] := Polynomial.algEquivOfTranscendental (R := k) π (transcendental_nonInteger k v) X
  have hx : Prime x := (MulEquiv.prime_iff (algEquivOfTranscendental k π
    (transcendental_nonInteger k v))).mpr prime_X
  convert hx
  rw [algEquivOfTranscendental_apply_X π (transcendental_nonInteger k v)]

lemma prime_nonInteger_sub_C (c : k) : Prime (⟨π - (algebraMap k _ c), by
    have := aeval_mem_adjoin_singleton k (p := Polynomial.X - (algebraMap k _ c)) π
    simpa using this⟩ : k[π]) := by
  let x := Polynomial.algEquivOfTranscendental (R := k) π (transcendental_nonInteger k v)
    ((X : k[X]) - (C c : k[X]))
  have hx : Prime x := (MulEquiv.prime_iff (algEquivOfTranscendental k π
    (transcendental_nonInteger k v))).mpr (prime_X_sub_C c)
  convert hx
  simp

instance : Nontrivial (HeightOneSpectrum k[π]) where
  exists_pair_ne := by
    let hP := HeightOneSpectrum.ofPrime (Ideal.prime_span_singleton_iff.mpr (prime_nonInteger k v))
    use hP, (HeightOneSpectrum.ofPrime
      (Ideal.prime_span_singleton_iff.mpr (prime_nonInteger_sub_C k v 1)))
    simp only [HeightOneSpectrum.ofPrime, map_one, ne_eq, HeightOneSpectrum.mk.injEq, hP]
    intro h
    apply Ideal.IsPrime.one_notMem hP.isPrime
    let p : k[π] := ⟨π, Algebra.self_mem_adjoin_singleton k π⟩
    let p1 : k[π] := ⟨π - 1, by simpa using aeval_mem_adjoin_singleton k (p := (X : k[X]) - 1) π⟩
    have hsub : p - p1 = 1 := by simp [Subtype.ext_iff, p, p1]
    simp only [← hsub, HeightOneSpectrum.ofPrime_asIdeal, hP]
    exact Ideal.sub_mem _ (Ideal.mem_span_singleton_self p) (h ▸ Ideal.mem_span_singleton_self p1)

end HeightOneSpectrum

lemma transcendental_algebraMap_nonInteger :
    Transcendental k (algebraMap _ F π) :=
  transcendental_iff_injective.mpr (aeval_algebraMap_nonInteger_injective _ _)

/-- The polynomial ring `k[X]` is `k`-algebra isomorphic to `k[π]`, since the non-integer `π` is
transcendental over `k`. -/
def polynomialAlgEquivAdjoinNonInteger : k[X] ≃ₐ[k] k[π] :=
  algEquivOfTranscendental k _ (transcendental_nonInteger _ _)

@[simps]
instance : SMul k[X] k⟮algebraMap _ F π⟯ where
  smul c x := polynomialAlgEquivAdjoinNonInteger k v c • x

instance : Algebra k[X] k⟮algebraMap _ F π⟯ where
  algebraMap := (algebraMap _ _).comp (polynomialAlgEquivAdjoinNonInteger k v).toRingHom
  commutes' _ _ := by rw [mul_comm]
  smul_def' c x := by
    rw [smul_def, Algebra.smul_def, RingHom.comp_apply]
    simp

lemma algebraMap_poly_eq (f : k[X]) :
    algebraMap _ k⟮algebraMap _ F π⟯ f =
      algebraMap _ _ (polynomialAlgEquivAdjoinNonInteger k v f) := rfl

/-- `k⟮X⟯` is `k⟮algebraMap (v.coeffRing k) F π⟯` as a `k`-algebra, via the map induced (on
  fraction fields) by the isomorphism `k[X] ≃ k[π]`. -/
def ratFuncAlgEquivFieldAdjoinNonInteger :  k⟮X⟯ ≃ₐ[k[X]] k⟮algebraMap _ F π⟯ :=
  AlgEquiv.ofCommutes
    (RatFunc.algEquivOfTranscendental (algebraMap _ F π)
      (transcendental_algebraMap_nonInteger k v)).toRingEquiv
    fun c ↦ by
      ext
      rw [AlgEquiv.coe_toRingEquiv, RatFunc.algEquivOfTranscendental_algebraMap (algebraMap _ F π)
        (transcendental_algebraMap_nonInteger k v)]
      rw [algebraMap_poly_eq k v]
      simp only [AdjoinSimple.coe_aeval_gen_apply, polynomialAlgEquivAdjoinNonInteger,
        Polynomial.algEquivOfTranscendental_apply]
      rw [aeval_algebraMap_apply, ← Algebra.adjoin_aeval_self]
      rfl

instance : IsFractionRing k[π] k⟮algebraMap _ F π⟯ := by
  rw [IsFractionRing.isFractionRing_iff_of_base_ringEquiv _
    (polynomialAlgEquivAdjoinNonInteger k v).symm.toRingEquiv]
  exact IsFractionRing.of_algEquiv (ratFuncAlgEquivFieldAdjoinNonInteger k v)

instance : IsScalarTower k k[π] k⟮algebraMap _ F π⟯ where
  smul_assoc c p f := by simp only [Algebra.smul_def, map_mul, mul_assoc]; rfl

end AdjoinNonInteger

section integralClosure

open IsDedekindDomain.HeightOneSpectrum

variable {v} {Q : Place k F} (hQv : ¬ Q.valuation.IsEquiv v)

theorem adjoinNonInteger_le_valuationSubring (hQv : ¬ Q.valuation.IsEquiv v) :
    k[algebraMap _ F π].toSubring ≤ Q.toValuationSubring.toSubring := by
  apply Algebra.adjoin_singleton_le (S := Q.toSubalgebra)
  simpa using (π).prop Q hQv

theorem integralClosure_adjoinNonInteger_le_valuationSubring (hQv : ¬ Q.valuation.IsEquiv v) :
    (integralClosure k[π] F).toSubring ≤ Q.toValuationSubring.toSubring := by
  have : IsIntegrallyClosedIn Q.toValuationSubring.toSubring F :=
    IsIntegralClosure.of_isIntegrallyClosed Q.toValuationSubring _ F
  rw [Subring.integralClosure_le_iff]
  intro y
  apply adjoinNonInteger_le_valuationSubring k hQv
  exact (algebraMap k[π] k[algebraMap _ F π] y).property

theorem nonInteger_mem_integralClosure : (π).val ∈ (integralClosure k[π] F) := by
  simp only [mem_integralClosure_iff]
  change IsIntegral k[π]
    (algebraMap _ F (algebraMap _ (v.coeffRing k) (⟨π, self_mem_adjoin_singleton k π⟩ : k[π])))
  exact isIntegral_algebraMap

theorem not_isEquiv_iff_forall_mem_valuationSubring :
    ¬ Q.valuation.IsEquiv v ↔
      ∀ r : integralClosure k[π] F, algebraMap _ F r ∈ Q.toValuationSubring :=
  ⟨fun hQv r ↦ integralClosure_adjoinNonInteger_le_valuationSubring k hQv r.property,
    fun hmem hequiv ↦ not_le_of_gt (coeffRing.one_lt_valuation_nonInteger k v)
    (hequiv.le_one_iff_le_one.mp ((Q.toValuationSubring.valuation_le_one_iff _).mpr
      (hmem ⟨π, nonInteger_mem_integralClosure k⟩)))⟩

instance : Algebra k (integralClosure k[π] F) :=
 (integralClosure k[π] F).algebra'

instance : IsScalarTower k (integralClosure k[π] F) F := .of_algebraMap_eq (congrFun rfl)

end integralClosure

section AbsoluteValue

open Polynomial

variable [Finite k] [IsTrivialOn k v]

/-- Fintype instance for finite `k`. -/
local instance : Fintype k := Fintype.ofFinite k

/-- The absolute value on `k[π]` sending `f : k[π]` to `q ^ degree f`, where `q` denotes
  the size of `k` and `degree f` is the degree of `f` as a polynomial in `π`. -/
def absoluteValue : AbsoluteValue k[π] ℤ where
  toFun r  := cardPowDegree ((polynomialAlgEquivAdjoinNonInteger k v).symm r)
  map_mul' := by simp
  nonneg'  := by simp
  eq_zero' := by simp
  add_le' r s := by
    rw [map_add]
    exact cardPowDegree.add_le ((polynomialAlgEquivAdjoinNonInteger k v).symm r)
      ((polynomialAlgEquivAdjoinNonInteger k v).symm s)

/-- `Valuation.coeffRing.absoluteValue k v` is an admissible absolute value. -/
def absoluteValueIsAdmissible : (absoluteValue k v).IsAdmissible where
  map_lt_map_iff' {r} {s} := by
    simp only [absoluteValue, AbsoluteValue.coe_mk, MulHom.coe_mk]
    rw [cardPowDegreeIsAdmissible.map_lt_map_iff']
    rfl
  card x := cardPowDegreeIsAdmissible.card x
  exists_partition' n ε hε {b} hb A := by
    let c := (polynomialAlgEquivAdjoinNonInteger k v).symm b
    have hc : c ≠ 0 := by simp [c, hb]
    let B := (polynomialAlgEquivAdjoinNonInteger k v).symm.toFun.comp A
    obtain ⟨t, ht⟩ := cardPowDegreeIsAdmissible.exists_partition' n hε hc B
    use t
    intro n m h
    specialize ht n m h
    simp only [AlgEquiv.toEquiv_eq_coe, Equiv.toFun_as_coe, EquivLike.coe_coe, Function.comp_apply,
      zsmul_eq_mul, B, c] at ht
    simp_rw [absoluteValue, AbsoluteValue.coe_mk, MulHom.coe_mk, _root_.map_sub, zsmul_eq_mul]
    -- The `%` on `k[π]` is transported along `polynomialAlgEquivAdjoinNonInteger`, so both sides
    -- agree definitionally once the equiv is peeled off.
    convert ht <;> exact (AlgEquiv.symm_apply_eq (polynomialAlgEquivAdjoinNonInteger k v)).mpr rfl

instance : Infinite k[π] :=
  Transcendental.infinite (x := (⟨π, Algebra.self_mem_adjoin_singleton _ _⟩ : k[π]))
    ((transcendental_algebraMap_iff Subtype.val_injective).mp (transcendental_nonInteger k v))

end AbsoluteValue

section FunctionField

open coeffRing IsDedekindDomain.HeightOneSpectrum

variable [Algebra k⟮X⟯ F] [FunctionField k F] [IsScalarTower k k⟮X⟯ F] [v.IsTrivialOn k]

instance : FiniteDimensional k⟮algebraMap _ F π⟯ F :=
  FunctionField.finiteDimensional_of_adjoin_transcendental
    (transcendental_algebraMap_nonInteger _ _)

instance : Algebra.IsAlgebraic k[π] F :=
  have := IsLocalization.isAlgebraic k⟮algebraMap _ F π⟯ (nonZeroDivisors k[π])
  Algebra.IsAlgebraic.trans k[π] k⟮algebraMap _ F π⟯ F

instance : IsFractionRing (integralClosure k[π] F) F :=
  integralClosure.isFractionRing_of_algebraic (by simp)

instance : Algebra k[π] (integralClosure k[π] F) := Subalgebra.algebra _

instance : Module k[π] (integralClosure k[π] F) := Algebra.toModule

variable
  [Module.Finite k[coeffRing.nonInteger k v] (integralClosure (k[coeffRing.nonInteger k v]) F)]

instance isDedekindDomain_integralClosure :
    IsDedekindDomain (integralClosure k[π] F) :=
  integralClosure.isDedekindDomain_of_finite k[π] k⟮algebraMap _ F π⟯ F

/-- The image of `k` in `F` lies in the valuation subring of every height-one prime of the
integral closure (its elements are integral, hence of valuation `≤ 1`). -/
instance (p : IsDedekindDomain.HeightOneSpectrum (integralClosure k[π] F)) :
    IsTrivialOn k (p.valuation F) := by
  apply IsTrivialOn.of_le_one
  intro c
  rw [IsScalarTower.algebraMap_apply k (integralClosure k[π] F) F]
  exact valuation_le_one _ _

variable {Q : Place k F} (hQv : ¬ Q.valuation.IsEquiv v)

variable {v} in
/-- The height-one prime of `integralClosure k[π] F` corresponding to a place `Q` whose
valuation is not equivalent to `v`: the centre of `Q` in `integralClosure k[π] F`. -/
abbrev 𝔮 : IsDedekindDomain.HeightOneSpectrum (integralClosure k[π] F) :=
  Q.toValuationSubring.comapMaximalIdeal
    (fun r ↦ integralClosure_adjoinNonInteger_le_valuationSubring k hQv r.property)

variable {v} in
theorem localization_at_𝔮_eq_valuationSubring :
    valuationSubringAtPrime F (𝔮 k hQv) = Q.toValuationSubring := by
  rw [valuationSubringAtPrime_eq_valuationSubring]
  exact ValuationSubring.valuationSubring_valuation_comapMaximalIdeal _

/-- Places of `F` over `k` that differ from `R` correspond to the height-one primes of the
integral closure `integralClosure k[π] F`. -/
def placeEquivHeightOneSpectrum :
    {Q : Place k F // ¬ Q.valuation.IsEquiv v} ≃
      IsDedekindDomain.HeightOneSpectrum (integralClosure k[π] F) :=
  (Equiv.subtypeEquivRight fun _ ↦ not_isEquiv_iff_forall_mem_valuationSubring k).trans
    (Place.equivHeightOneSpectrum k)

/-- The integral closure `integralClosure k[π] F` and the coefficient ring `v.coeffRing k`
have the same underlying subring of `F`. -/
theorem coeffRing_toSubring_eq_integralClosure :
    (v.coeffRing k).toSubring = (integralClosure k[π] F).toSubring := by
  have heq : (⨅ v' : IsDedekindDomain.HeightOneSpectrum (integralClosure k[π] F),
        (Localization.subalgebra.ofField F _  v'.asIdeal.primeCompl_le_nonZeroDivisors).toSubring) =
      (⊥ : Subalgebra (integralClosure k[π] F) F).toSubring := by
    ext x
    simp [← IsDedekindDomain.HeightOneSpectrum.iInf_localization_eq_bot
      (integralClosure k[π] F) F]
  have : (⊥ : Subalgebra (integralClosure k[π] F) F) =
    (⊥ : Subalgebra (integralClosure k[π] F).toSubring F) := rfl
  rw [← Algebra.toSubring_bot _ ((integralClosure k[π] F).toSubring), ← this, ← heq,
    coeffRing_toSubring_eq_iInf]
  apply Equiv.iInf_congr (placeEquivHeightOneSpectrum k v) (fun ⟨Q, hQv⟩ ↦ ?_)
  rw [show (placeEquivHeightOneSpectrum k v) ⟨Q, hQv⟩ = 𝔮 k hQv from rfl,
    ← valuationSubringAtPrime_toSubring, localization_at_𝔮_eq_valuationSubring k hQv]

theorem coeffRing_eq_integralClosure :
    v.coeffRing k = (integralClosure k[π] F).restrictScalars k :=
  Subalgebra.toSubring_injective (coeffRing_toSubring_eq_integralClosure k v)

instance : IsIntegralClosure (v.coeffRing k) k[π] F := by
  change IsIntegralClosure (v.coeffRing k).toSubring k[π].toSubring F
  rw [coeffRing_toSubring_eq_integralClosure k v]
  apply integralClosure.isIntegralClosure

instance : Module.Finite k[π] (v.coeffRing k) :=
  let e : integralClosure k[π] F ≃+* v.coeffRing k :=
    RingEquiv.subringCongr (coeffRing_toSubring_eq_integralClosure k v).symm
  Module.Finite.equiv (AlgEquiv.ofCommutes (R := k[π]) e (fun _ ↦ rfl)).toLinearEquiv

instance instIsDedekindDomain : IsDedekindDomain (v.coeffRing k) :=
  IsDedekindDomain.of_finite k[π] k⟮algebraMap _ F π⟯ F (v.coeffRing k)

instance instIsFractionRing : IsFractionRing (v.coeffRing k) F :=
  IsIntegralClosure.isFractionRing_of_finite_extension
    k[π] k⟮algebraMap _ F π⟯ F (v.coeffRing k)

instance : Algebra.IsIntegral k[π] (v.coeffRing k) :=
  Algebra.isIntegral_def.mpr fun x ↦ IsIntegralClosure.isIntegral _ F x

instance : Algebra.IsAlgebraic k[π] (v.coeffRing k) :=
  Algebra.IsIntegral.isAlgebraic

instance : Nontrivial (IsDedekindDomain.HeightOneSpectrum (v.coeffRing k)) :=
  Algebra.IsIntegral.nontrivial_heightOneSpectrum k[π] (v.coeffRing k)

section ClassGroup

open Polynomial

variable [Finite k]

instance fintypeClassGroup : Fintype (ClassGroup (v.coeffRing k)) := by
  classical
  have : Module.IsTorsionFree k[π] (v.coeffRing k) :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr fun a b hab ↦ by
      replace hab := congr(algebraMap (v.coeffRing k) F $hab)
      exact FaithfulSMul.algebraMap_injective k[π] F
        (by simpa [← IsScalarTower.algebraMap_apply] using hab)
  /- Here since we have `Module.Finite k[π] (v.coeffRing k)` we can use
    `Module.free_of_finite_type_torsion_free'`-/
  have : Module.Free k[π] (v.coeffRing k) :=
    Module.free_of_finite_type_torsion_free'
  exact ClassGroup.fintypeOfAdmissibleOfAlgebraic
    (Module.Free.chooseBasis k[π] (v.coeffRing k)) (absoluteValueIsAdmissible k v)

end ClassGroup

end FunctionField

end Valuation.coeffRing

/- The results for the coefficient ring can be transported to any ring satisfying `IsCoeffRing`. -/
namespace Valuation.IsCoeffRing

open Algebra

variable [Algebra k⟮X⟯ F] [FunctionField k F] [IsScalarTower k k⟮X⟯ F] [IsTrivialOn k v]
  [Module.Finite k[coeffRing.nonInteger k v] ↥(integralClosure k[coeffRing.nonInteger k v] F)]
  (A : Type u) [CommRing A] [Algebra A F] [FaithfulSMul A F]

lemma isDedekindDomain [IsCoeffRing k v A] : IsDedekindDomain A :=
  IsDedekindDomain.of_ringEquiv (isCoeffRingEquivCoeffRing k v A)

lemma isDomain [IsCoeffRing k v A] : IsDomain A :=
  (IsCoeffRing.isDedekindDomain k v A).toIsDomain

theorem isFractionRing [IsCoeffRing k v A] : IsFractionRing A F := by
  rw [IsFractionRing.isFractionRing_iff_of_base_ringEquiv F (isCoeffRingEquivCoeffRing k v A)]
  convert! coeffRing.instIsFractionRing k v
  congr 1
  simp only [RingEquiv.toRingHom_eq_coe, Algebra.algebraMap_self]
  ext x
  obtain ⟨y, rfl⟩ := (isCoeffRingEquivCoeffRing k v A).surjective x
  simp only [RingHom.coe_comp, RingHom.coe_coe, Function.comp_apply, RingEquiv.symm_apply_apply]
  rw [isCoeffRingEquivCoeffRing_apply]
  aesop

open IsDedekindDomain in
theorem nontrivial_heightOneSpectrum [IsCoeffRing k v A] :
    Nontrivial (HeightOneSpectrum A) :=
  HeightOneSpectrum.RingEquiv.nontrivial_heightOneSpectrum (isCoeffRingEquivCoeffRing k v A)

section ClassNumber

variable [Finite k]

lemma finite_classGroup [IsCoeffRing k v A] :
    let := isDomain k v A
    Finite (ClassGroup A) :=
  let := isDomain k v A
  Finite.of_equiv _ (ClassGroup.mulEquiv (isCoeffRingEquivCoeffRing k v A)).symm.toEquiv

/-- The class number of a domain `A` is the cardinality of its class group. It is zero if `A`
is infinite -/
def _root_.classNumber (A : Type u) [CommRing A] [IsDomain A] : ℕ := Nat.card (ClassGroup A)

theorem classNumber_ne_zero [IsCoeffRing k v A] :
    let := isDomain k v A
    classNumber A ≠ 0 :=
  Nat.card_ne_zero.mpr ⟨instNonemptyOfInhabited, IsCoeffRing.finite_classGroup k v A⟩

end ClassNumber

end Valuation.IsCoeffRing

end
