import DrinfeldModules.Basic
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.Ideal.Quotient.Index
--import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Trace.Quotient --TODO: replace by the above.
import Mathlib.RingTheory.Noetherian.Defs
import DrinfeldModules.ForMathlib.RingTheory.Algebraic.Basic
import DrinfeldModules.ForMathlib.RingTheory.DedekindDomain.Factorization
import DrinfeldModules.ForMathlib.NumberTheory.FunctionField.ProductFormula
import DrinfeldModules.ForMathlib.NumberTheory.FunctionField.ProductFormulaNorm
import DrinfeldModules.ForMathlib.TorsionLemmas

/-
TODO : Show `DivisibleBy (ϕ.asModule M) A` -/

universe u

noncomputable section

open IsDedekindDomain Multiplicative Valuation WithZero HeightOneSpectrum

section FinrankQuotient

variable {A Fq : Type u} [CommRing A] [Field Fq] [Algebra Fq A] [IsDedekindDomain A]

-- TODO: use Submodule.cardQuot to define degree?
/-- `Nat.card` version of `cardQuot_pow_of_prime`. -/
lemma natCard_quotient_pow_of_prime {P : Ideal A} [P.IsPrime] (hP : P ≠ ⊥) (n : ℕ) :
    Nat.card (A ⧸ P ^ n) = (Nat.card (A ⧸ P)) ^ n := by
  simp only [← Submodule.cardQuot_apply, cardQuot_pow_of_prime hP]

lemma finrank_quotient_pow [Finite Fq] {P : Ideal A} [P.IsMaximal] (hP : P ≠ ⊥) [Finite (A ⧸ P)]
    (n : ℕ) :
    Module.finrank Fq (A ⧸ P ^ n) = n * (Module.finrank Fq (A ⧸ P)) := by
  have := natCard_quotient_pow_of_prime hP n
  have hfin' : Module.Finite Fq (A ⧸ P ^ n) :=
    Module.finite_iff_finite.mpr <|
      Ideal.finite_quotient_pow P.fg_of_isNoetherianRing _
  rwa [← Nat.pow_right_inj (Finite.one_lt_card (α := Fq)), ← Module.natCard_eq_pow_finrank,
    pow_mul', ← Module.natCard_eq_pow_finrank]

-- TODO : Generalize to `[Module.Finite Fq (A ⧸ P.asIdeal)]`? (I think it's a fair amount of work)
-- This would simplify all juggling between `Module.Finite` and `Finite` in the file.
lemma finrank_quotient_eq_sum_factors [Finite Fq]
    (hfin : ∀ P : HeightOneSpectrum A, Finite (A ⧸ P.asIdeal)) {I : Ideal A} (hI : I ≠ 0) :
    Module.finrank Fq (A ⧸ I) =
      ∑ P ∈ (Ideal.finite_factors hI).toFinset,
        (Associates.mk P.asIdeal).count (Associates.mk I).factors
          * Module.finrank Fq (A ⧸ P.asIdeal) := by
  classical
  set S := (Ideal.finite_factors hI).toFinset with hS
  have e : (A ⧸ I) ≃ₗ[Fq] (∀ P : S, A ⧸ (P : HeightOneSpectrum A).maxPowDividing I) :=
    (AlgEquiv.ofRingEquiv (R := Fq) (f := quotientEquivPiMaxPowDividing hI)
      (fun _ ↦ rfl)).toLinearEquiv
  have hfinP (P : S) : Module.Finite Fq (A ⧸ (P : HeightOneSpectrum A).maxPowDividing I) :=
    Module.finite_iff_finite.mpr <|
      Ideal.finite_quotient_pow P.1.asIdeal.fg_of_isNoetherianRing _
  rw [e.finrank_eq, Module.finrank_pi_fintype Fq, ← Finset.sum_coe_sort S]
  refine Finset.sum_congr rfl fun ⟨P, _⟩ _ => finrank_quotient_pow P.ne_bot _

end FinrankQuotient

section FinrankQuotientDegV

open DrinfeldModule

open IsDedekindDomain.HeightOneSpectrum FunctionField

variable {A Fq F : Type u} [CommRing A] [IsDedekindDomain A] [Field Fq] [Field F]
  [Algebra Fq F] [Algebra A F] [IsFractionRing A F]

attribute [local instance] instAlgebraValuationSubring instIsScalarTowerValuationSubring
  isLocalization_valuationSubring

lemma finrank_quotient_eq_deg_v [Algebra Fq A] [IsScalarTower Fq A F] [Fintype Fq]
    (P : HeightOneSpectrum A) :
    Module.finrank Fq (A ⧸ P.asIdeal) = deg_v Fq (P.valuation F) := by
  let w : Place Fq F := P.toPlace Fq
  have : IsScalarTower Fq A w.toValuationSubring :=
    IsScalarTower.of_algebraMap_eq fun y => by
      apply FaithfulSMul.algebraMap_injective w.toValuationSubring F
      simp only [← IsScalarTower.algebraMap_apply]
  -- TODO : Golf when #39287 is available.
  let := IsLocalization.AtPrime.equivQuotMaximalIdealPow P.asIdeal w 1
  rw [pow_one, pow_one] at this
  exact (this.restrictScalars Fq).toLinearEquiv.finrank_eq

-- The residue-field finiteness below comes from `F` being a function field over `Fq`.
variable [Algebra (RatFunc Fq) F] [FunctionField Fq F] [IsScalarTower Fq (RatFunc Fq) F]

include Fq F in
lemma finite_quotient_heightOne [Finite Fq] (P : HeightOneSpectrum A) :
    Finite (A ⧸ P.asIdeal) := by
  let w : Place Fq F := P.toPlace Fq
  have : Finite (w ⧸ IsLocalRing.maximalIdeal w) := by
    have h : Finite (IsLocalRing.ResidueField w.toValuationSubring) :=
      (Module.finite_iff_finite (R := Fq)).mp (residueField_finite w)
    exact h
  exact .of_equiv _ (IsLocalization.AtPrime.equivQuotMaximalIdeal P.asIdeal w).toEquiv.symm

lemma finrank_quotient_eq_sum_deg_v [Algebra Fq A] [IsScalarTower Fq A F] [Fintype Fq]
    {I : Ideal A} (hI : I ≠ 0) :
    Module.finrank Fq (A ⧸ I) =
      ∑ P ∈ (Ideal.finite_factors hI).toFinset,
        (Associates.mk P.asIdeal).count (Associates.mk I).factors * deg_v Fq (P.valuation F) := by
  rw [finrank_quotient_eq_sum_factors (Fq := Fq)
    (fun P : HeightOneSpectrum A => finite_quotient_heightOne (Fq := Fq) (F := F) P) hI]
  exact Finset.sum_congr rfl fun P _ => by rw [finrank_quotient_eq_deg_v (F := F) P]

end FinrankQuotientDegV

section CoeffRing

open DrinfeldModule IntermediateField

variable {A Fq F : Type u} [CommRing A] [Field Fq] [Field F] [Algebra Fq F]
  {v : Valuation F ℤᵐ⁰} [Algebra A F] [FaithfulSMul A F] [IsCoeffRing Fq v A]

-- TODO: Move to `CoeffRing`
lemma eq_ofValuation_of_one_lt_valuation [v.IsRankOneDiscrete] [Finite Fq] {P : Place Fq F}
    (a : A) (hP : 1 < P.valuation (algebraMap A F a)) : P = Place.ofValuation Fq v := by
  apply Place.eq_ofValuation_of_isEquiv (v := v)
  by_contra hne
  exact absurd ((P.valuation_le_one_iff _).mpr (IsCoeffRing.reg a P hne)) (not_le.mpr hP)

variable [Algebra (RatFunc Fq) F] [FunctionField Fq F]
    [IsScalarTower Fq (RatFunc Fq) F]

section Poles

variable [v.IsRankOneDiscrete] [Finite Fq] (a : A)
  [hta : Fact (Transcendental Fq (algebraMap A F a))]
  [Algebra.IsSeparable Fq⟮(algebraMap A F a)⟯ F]

theorem poles_eq_singleton
    (ha : 1 < v (algebraMap A F a)) :
    Place.poles Fq (algebraMap A F a) = {Place.ofValuation Fq v} := by
  ext P
  rw [Finset.mem_singleton, Place.mem_poles_iff]
  refine ⟨eq_ofValuation_of_one_lt_valuation a, ?_⟩
  rintro rfl
  exact (Place.one_lt_valuation_ofValuation_iff _).mpr ha

-- Technically only ` = 1` is needed but this is easier to work with.
lemma poles_eq_empty_of_valuation_le_one (h : v (algebraMap A F a) ≤ 1) :
    Place.poles Fq (algebraMap A F a) = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro w hw
  rw [Place.mem_poles_iff, eq_ofValuation_of_one_lt_valuation (v := v) a hw,
    Place.one_lt_valuation_ofValuation_iff _] at hw
  grind

open Place in
variable (Fq) in
include Fq in
lemma one_le_valuation_algebraMap : 1 ≤ v (algebraMap A F a) := by
  by_contra! hlt
  have h := FunctionField.sum_zeros_add_sum_poles_eq_zero Fq (algebraMap A F a) hta.out.ne_zero
  rw [poles_eq_empty_of_valuation_le_one (v := v) a hlt.le, Finset.sum_empty, add_zero] at h
  have hzero : Place.ofValuation Fq v ∈ Place.zeros Fq (algebraMap A F a) := by
    simpa [mem_zeros_iff] using (v.isEquiv_valuation_valuationSubring).lt_one_iff_lt_one.mp hlt
  have hneg : ∀ w ∈ Place.zeros Fq (algebraMap A F a),
      w.degree • log (w.valuation.normalized (algebraMap A F a)) < 0 := by
    intro w hw
    have hlt : w.valuation.normalized (algebraMap A F a) < 1 := by grind
    have hne : w.valuation.normalized (algebraMap A F a) ≠ 0 :=
      w.valuation.normalized.ne_zero_iff.mpr hta.out.ne_zero
    exact mul_neg_of_pos_of_neg (by grind [w.degree_pos])
      (by simpa using (log_lt_log hne one_ne_zero).mpr hlt)
  suffices ∑ w ∈ Place.zeros Fq ((algebraMap A F) a),
    w.degree • (w.valuation.normalized ((algebraMap A F) a)).log < 0 by grind
  exact Finset.sum_neg hneg (by use (Place.ofValuation Fq v))

lemma not_isEquiv_of_valuation_lt_one
    {P : Place Fq F} (hP : P.valuation (algebraMap A F a) < 1) :
    ¬ P.valuation.IsEquiv v := fun h ↦
  absurd (h.lt_one_iff_lt_one.mp hP)
    (not_lt.mpr (one_le_valuation_algebraMap Fq (v := v) a))

lemma sum_poles_eq [Fintype Fq] :
    ∑ w ∈ Place.poles Fq (algebraMap A F a),
        w.degree • log (w.valuation.normalized (algebraMap A F a)) =
      ((v.normalized (algebraMap A F a)).log.toNat * deg_v Fq v : ℤ) := by
  rcases (one_le_valuation_algebraMap Fq (v := v) a).eq_or_lt with heq | hlt
  · simp [poles_eq_empty_of_valuation_le_one (v := v) a heq.ge,
      v.normalized_eq_one_iff.mpr heq.symm]
  · rw [poles_eq_singleton a hlt, Finset.sum_singleton,
      ← v.isEquiv_valuation_valuationSubring.normalized_eq]
    have hlog : 0 ≤ (v.normalized (algebraMap A F a)).log :=
      le_log_of_exp_le (by grind [= exp_zero])
    simp [Int.toNat_of_nonneg hlog]; ring!

end Poles

variable [v.ExistsPole (coeffRing Fq v)]
  [Algebra.IsSeparable (Polynomial.fieldAdjoinPole Fq v) F]

/-! ### Specializing the product formula to a coefficient ring: the zeros -/

section Zeros

variable [v.IsRankOneDiscrete] [Finite Fq] [Algebra Fq A] [IsScalarTower Fq A F]

def placeEquivHeightOneSpectrum [IsDedekindDomain A] :
    {Q : Place Fq F // ¬ Q.valuation.IsEquiv v} ≃ HeightOneSpectrum A :=
  have : IsFractionRing A F := IsCoeffRing.isFractionRing Fq v A
  (Equiv.subtypeEquivRight fun Q ↦
    (IsCoeffRing.forall_mem_valuationSubring_iff Fq v A Q).symm).trans
    (Place.equivHeightOneSpectrum Fq)

def zerosEquivPrimes [IsDedekindDomain A] (a : A)
    [Fact (Transcendental Fq (algebraMap A F a))]
    [Algebra.IsSeparable Fq⟮(algebraMap A F a)⟯ F] :
    {w : Place Fq F // w ∈ Place.zeros Fq (algebraMap A F a)} ≃
      {P : HeightOneSpectrum A // a ∈ P.asIdeal} :=
  have : IsFractionRing A F := IsCoeffRing.isFractionRing Fq v A
  (Equiv.subtypeEquivRight fun w ↦
    ⟨fun hw ↦
      have hlt := (Place.mem_zeros_iff (k := Fq) (x := algebraMap A F a)).mp hw
      ⟨(IsCoeffRing.forall_mem_valuationSubring_iff Fq v A w).mpr
        (not_isEquiv_of_valuation_lt_one a hlt), hlt⟩,
    fun h ↦ (Place.mem_zeros_iff (k := Fq) (x := algebraMap A F a)).mpr h.2⟩).trans
    (Place.equivHeightOneSpectrumLtOne Fq a)

@[simp]
lemma zerosEquivPrimes_symm_apply_coe [IsDedekindDomain A] (a : A)
    [Fact (Transcendental Fq (algebraMap A F a))]
    [Algebra.IsSeparable Fq⟮(algebraMap A F a)⟯ F]
    (P : HeightOneSpectrum A) (hP : a ∈ P.asIdeal) :
    have : IsFractionRing A F := IsCoeffRing.isFractionRing Fq v A
    (((zerosEquivPrimes (v := v) a).symm ⟨P, hP⟩ :
      {w : Place Fq F // w ∈ Place.zeros Fq (algebraMap A F a)}) : Place Fq F) =
      P.toPlace Fq := rfl

end Zeros

section DegreeIdentity

variable [v.IsRankOneDiscrete] [Fintype Fq] [Algebra Fq A] [IsScalarTower Fq A F] (a : A)
  [hta : Fact (Transcendental Fq (algebraMap A F a))]
  [Algebra.IsSeparable Fq⟮(algebraMap A F a)⟯ F]

set_option linter.unusedFintypeInType false in
include v in
/-- The zero side of the product formula: the zeros of `algebraMap A F a` contribute exactly
`-finrank Fq (A ⧸ (a))`, by `zerosEquivPrimes` and `finrank_quotient_eq_sum_deg_v`. -/
lemma sum_zeros_eq [IsDedekindDomain A] :
    ∑ w ∈ Place.zeros Fq (algebraMap A F a),
        w.degree • log (w.valuation.normalized (algebraMap A F a)) =
      -(Module.finrank Fq (A ⧸ Ideal.span {a}) : ℤ) := by
  classical
  have : IsFractionRing A F := IsCoeffRing.isFractionRing Fq v A
  have ha0 : a ≠ 0 := fun h ↦ hta.out.ne_zero (by simp [h])
  have hI : Ideal.span {a} ≠ (0 : Ideal A) := by
    simpa [Ne, Ideal.span_singleton_eq_bot] using ha0
  have hmemiff : ∀ P : HeightOneSpectrum A,
      P ∈ (Ideal.finite_factors hI).toFinset ↔ a ∈ P.asIdeal := fun P ↦ by
    rw [Set.Finite.mem_toFinset, Set.mem_setOf_eq, Ideal.dvd_span_singleton]
  rw [finrank_quotient_eq_sum_deg_v (F := F) hI, Nat.cast_sum,
    ← Finset.sum_neg_distrib, ← Finset.sum_attach ((Ideal.finite_factors hI).toFinset),
    ← Finset.sum_attach (Place.zeros Fq (algebraMap A F a))]
  refine (Fintype.sum_equiv ((Equiv.subtypeEquivRight hmemiff).trans
    ((zerosEquivPrimes (v := v) a).symm)) _ _ fun ⟨P, hP⟩ ↦ ?_).symm
  change -(((Associates.mk P.asIdeal).count (Associates.mk (Ideal.span {a})).factors *
      deg_v Fq (P.valuation F) : ℕ) : ℤ) =
    (P.toPlace Fq).degree •
      log ((P.toPlace Fq).valuation.normalized (algebraMap A F a))
  push_cast
  simp [valuation_of_algebraMap, intValuation_if_neg _ ha0]
  ring!

/-
Proof idea:
(v.normalized (algebraMap A F a)).log.toNat * deg_v Fq v
= ∑ zero (Product Formula)
= ∑ Primes (Correspondence)
= Module.finrank Fq (A ⧸ Ideal.span {a}) (CRT)

-/
lemma cor1 [IsDedekindDomain A] :
    (v.normalized (algebraMap A F a)).log.toNat * deg_v Fq v =
      Module.finrank Fq (A ⧸ Ideal.span {a}) := by
  have h := FunctionField.sum_zeros_add_sum_poles_eq_zero Fq (algebraMap A F a) hta.out.ne_zero
  rw [sum_zeros_eq (v := v) a, sum_poles_eq (v := v) a] at h
  omega

end DegreeIdentity

end CoeffRing

namespace DrinfeldModule

section Rank

set_option backward.isDefEq.respectTransparency false

variable {A R : Type u} {p k : ℕ} [CommRing A] [CommRing R] [Algebra A R] [RingFrobData R p k]
  [CharP R p] [Fact (Nat.Prime p)]
  {Fq : Type u} [Field Fq] [Fintype Fq] [h_card : Fact (Fintype.card Fq = p ^ k)] [Algebra Fq R]
  {F : Type u} [Field F] [Algebra Fq F] {v : Valuation F ℤᵐ⁰} [Algebra A F]
  -- These should be deduced (from `Finite Fq` and `[IsCoeffRing Fq v A]`) - not assumed.
  [FaithfulSMul A F] [Algebra Fq A] [IsScalarTower Fq A F]

variable [DecidableEq (SkewPolynomial R)] [NoZeroDivisors R] [IsDomain R]
  [v.ExistsPole (coeffRing Fq v)]
  [Algebra.IsSeparable (Polynomial.fieldAdjoinPole Fq v) F]

variable [Algebra (RatFunc Fq) F] [FunctionField Fq F]
    [IsScalarTower Fq (RatFunc Fq) F]

variable [IsCoeffRing Fq v A] (ϕ : DrinfeldModule A R p k Fq v)

-- TODO: figure out why it is so slow - X : This is not slow for me
example (P : Ideal A) : Module (A ⧸ P) (torsion ϕ R P) :=
  Module.IsTorsionBySet.module (isTorsionBySet ϕ P)

-- TODO: move
open ClassGroup in
lemma _root_.ClassGroup.pow_card_isPrincipal {R : Type*} [CommRing R] [IsDedekindDomain R]
    (I : Ideal R) : (I ^ Nat.card (ClassGroup R)).IsPrincipal  := by
  by_cases hI : I = 0
  · rw [hI, zero_pow_eq]
    split_ifs
    · simp [Ideal.one_eq_top, top_isPrincipal]
    · simp [bot_isPrincipal]
  · by_cases h : Nat.card (ClassGroup R) = 0
    · simp [h, top_isPrincipal]
    · have hI_pow : I ^ Nat.card (ClassGroup R) ∈ nonZeroDivisors (Ideal R) :=
        mem_nonZeroDivisors_iff_ne_zero.mpr ((pow_ne_zero_iff h).mpr hI)
      rw [← ClassGroup.mk0_eq_one_iff hI_pow]
      have : mk0 ⟨I ^ Nat.card (ClassGroup R), hI_pow⟩ =
        (mk0 ⟨I, mem_nonZeroDivisors_iff_ne_zero.mpr hI⟩)^ Nat.card (ClassGroup R) := by
        rw [← map_pow]
        congr
      rw [this, pow_card_eq_one']

variable [v.IsRankOneDiscrete]
open IntermediateField

-- TODO: Clean up
-- Goss, Proposition 4.5.3. This seems hard to formalize.
-- See also proof of Theorem 13.1 in Rosen
lemma exists_nat_rank' :
    ∃ (r : ℕ), 0 < r ∧
      ∀ (a : F), deg_tau_valuation ϕ a = v.normalized a ^ (r * deg_v Fq v) := by
  have : IsDomain A := IsCoeffRing.isDomain Fq v A
  have : IsDedekindDomain A := IsCoeffRing.isDedekindDomain Fq v A
  have : IsFractionRing A F := IsCoeffRing.isFractionRing Fq v A --TODO: unify arguments and order
  have : Finite (ClassGroup A) := finite_classGroup Fq v A
  let M := AlgebraicClosure (FractionRing R)
  have : FaithfulSMul R M := FaithfulSMul.trans _ (FractionRing R) _
  have : CharP M p := charP_of_injective_algebraMap' (FractionRing R) p
  let : RingFrobData M p k := {}
  obtain ⟨n, d, hn0, hd0, hndA⟩ := exists_nonzero_rank_normalized ϕ
  have hdn : d ∣ n := by -- Goss, Proposition 4.5.3.
    set q := p ^ k with hqdef
    have hq : 1 < q := by simp [q, ← h_card.out, Fintype.one_lt_card]
    set h := IsCoeffRing.classNumber Fq v A with h_def
    let charR := RingHom.ker (algebraMap A R)
    have charR_prime : charR.IsPrime  := by refine RingHom.ker_isPrime (algebraMap A R)
    obtain ⟨P, hP⟩ : ∃ (P : HeightOneSpectrum A), P.asIdeal ≠ charR := by
      obtain ⟨x, y, hxy⟩ := IsCoeffRing.nontrivial_heightOneSpectrum  Fq v A
      by_cases h : x.asIdeal = charR
      · use y; aesop (add norm IsDedekindDomain.HeightOneSpectrum.ext_iff)
      · use x
    have : P.asIdeal.IsMaximal := P.isMaximal
    let : Field (A ⧸ P.asIdeal) := Ideal.Quotient.field P.asIdeal
    have : Finite (A ⧸ P.asIdeal) := finite_quotient_heightOne (Fq := Fq) (F := F) P
    obtain ⟨a, ha⟩ : ∃ (a : A), P.asIdeal ^ h = Ideal.span {a} := by
      simp_rw [← Ideal.submodule_span_eq, ← Submodule.isPrincipal_iff]
      exact ClassGroup.pow_card_isPrincipal P.asIdeal
    have hnCharP : a ∉ charR := by
      contrapose! hP
      have : P.asIdeal ^ h ≤ charR := by
        simp_all
      have : P.asIdeal ≤ charR := by
        intro x hx
        have : x ^ h ∈ charR := this (by simpa using Ideal.pow_mem_pow hx h)
        exact charR_prime.mem_of_pow_mem h this
      exact Ideal.IsMaximal.eq_of_le P.isMaximal (RingHom.ker_ne_top (algebraMap A R)) this
    have ha0 : a ≠ 0 := by aesop
    have haϕ0 : ϕ a ≠ 0 := by
      simp_all only [ne_eq, M, q, charR, h]
      intro hϕ
      have := injective ϕ
      simp_all only [RingHom.injective_iff_ker_eq_bot, RingHom.ker_eq_bot_iff_eq_zero, map_zero,
        Ideal.span_singleton_zero, not_true_eq_false]
    have hamem : a ∈ P.asIdeal := by
      apply Ideal.pow_le_self (IsCoeffRing.classNumber_ne_zero Fq v A)
      rw [ha]
      exact Ideal.mem_span_singleton_self a
    -- `a` has a zero at `P`, so it is transcendental over the constants.
    have : Fact (Transcendental Fq ((algebraMap A F) a)) := by
      refine ⟨Valuation.transcendental_of_ne_one (v := P.valuation F) Fq _ ?_ (ne_of_lt ?_)⟩
      · simpa using ha0
      · rw [HeightOneSpectrum.valuation_lt_one_iff_dvd]
        exact Ideal.dvd_span_singleton.mpr hamem
    -- What should we do about this? (separating-element gap)
    have : Algebra.IsSeparable Fq⟮(algebraMap A F) a⟯ F := sorry
    -- It might be easier to just use deg a.
    have hct1 : (Nat.card (torsion ϕ M (Ideal.span {a}))) ^ d.toNat =
        q ^ (n.toNat * (WithZero.log (v.normalized (algebraMap A F a))).toNat * (deg_v Fq v)) := by
      rw [DrinfeldModule.card_torsion_principal _ _ hnCharP]
      rw [← hqdef]
      ring_nf
      rw [pow_right_inj₀ (by exact Nat.pos_of_neZero q) (by exact Ne.symm (Nat.ne_of_lt hq))]
      have := congr(WithZero.log $(hndA (algebraMap A F a)))
      simp_all only [ne_eq, deg_tau_valuation_apply_algebraMap, deg_tau_valuation', coe_mk,
        MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk, ↓reduceIte, ← exp_zsmul, Int.zsmul_eq_mul,
        log_exp, log_zpow]
      have := congr(Int.toNat $this)
      rw [Int.toNat_mul (hd0.le) (by simp), mul_comm] at this
      simp only [Int.toNat_natCast] at this
      rw [this]
      rw [Int.toNat_mul (mul_nonneg hn0.le (by simp))]
      · rw [Int.toNat_mul hn0.le (by simp)]
        simp
        grind
      · rw [le_log_iff_exp_le ?_]
        · simp only [exp_zero, Valuation.normalized_one_le_iff]
          apply one_le_valuation_algebraMap (Fq := Fq)
        · simp_all
    have : Module (A ⧸ P.asIdeal) ↥(ϕ.torsion M P.asIdeal) :=
      Module.IsTorsionBySet.module (isTorsionBySet ϕ P.asIdeal)
    have hfin : Module.Finite (A ⧸ P.asIdeal) (torsion ϕ M P.asIdeal) := by
      have hle : (torsion ϕ M P.asIdeal) ≤ (torsion ϕ M (Ideal.span {a})) :=
        torsion_le_torsion_principal ϕ P.asIdeal a hamem
      have : Finite (torsion ϕ M (Ideal.span {a})) :=
        torsion_principal_finite ϕ a hnCharP
      have : Finite (torsion ϕ M P.asIdeal) :=
        Finite.of_injective (AddSubgroup.inclusion hle) (AddSubgroup.inclusion_injective hle)
      exact Module.Finite.of_finite
    set e := Module.finrank (A ⧸ P.asIdeal) (torsion ϕ M P.asIdeal)
    have hct2 : (Nat.card (torsion ϕ M (Ideal.span {a}))) =
        q ^ (h*e * (deg_v Fq (P.valuation F))) := by
      -- bridge to `ϕ.asModule M`, split `P ^ h`-torsion via `DivisibleBy`, bridge back
      rw [card_torsion_eq_card_torsionBySet, ← ha,
        Submodule.card_torsionBySet_prime_pow_eq P h,
        ← card_torsion_eq_card_torsionBySet]
      -- count the `P`-torsion as an `e`-dimensional space over the residue field `A ⧸ P`
      have hcard : Nat.card (torsion ϕ M P.asIdeal) = Nat.card (A ⧸ P.asIdeal) ^ e :=
        Module.natCard_eq_pow_finrank
      have hcardAP : Nat.card (A ⧸ P.asIdeal) = q ^ deg_v Fq (P.valuation F) := by
        rw [Module.natCard_eq_pow_finrank (K := Fq), finrank_quotient_eq_deg_v (F := F),
          Nat.card_eq_fintype_card, h_card.out]
      rw [hcard, hcardAP, ← pow_mul, ← pow_mul]
      ring
    have hct2' : (Nat.card (torsion ϕ M (Ideal.span {a}))) ^ d.toNat =
      (q ^ (h*e * (deg_v Fq (P.valuation F)))) ^ d.toNat :=
        congrFun (congrArg _ hct2) d.toNat
    have heq : (v.normalized ((algebraMap A F) a)).log.toNat * deg_v Fq v =
        h * deg_v Fq (P.valuation F) := by
      rw [cor1 (v := v) a, ← ha, finrank_quotient_pow P.ne_bot,
        finrank_quotient_eq_deg_v (F := F)]
    rw [hct2, ← pow_mul q, Nat.pow_right_inj hq] at hct1
    simp only [mul_assoc, heq] at hct1
    replace hct1 : h * deg_v Fq (valuation F P) * (e * d.toNat)
        = h * deg_v Fq (valuation F P) * n.toNat := by
      linear_combination hct1
    have h0 : h * deg_v Fq (HeightOneSpectrum.valuation F P) ≠ 0 :=
      Nat.mul_ne_zero_iff.mpr ⟨ne_of_gt Nat.card_pos, ne_of_gt deg_v_pos⟩
    obtain hnd : e * d.toNat = n.toNat := by rwa [mul_right_inj' h0] at hct1
    use e
    grind
  obtain ⟨r, rfl⟩ := hdn
  have hr : 0 < r := Int.pos_of_mul_pos_right hn0 hd0
  use r.toNat, by simp [hr]
  simp_rw [mul_assoc, mul_comm d,  zpow_mul] at hndA
  intro a
  apply StrictMonoOn.injOn (zpow_left_strictMonoOn₀ hd0) (by simp) (by simp)
  simp [hndA a, ← zpow_mul, ← zpow_natCast, le_of_lt hr]

-- Goss, Proposition 4.5.3/ Theorem 13.1 in Rosen (textbook formulation)
-- TODO: think whether we should just use the version above everywhere.
lemma exists_nat_rank :
    ∃ (r : ℕ), 0 < r ∧
      ∀ (a : A), deg_tau_valuation' ϕ a = v.normalized (algebraMap A F a) ^ (r * deg_v Fq v) := by
  obtain ⟨r, hr, h⟩ := exists_nat_rank' ϕ
  exact ⟨r, hr, fun _ ↦ by rw [← h, deg_tau_valuation_apply_algebraMap]⟩

/-- The rank of a Drinfeld module `ϕ` is the positive natural number `r` such that, for all `a`
  in the coefficient ring `A`, `deg_τ (ϕₐ) = r * addv(a)`, where `addv` denotes the additive
  valuation associated to `v`. -/
def rank : ℕ := (exists_nat_rank ϕ).choose

lemma rank_pos : 0 < rank ϕ := (exists_nat_rank ϕ).choose_spec.1

lemma deg_tau_valuation_eq_valuation_pow_rank :
    ∀ (a : A), deg_tau_valuation' ϕ a = v.normalized (algebraMap A F a) ^ (rank ϕ * deg_v Fq v) :=
  (exists_nat_rank ϕ).choose_spec.2

end Rank

end DrinfeldModule
