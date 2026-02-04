import DrinfeldModules.Basic
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.Ideal.Quotient.Index
--import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Trace.Quotient --TODO: replace by the above.
import Mathlib.RingTheory.Noetherian.Defs

set_option autoImplicit false -- DO NOT DELETE BEFORE PRing

universe u

noncomputable section

section Mathlib

-- Copied from mathlib
lemma FaithfulSMul.trans (R S T : Type*) [Monoid S] [MulOneClass T]
    [SMul R S] [IsScalarTower R S S] [MulAction S T] [IsScalarTower S T T]
    [SMul R T] [IsScalarTower R T T] [IsScalarTower R S T] [FaithfulSMul R S]
    [FaithfulSMul S T] : FaithfulSMul R T := by
  simpa [faithfulSMul_iff_injective_smul_one, Function.comp_def] using
    ((faithfulSMul_iff_injective_smul_one S T).mp ‹_›).comp
      ((faithfulSMul_iff_injective_smul_one R S).mp ‹_›)

end Mathlib

open IsDedekindDomain Multiplicative Valuation WithZero

namespace DrinfeldModule

section Rank

variable {A R : Type u} {p k : ℕ} [CommRing A] [CommRing R] [Algebra A R] [RingFrobData R p k]
  [CharP R p] [Fact (Nat.Prime p)]
  {Fq : Type u} [Field Fq] [Fintype Fq] [h_card : Fact (Fintype.card Fq = p ^ k)] [Algebra Fq R]
  {F : Type u} [Field F] [Algebra Fq F] {v : Valuation F ℤᵐ⁰} [Algebra Fq A] [Algebra A F]
  [FaithfulSMul A F]

variable [DecidableEq (SkewPolynomial R)] [NoZeroDivisors R] [Nontrivial R] [IsDomain R]
  [IsCoeffRing.ExistsPole v ↥(coeffRing Fq v)] [Algebra.IsSeparable (↥(K_aux Fq v)) F]

variable [v.IsRankOneDiscrete] [Algebra (RatFunc Fq) F] [FunctionField Fq F]
    [IsScalarTower Fq (RatFunc Fq) F]

variable [IsCoeffRing Fq v A] (ϕ : DrinfeldModule A R p k Fq v)

-- TODO: figure out why it is so slow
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

lemma cor1 [IsDomain A] (a : A) :
  (v ((algebraMap A F) a)).log.toNat * deg_v Fq v = Module.finrank Fq (A ⧸ (Ideal.span {a})) := sorry

-- TODO: use Submodule.cardQuot to define degree?
lemma foo [IsDomain A] [IsDedekindDomain A] {P : Ideal A} [P.IsPrime] (hP : P ≠ ⊥) (n : ℕ) :
    Nat.card (A ⧸ P ^ n) = (Nat.card (A ⧸ P))^ n := by
  simp only [← Submodule.cardQuot_apply, cardQuot_pow_of_prime hP]

-- Copied from Mathlib (todo: update)
lemma _root_.Ideal.fg_of_isNoetherianRing {R : Type*} [Semiring R] [IsNoetherianRing R] (I : Ideal R) :
    I.FG :=
  IsNoetherian.noetherian _

lemma fin [IsDomain A] [IsDedekindDomain A] (P : HeightOneSpectrum A) :
    Finite (Localization.AtPrime P.asIdeal ⧸
       IsLocalRing.maximalIdeal (Localization.AtPrime P.asIdeal)) := by
  sorry

lemma cor2 [IsDomain A] [IsDedekindDomain A] {P : Ideal A} [P.IsMaximal] (hP : P ≠ ⊥) (n : ℕ) :
    Module.finrank Fq (A ⧸ P ^ n) = n * (Module.finrank Fq (A ⧸ P)) := by
  have := foo hP n
  have hfin0 : Finite (A ⧸ P) := by
    have := equivQuotMaximalIdealOfIsLocalization P (Localization.AtPrime P)
    have : Finite (Localization.AtPrime P ⧸ IsLocalRing.maximalIdeal (Localization.AtPrime P)) := by
      have P' : HeightOneSpectrum A := by
        apply HeightOneSpectrum.ofPrime (p := P)
        rw [propext (Ideal.prime_iff_isPrime hP)]
        infer_instance
      --TODO: unify variables with fin
      sorry
    exact Finite.of_equiv
      (Localization.AtPrime P ⧸ IsLocalRing.maximalIdeal (Localization.AtPrime P))
      (equivQuotMaximalIdealOfIsLocalization P (Localization.AtPrime P)).toEquiv.symm
  have hfin : Module.Finite Fq (A ⧸ P) := by
    rw [Module.finite_iff_finite] --(P.finiteQuotientOfFreeOfNeBot hP)
    exact hfin0
  have hfin' : Module.Finite Fq (A ⧸ P ^ n) := by
    rw [Module.finite_iff_finite]
    exact Ideal.finite_quotient_pow P.fg_of_isNoetherianRing n
  rw [Module.natCard_eq_pow_finrank (K := Fq),
    Module.natCard_eq_pow_finrank (K := Fq) (V := A⧸P), ← pow_mul, mul_comm _ n] at this
  rwa [Nat.pow_right_inj Finite.one_lt_card] at this


-- Goss, Proposition 4.5.3. This seems hard to formalize.
-- See also proof of Theorem 13.1 in Rosen
lemma exists_nat_rank' :
    ∃ (r : ℕ), 0 < r ∧
      ∀ (a : F), deg_tau_valuation ϕ a = v a ^ (r * deg_v Fq v) := by
  have : IsDomain A := IsCoeffRing.isDomain Fq v A
  have : IsDedekindDomain A := IsCoeffRing.isDedekindDomain Fq v A
  have : IsFractionRing A F := IsCoeffRing.isFractionRing Fq v --TODO: unify arguments and order
  have : Finite (ClassGroup A) := finite_classGroup Fq v A
  let M := AlgebraicClosure (FractionRing R)
  have : FaithfulSMul R M := FaithfulSMul.trans _ (FractionRing R) _
  have : CharP M p := charP_of_injective_algebraMap' (FractionRing R) p
  let : RingFrobData M p k := {}
  obtain ⟨n, d, hn0, hd0, hndA⟩ := exists_nonzero_rank ϕ
  have hdn : d ∣ n := by -- Goss, Proposition 4.5.3.
    set q := p ^ k with hqdef
    have hq : 1 < q := by simp [q, ← h_card.out, Fintype.one_lt_card]
    set h := IsCoeffRing.classNumber Fq v A with h_def
    let charR := RingHom.ker (algebraMap A R)
    have charR_prime : charR.IsPrime  := by refine RingHom.ker_isPrime (algebraMap A R)
    obtain ⟨P, hP⟩ : ∃ (P : HeightOneSpectrum A), P.asIdeal ≠ charR := by
      obtain ⟨x, y, hxy⟩ := IsCoeffRing.HeightOneSpectrum.Nontrivial Fq v A
      by_cases h : x.asIdeal = charR
      · use y; aesop (add norm IsDedekindDomain.HeightOneSpectrum.ext_iff)
      · use x
    obtain ⟨a, ha⟩ : ∃ (a : A), P.asIdeal ^ h = Ideal.span {a} := by
      simp_rw [← Ideal.submodule_span_eq, ← Submodule.isPrincipal_iff]
      exact ClassGroup.pow_card_isPrincipal P.asIdeal
    have hnCharP : a ∉ charR := by
      contrapose! hP
      have : P.asIdeal ^ h ≤ charR := by
        simp_all [Ideal.span_singleton_le_iff_mem]
      have : P.asIdeal ≤ charR := by
        intro x hx
        have : x ^ h ∈ charR := this (by simpa using Ideal.pow_mem_pow hx h)
        exact charR_prime.mem_of_pow_mem h this
      apply Ideal.IsMaximal.eq_of_le _ _ this
      · apply P.isMaximal
      · exact RingHom.ker_ne_top (algebraMap A R)
    have ha0 : a ≠ 0 := by aesop
    have haϕ0 : ϕ a ≠ 0 := by
      simp_all only [ne_eq, M, q, charR, h]
      apply Aesop.BuiltinRules.not_intro
      intro a_1
      have fwd : Function.Injective (α := A) (β := SkewPolynomial R) ⇑ϕ := injective ϕ
      simp_all only [RingHom.injective_iff_ker_eq_bot, RingHom.ker_eq_bot_iff_eq_zero, map_zero,
        Ideal.span_singleton_zero, not_true_eq_false]

    -- It might be easier to just use deg a.
    have hct1 : (Nat.card (torsion ϕ M (Ideal.span {a}))) ^ d.toNat =
        q ^ (n.toNat * (WithZero.log (v (algebraMap A F a))).toNat * (deg_v Fq v)) := by
      rw [DrinfeldModule.card_torsion_principal _ _ hnCharP]
      rw [← hqdef]
      ring_nf
      rw [pow_right_inj₀ (by exact Nat.pos_of_neZero q) (by exact Ne.symm (Nat.ne_of_lt hq))]
      have := congr(WithZero.log $(hndA (algebraMap A F a)))
      simp_all [deg_tau_valuation']
      have := congr(Int.toNat $this)
      rw [Int.toNat_mul (hd0.le) (by simp), mul_comm] at this
      simp at this
      rw [this]
      rw [Int.toNat_mul (mul_nonneg hn0.le (by simp))]
      · rw [Int.toNat_mul hn0.le (by simp)]
        simp
        grind
      · rw [le_log_iff_exp_le ?_]
        · simp
          -- need product formula
          sorry
        · simp_all

    have : Module (A ⧸ P.asIdeal) ↥(ϕ.torsion M P.asIdeal) :=
      Module.IsTorsionBySet.module (isTorsionBySet ϕ P.asIdeal)
    have hfin : Module.Finite (A ⧸ P.asIdeal) (torsion ϕ M P.asIdeal) := by
      have ⟨b, hb0, hbmem⟩ : ∃ b, b ≠ 0 ∧ b ∈ P.asIdeal := by
        suffices P.asIdeal ≠ ⊥ by
          contrapose! this
          rw [Submodule.eq_bot_iff P.asIdeal]
          grind
        exact P.ne_bot
      have hle : (torsion ϕ M P.asIdeal) ≤ (torsion ϕ M (Ideal.span {b})) := by
        sorry -- this is not so bad
      have : Finite (torsion ϕ M (Ideal.span {b})) := by
        sorry
      have : Finite (torsion ϕ M P.asIdeal) :=
        Finite.of_injective (AddSubgroup.inclusion hle) (AddSubgroup.inclusion_injective hle)
      exact Module.Finite.of_finite
    set e := Module.finrank (A ⧸ P.asIdeal) (torsion ϕ M P.asIdeal)
    have hct2 : (Nat.card (torsion ϕ M (Ideal.span {a}))) =
      q ^ (h*e * (deg_v Fq (P.valuation F))) := sorry -- very hard
    have hct2' : (Nat.card (torsion ϕ M (Ideal.span {a}))) ^ d.toNat =
      (q ^ (h*e * (deg_v Fq (P.valuation F)))) ^ d.toNat :=
        congrFun (congrArg HPow.hPow hct2) d.toNat
    have heq : (v ((algebraMap A F) a)).log.toNat * deg_v Fq v =
        deg_v Fq (HeightOneSpectrum.valuation F P) * h := by
      --simp? [deg_v, degree]
      sorry -- MI (hopefully not too bad)
    rw [hct2, ← pow_mul q, Nat.pow_right_inj hq] at hct1
    simp only [mul_assoc, heq] at hct1
    rw [mul_comm h, mul_comm _ d.toNat, mul_assoc, mul_assoc d.toNat, ← mul_assoc,
      mul_eq_mul_right_iff] at hct1
    have h0 : deg_v Fq (HeightOneSpectrum.valuation F P) * h ≠ 0 :=
      Nat.mul_ne_zero_iff.mpr ⟨ne_of_gt deg_v_pos, ne_of_gt Nat.card_pos⟩
    obtain hnd : e * d.toNat = n.toNat := by tauto
    rw [mul_comm, eq_comm] at hnd
    use e
    rwa [← Int.natCast_inj, Nat.cast_mul, ← Int.eq_natCast_toNat.mpr hn0.le,
      ← Int.eq_natCast_toNat.mpr hd0.le] at hnd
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
