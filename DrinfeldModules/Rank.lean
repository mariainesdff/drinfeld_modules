import DrinfeldModules.Basic
import DrinfeldModules.CoeffRing.ProductFormula
import DrinfeldModules.ForMathlib.RingTheory.Algebraic.Basic
import DrinfeldModules.ForMathlib.RingTheory.ClassGroup
import DrinfeldModules.ForMathlib.TorsionLemmas

universe u

noncomputable section

open IsDedekindDomain Multiplicative Valuation WithZero HeightOneSpectrum

namespace DrinfeldModule

section Rank

variable {A R : Type u} {p k : ℕ} [CommRing A] [CommRing R] [Algebra A R] [RingFrobData R p k]
  [CharP R p] [Fact (Nat.Prime p)]
  {Fq : Type u} [Field Fq] [Finite Fq] [h_card : Fact (Nat.card Fq = p ^ k)] [Algebra Fq R]
  {F : Type u} [Field F] [Algebra Fq F] {v : Valuation F ℤᵐ⁰} [Algebra A F]
  -- These should be deduced (from `Finite Fq` and `[IsCoeffRing Fq v A]`) - not assumed.
  [FaithfulSMul A F] [Algebra Fq A] [IsScalarTower Fq A F]

open Algebra

variable [DecidableEq (SkewPolynomial R)] [NoZeroDivisors R] [IsDomain R]
  [v.ExistsPole (coeffRing Fq v)]
  [h : ∀ x : F, Module.Finite Fq[x] (integralClosure Fq[x] F)]

variable [Algebra (RatFunc Fq) F] [FunctionField Fq F]
    [IsScalarTower Fq (RatFunc Fq) F]

variable [IsCoeffRing Fq v A] (ϕ : DrinfeldModule A R p k Fq v)

example (P : Ideal A) : Module (A ⧸ P) (torsion ϕ R P) :=
  Module.IsTorsionBySet.module (isTorsionBySet ϕ P)

variable [v.IsRankOneDiscrete]
open IntermediateField

-- TODO: Clean up
-- Goss, Proposition 4.5.3. This seems hard to formalize.
-- See also proof of Theorem 13.1 in Rosen
lemma exists_nat_rank' :
    ∃ (r : ℕ), 0 < r ∧
      ∀ (f : F), deg_tau_valuation ϕ f = v.normalized f ^ (r * v.degree Fq) := by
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
    have hq : 1 < q := by simp [q, ← h_card.out, Finite.one_lt_card]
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
    have hct1 : (Nat.card (torsion ϕ M (Ideal.span {a}))) ^ d.toNat =
        q ^ (n.toNat * (WithZero.log (v.normalized (algebraMap A F a))).toNat * (v.degree Fq)) := by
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
          apply IsCoeffRing.one_le_valuation_algebraMap (Fq := Fq)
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
        q ^ (h*e * ((P.valuation F).degree Fq)) := by
      -- bridge to `ϕ.asModule M`, split `P ^ h`-torsion via `DivisibleBy`, bridge back
      rw [card_torsion_eq_card_torsionBySet, ← ha,
        Submodule.card_torsionBySet_prime_pow_eq P h,
        ← card_torsion_eq_card_torsionBySet]
      -- count the `P`-torsion as an `e`-dimensional space over the residue field `A ⧸ P`
      have hcard : Nat.card (torsion ϕ M P.asIdeal) = Nat.card (A ⧸ P.asIdeal) ^ e :=
        Module.natCard_eq_pow_finrank
      have hcardAP : Nat.card (A ⧸ P.asIdeal) = q ^ (P.valuation F).degree Fq := by
        rw [Module.natCard_eq_pow_finrank (K := Fq), finrank_quotient_eq_degree (F := F),
          h_card.out]
      rw [hcard, hcardAP, ← pow_mul, ← pow_mul]
      ring
    have heq : (v.normalized ((algebraMap A F) a)).log.toNat * v.degree Fq =
        h * (P.valuation F).degree Fq := by
      rw [IsCoeffRing.log_normalized_mul_degree_eq_finrank_quotient (v := v) a, ← ha,
        finrank_quotient_pow P.ne_bot, finrank_quotient_eq_degree (F := F)]
    rw [hct2, ← pow_mul q, Nat.pow_right_inj hq] at hct1
    simp only [mul_assoc, heq] at hct1
    replace hct1 : h * (valuation F P).degree Fq * (e * d.toNat)
        = h * (valuation F P).degree Fq * n.toNat := by
      linear_combination hct1
    have h0 : h * (HeightOneSpectrum.valuation F P).degree Fq ≠ 0 :=
      Nat.mul_ne_zero_iff.mpr
        ⟨ne_of_gt Nat.card_pos, ne_of_gt ((HeightOneSpectrum.valuation F P).degree_pos Fq)⟩
    obtain hnd : e * d.toNat = n.toNat := by rwa [mul_right_inj' h0] at hct1
    use e
    grind
  obtain ⟨r, rfl⟩ := hdn
  have hr : 0 < r := Int.pos_of_mul_pos_right hn0 hd0
  use r.toNat, by simp [hr]
  simp_rw [mul_assoc, mul_comm d,  zpow_mul] at hndA
  intro f
  apply StrictMonoOn.injOn (zpow_left_strictMonoOn₀ hd0) (by simp) (by simp)
  simp [hndA f, ← zpow_mul, ← zpow_natCast, le_of_lt hr]

-- Goss, Proposition 4.5.3/ Theorem 13.1 in Rosen (textbook formulation)
-- TODO: think whether we should just use the version above everywhere.
lemma exists_nat_rank :
    ∃ (r : ℕ), 0 < r ∧
      ∀ (a : A), deg_tau_valuation' ϕ a = v.normalized (algebraMap A F a) ^ (r * v.degree Fq) := by
  obtain ⟨r, hr, h⟩ := exists_nat_rank' ϕ
  exact ⟨r, hr, fun _ ↦ by rw [← h, deg_tau_valuation_apply_algebraMap]⟩

/-- The rank of a Drinfeld module `ϕ` is the positive natural number `r` such that, for all `a`
  in the coefficient ring `A`, `deg_τ (ϕₐ) = r * addv(a) * d_∞`, where `addv` denotes the additive
  valuation associated to `v`. -/
def rank : ℕ := (exists_nat_rank ϕ).choose

lemma rank_pos : 0 < rank ϕ := (exists_nat_rank ϕ).choose_spec.1

lemma deg_tau_valuation_eq_valuation_pow_rank :
    ∀ (a : A), deg_tau_valuation' ϕ a = v.normalized (algebraMap A F a) ^ (rank ϕ * v.degree Fq) :=
  (exists_nat_rank ϕ).choose_spec.2

end Rank

end DrinfeldModule
