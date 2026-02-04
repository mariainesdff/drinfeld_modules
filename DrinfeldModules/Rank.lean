import DrinfeldModules.Basic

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
example (P I : Ideal A) : Module (A ⧸ P) (torsion ϕ R P) := by
  refine Module.IsTorsionBySet.module ?_
  exact instIsTorsionBySetSubtypeMemAddSubgroupTorsionCoeIdeal ϕ P

-- Goss, Proposition 4.5.3. This seems hard to formalize.
-- See also proof of Theorem 13.1 in Rosen
lemma exists_nat_rank' :
    ∃ (r : ℕ), 0 < r ∧
      ∀ (a : F), deg_tau_valuation ϕ a = v a ^ (r * deg_v Fq v) := by
  have : IsDomain A := IsCoeffRing.isDomain Fq v A
  have : IsDedekindDomain A := IsCoeffRing.isDedekindDomain Fq v A
  have : IsFractionRing A F := IsCoeffRing.isFractionRing Fq v --TODO: unify arguments and order
  let M := AlgebraicClosure (FractionRing R)
  have : FaithfulSMul R M := FaithfulSMul.trans _ (FractionRing R) _
  have : CharP M p := charP_of_injective_algebraMap' (FractionRing R) p
  let : RingFrobData M p k := {}
  obtain ⟨n, d, hn0, hd0, hndA⟩ := exists_nonzero_rank ϕ
  have hdn : d ∣ n := by -- Goss, Proposition 4.5.3.
    set q := p ^ k with hq
    have hq1 : 1 < q := by rw [← h_card.out]; exact Fintype.one_lt_card
    let h := IsCoeffRing.classNumber Fq v A
    let charR := RingHom.ker (algebraMap A R)
    have charR_prime : charR.IsPrime  := by refine RingHom.ker_isPrime (algebraMap A R)
    obtain ⟨P, hP⟩ : ∃ (P : HeightOneSpectrum A), P.asIdeal ≠ charR := by
      obtain ⟨x, y, hxy⟩ := IsCoeffRing.HeightOneSpectrum.Nontrivial Fq v A
      by_cases h : x.asIdeal = charR
      · use y; aesop (add norm IsDedekindDomain.HeightOneSpectrum.ext_iff)
      · use x
    obtain ⟨a, ha⟩ : ∃ (a : A), P.asIdeal ^ h = Ideal.span {a} := sorry -- MI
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
      rw [← hq]
      ring_nf
      rw [pow_right_inj₀ (by exact Nat.pos_of_neZero q) (by exact Ne.symm (Nat.ne_of_lt hq1))]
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

    have : Module (A ⧸ P.asIdeal) ↥(ϕ.torsion M P.asIdeal) := sorry -- see example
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
       deg_v Fq (HeightOneSpectrum.valuation F P) * h := sorry -- MI (hopefully not too bad)
    rw [hct1] at hct2'
    rw [← pow_mul q] at hct2'
    rw [Nat.pow_right_inj hq1] at hct2'
    rw [mul_assoc, heq] at hct2'
    use e
    sorry -- Easy
  obtain ⟨r, rfl⟩ := hdn
  have hr : 0 < r := Int.pos_of_mul_pos_right hn0 hd0
  use r.toNat, by simp [hr]
  simp_rw [mul_assoc, mul_comm d,  zpow_mul] at hndA
  intro a
  apply StrictMonoOn.injOn (zpow_left_strictMonoOn₀ hd0) (by simp) (by simp)
  convert hndA a
  rw [← zpow_mul, ← zpow_natCast]
  simp [le_of_lt hr]

 /-  <;> aesop
  simp only [hndA, ← zpow_natCast, Nat.cast_mul, Int.ofNat_toNat]
  rw [max_eq_left_of_lt hn0]
  exact fun a ↦ rfl -/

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
