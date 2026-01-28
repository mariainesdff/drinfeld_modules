import DrinfeldModules.Basic

set_option autoImplicit false -- DO NOT DELETE BEFORE PRing

universe u

noncomputable section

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
  obtain ⟨n, d, hn0, hd0, hndA⟩ := exists_nonzero_rank ϕ
  have hdn : d ∣ n := by -- Goss, Proposition 4.5.3.
    let q := p ^ k
    have hq : 1 < q := sorry -- Trivial
    let h := IsCoeffRing.classNumber Fq v A
    let charR := RingHom.ker (algebraMap A R)
    have charR_prime : charR.IsPrime  := by refine RingHom.ker_isPrime (algebraMap A R)
    obtain ⟨P, hP⟩ : ∃ (P : HeightOneSpectrum A), P.asIdeal ≠ charR := sorry -- X
    obtain ⟨a, ha⟩ : ∃ (a : A), P.asIdeal ^ h = Ideal.span {a} := sorry -- MI

    -- It might be easier to just use deg a.
    have hct1 : (Nat.card (torsion ϕ R (Ideal.span {a}))) ^ d.toNat =
      q ^ (n.toNat * (WithZero.log (v (algebraMap A F a))).toNat * (deg_v Fq v)) := sorry -- hard
    have : Module (A ⧸ P.asIdeal) ↥(ϕ.torsion R P.asIdeal) := sorry -- see example
    have hfin : Module.Finite (A ⧸ P.asIdeal) (torsion ϕ R P.asIdeal) := sorry -- X (hopefully not too bad)
    set e := Module.finrank (A ⧸ P.asIdeal) (torsion ϕ R P.asIdeal)
    have hct2 : (Nat.card (torsion ϕ R (Ideal.span {a}))) =
      q ^ (h*e * (deg_v Fq (P.valuation F))) := sorry -- very hard
    have hct2' : (Nat.card (torsion ϕ R (Ideal.span {a}))) ^ d.toNat =
      (q ^ (h*e * (deg_v Fq (P.valuation F)))) ^ d.toNat := sorry -- Trivial
    have heq : (v ((algebraMap A F) a)).log.toNat * deg_v Fq v =
       deg_v Fq (HeightOneSpectrum.valuation F P) * h := sorry -- MI (hopefully not too bad)
    rw [hct1] at hct2'
    rw [← pow_mul q] at hct2'
    rw [Nat.pow_right_inj hq] at hct2'
    rw [mul_assoc, heq] at hct2'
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
