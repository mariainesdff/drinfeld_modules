/-
Copyright (c) 2026 María Inés de Frutos-Fernández, Xavier Généreux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: María Inés de Frutos-Fernández, Xavier Généreux
-/
import DrinfeldModules.Basic
import DrinfeldModules.CoeffRing.ProductFormula
import DrinfeldModules.ForMathlib.RingTheory.ClassGroup
import DrinfeldModules.ForMathlib.RingTheory.DedekindDomain.HeightOneSpectrum
import DrinfeldModules.ForMathlib.TorsionLemmas

/-! # The rank of a Drinfeld module -/

universe u

noncomputable section

open IsDedekindDomain Multiplicative Valuation WithZero HeightOneSpectrum

namespace DrinfeldModule

section Rank

open Algebra RatFunc Valuation coeffRing

variable {A : Type u} {R : Type u} {p n : ℕ} [CommRing A] [CommRing R] [Algebra A R]
  [RingFrobData R p n] [CharP R p]
  [Fact (Nat.Prime p)] {Fq : Type u} [Field Fq] [hF : Finite Fq]
   [h_card : Fact (Nat.card Fq = p ^ n)] [Algebra Fq R]
  {F : Type u} [Field F] [Algebra Fq F] [Algebra Fq A] [Algebra A F]
   [FaithfulSMul A F] {v : Valuation F ℤᵐ⁰}
  [IsCoeffRing Fq v A] (ϕ : DrinfeldModule A R Fq v)

variable [Algebra Fq⟮X⟯ F] [FunctionField Fq F] [IsScalarTower Fq Fq⟮X⟯ F]
  [v.IsRankOneDiscrete] [DecidableEq (SkewPolynomial R)] [NoZeroDivisors R] [Nontrivial R]
  [v.Pole (coeffRing Fq v)] [Module.Finite Fq[pole Fq v] (integralClosure (Fq[pole Fq v]) F)]

/-- There exists a positive rational number `r` such that `ϕ.valuation = v ^ r * (v.degree Fq)`.
  This number `r` is known as the rank of
  Since taking rational powers of elements in `ℤᵐ⁰` is not possible, we implement this by
  showing that there exist two positive integers `n, d` such that
  `ϕ.valuation ^ d = v ^ (n * (v.degree Fq))`.

  [Goss, Lemma 4.5.1], [Rosen, Proposition 13.7].
-/
lemma exists_nonzero_rank :
    ∃ (n : ℤ) (d : ℤ), 0 < n ∧ 0 < d ∧
      ∀ (a : F), (ϕ.valuation a) ^ d = v a ^ (n * (v.degree Fq)) := by
  have : (0 : ℤ) < v.degree Fq := Int.natCast_pos.mpr (v.degree_pos Fq)
  obtain ⟨n, d, hn, hd, h⟩ := isEquiv_iff_of_withZeroMulInt.mp (v_isEquiv_valuation ϕ).symm
  exact ⟨n, d * (v.degree Fq), hn, by positivity, by simp [zpow_mul, h]⟩

lemma exists_nonzero_rank_normalized :
    ∃ (n : ℤ) (d : ℤ), 0 < n ∧ 0 < d ∧
      ∀ (a : F), (ϕ.valuation a) ^ d = v.normalized a ^ (n * (v.degree Fq)) := by
  have : (0 : ℤ) < v.degree Fq := Int.natCast_pos.mpr (v.degree_pos Fq)
  obtain ⟨n, d, hn, hd, h⟩ := isEquiv_iff_of_withZeroMulInt.mp
    ((v_isEquiv_valuation ϕ).symm.trans v.normalized_isEquiv)
  exact ⟨n, d * (v.degree Fq), hn, by positivity, by simp [zpow_mul, h]⟩

end Rank


section Rank

variable {A R : Type u} {p k : ℕ} [CommRing A] [CommRing R] [Algebra A R] [RingFrobData R p k]
  [CharP R p] [Fact (Nat.Prime p)]
  {Fq : Type u} [Field Fq] [Finite Fq] [h_card : Fact (Nat.card Fq = p ^ k)] [Algebra Fq R]
  {F : Type u} [Field F] [Algebra Fq F] {v : Valuation F ℤᵐ⁰} [Algebra A F]
  -- These should be deduced (from `Finite Fq` and `[IsCoeffRing Fq v A]`) - not assumed.
  [FaithfulSMul A F] [Algebra Fq A]

open Algebra RatFunc

variable [IsDomain R] [v.Pole (coeffRing Fq v)]

variable [Algebra Fq⟮X⟯ F] [FunctionField Fq F] [IsScalarTower Fq Fq⟮X⟯ F]

variable [IsCoeffRing Fq v A] (ϕ : DrinfeldModule A R Fq v)

open IntermediateField

section TorsionCount

variable {M : Type u} [Field M] [Algebra R M] [FaithfulSMul R M] [CharP M p] [RingFrobData M p k]
  [IsAlgClosed M]
  [Module.Finite Fq[coeffRing.pole Fq v] (integralClosure (Fq[coeffRing.pole Fq v]) F)]

lemma card_torsion_prime_pow [IsDedekindDomain A] (P : HeightOneSpectrum A) (m : ℕ) :
    Nat.card (torsion ϕ M (P.asIdeal ^ m)) = Nat.card (torsion ϕ M P.asIdeal) ^ m := by
  simp only [torsion, Submodule.card_torsionBySet_prime_pow_eq P m]

variable [IsScalarTower Fq A F] [Algebra (FractionRing R) M]
  [IsScalarTower R (FractionRing R) M]

lemma natDegree_apply_of_pow_eq_span [IsDedekindDomain A] [IsFractionRing A F]
    (P : HeightOneSpectrum A) {a : A}
    {m : ℕ} (hm : m ≠ 0) (ha : P.asIdeal ^ m = Ideal.span {a})
    (hker : a ∉ RingHom.ker (algebraMap A R)) :
    (ϕ a).natDegree =
      m * Module.finrank (A ⧸ P.asIdeal) (torsion ϕ M P.asIdeal) * (P.valuation F).degree Fq := by
  let : Field (A ⧸ P.asIdeal) := Ideal.Quotient.field P.asIdeal
  have hmem : a ∈ P.asIdeal := Ideal.pow_le_self hm (by simp [ha])
  have ha0 : a ≠ 0 := by contrapose! hker; simp [hker]
  have : Finite (torsion ϕ M P.asIdeal) := torsion_finite (M := M) P.asIdeal hmem ha0
  have hq : 1 < p ^ k := by simp [← h_card.out, Finite.one_lt_card]
  have hcount : (p ^ k) ^ (ϕ a).natDegree =
      (p ^ k) ^ (m * Module.finrank (A ⧸ P.asIdeal) (torsion ϕ M P.asIdeal)
        * (P.valuation F).degree Fq) := by
    rw [← card_torsion_principal (M := M) hker, ← ha, card_torsion_prime_pow ϕ P m,
      Module.natCard_eq_pow_finrank (K := A ⧸ P.asIdeal),
      natCard_quotient_eq_pow_degree (Fq := Fq) (F := F), h_card.out]
    ring
  exact (Nat.pow_right_inj hq).mp hcount

end TorsionCount

variable [IsScalarTower Fq A F] [DecidableEq (SkewPolynomial R)] [v.IsRankOneDiscrete]
variable [∀ x : F, Module.Finite Fq[x] (integralClosure Fq[x] F)] --TODO: dedup

instance : Module.Finite Fq[coeffRing.pole Fq v] (integralClosure Fq[coeffRing.pole Fq v] F) :=
  Module.Finite.integralClosure_adjoin _

-- Goss, Proposition 4.5.3. See also the proof of Theorem 13.1 in Rosen.
lemma exists_nat_rank' :
    ∃ (r : ℕ), 0 < r ∧
      ∀ (f : F), valuation ϕ f = v.normalized f ^ (r * v.degree Fq) := by
  have : IsDedekindDomain A := IsCoeffRing.isDedekindDomain Fq v A
  have : IsFractionRing A F := IsCoeffRing.isFractionRing Fq v A --TODO: unify arguments and order
  have : Nontrivial (HeightOneSpectrum A) := IsCoeffRing.nontrivial_heightOneSpectrum Fq v A
  let M := AlgebraicClosure (FractionRing R)
  have : FaithfulSMul R M := FaithfulSMul.trans _ (FractionRing R) _
  let : RingFrobData M p k := {}
  obtain ⟨n, d, hn0, hd0, hndA⟩ := exists_nonzero_rank_normalized ϕ
  set hA := classNumber A
  have hA0 : hA ≠ 0 := IsCoeffRing.classNumber_ne_zero Fq v A
  let charR := RingHom.ker (algebraMap A R)
  obtain ⟨P, hP⟩ := exists_asIdeal_ne charR
  obtain ⟨a, ha⟩ : ∃ (a : A), P.asIdeal ^ hA = Ideal.span {a} :=
    (ClassGroup.pow_card_isPrincipal P.asIdeal).principal
  have haker : a ∉ charR := fun hmem ↦ hP <|
    P.isMaximal.eq_of_le (RingHom.ker_ne_top _) <| (RingHom.ker_isPrime _).le_of_pow_le <|
      ha.le.trans ((Ideal.span_singleton_le_iff_mem _).mpr hmem)
  have ha0 : a ≠ 0 := fun h0 ↦ haker (h0 ▸ charR.zero_mem)
  have haϕ0 : ϕ a ≠ 0 := fun h0 ↦ ha0 (injective ϕ (by simp [h0]))
  have hamem : a ∈ P.asIdeal := Ideal.pow_le_self hA0 (by simp [ha])
  set e := Module.finrank (A ⧸ P.asIdeal) (torsion ϕ M P.asIdeal)
  have hdeg : (ϕ a).natDegree = hA * e * (P.valuation F).degree Fq :=
    natDegree_apply_of_pow_eq_span ϕ P hA0 ha haker
  have hrank : d * ((ϕ a).natDegree : ℤ) =
      n * (v.degree Fq : ℤ) * (v.normalized (algebraMap A F a)).log := by
    have hlog := congr(log $(hndA (algebraMap A F a)))
    simp_all
  have hnn : 0 ≤ (v.normalized (algebraMap A F a)).log :=
    le_log_of_exp_le (by simpa [exp_zero, Valuation.normalized_one_le_iff] using
      IsCoeffRing.one_le_valuation_algebraMap Fq (v := v) (by simp [ha0]))
  have heq : (v.normalized (algebraMap A F a)).log * (v.degree Fq : ℤ) =
      hA * ((P.valuation F).degree Fq : ℤ) := by
    have : (v.normalized (algebraMap A F a)).log.toNat * v.degree Fq =
        hA * (P.valuation F).degree Fq := by
      rw [IsCoeffRing.log_normalized_mul_degree_eq_finrank_quotient (v := v) (by simp [ha0]),
        ← ha, finrank_quotient_pow_eq_mul_degree (F := F)]
    zify at this
    rwa [Int.toNat_of_nonneg hnn] at this
  have hde : n = d * e := by
    have hcancel : (hA : ℤ) * (P.valuation F).degree Fq ≠ 0 := by
      simp [hA0, ((P.valuation F).degree_pos Fq).ne']
    refine mul_right_cancel₀ hcancel ?_
    calc n * ((hA : ℤ) * (P.valuation F).degree Fq)
        = n * v.degree Fq * (v.normalized (algebraMap A F a)).log := by rw [← heq]; ring
      _ = d * (ϕ a).natDegree := hrank.symm
      _ = d * e * (hA * (P.valuation F).degree Fq) := by rw [hdeg]; push_cast; ring
  have he0 : 0 < e := by grind
  simp only [hde, mul_comm d, mul_assoc, zpow_mul, zpow_natCast, ← pow_mul] at hndA
  refine ⟨e, he0, fun f ↦ ?_⟩
  specialize hndA f
  rwa [zpow_left_inj₀ (by simp) (by simp) (by grind)] at hndA

-- Goss, Proposition 4.5.3/ Theorem 13.1 in Rosen (textbook formulation)
-- TODO: think whether we should just use the version above everywhere.
lemma exists_nat_rank :
    ∃ (r : ℕ), 0 < r ∧
      ∀ (a : A), valuationIsCoeffRing ϕ a =
        v.normalized (algebraMap A F a) ^ (r * v.degree Fq) := by
  obtain ⟨r, hr, h⟩ := exists_nat_rank' ϕ
  exact ⟨r, hr, fun _ ↦ by rw [← h, valuation_apply_algebraMap]⟩

/-- The rank of a Drinfeld module `ϕ` is the positive natural number `r` such that, for all `a`
  in the coefficient ring `A`, `deg_τ (ϕₐ) = r * addv(a) * d_∞`, where `addv` denotes the additive
  valuation associated to `v`. -/
def rank : ℕ := (exists_nat_rank ϕ).choose

lemma rank_pos : 0 < rank ϕ := (exists_nat_rank ϕ).choose_spec.1

lemma valuation_eq_valuation_pow_rank (a : A) :
     valuationIsCoeffRing ϕ a = v.normalized (algebraMap A F a) ^ (rank ϕ * v.degree Fq) :=
  (exists_nat_rank ϕ).choose_spec.2 _

end Rank

end DrinfeldModule
