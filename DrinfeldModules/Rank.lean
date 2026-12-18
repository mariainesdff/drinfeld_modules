/-
Copyright (c) 2026 María Inés de Frutos-Fernández, Xavier Généreux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: María Inés de Frutos-Fernández, Xavier Généreux
-/
import DrinfeldModules.Basic
import DrinfeldModules.CoeffRing.ProductFormula
import Mathlib.RingTheory.ClassGroup.Basic
import DrinfeldModules.ForMathlib.RingTheory.DedekindDomain.HeightOneSpectrum
import DrinfeldModules.ForMathlib.TorsionLemmas

/-! # The rank of a Drinfeld module

## Main definitions

* `DrinfeldModule.rank`: the rank of a Drinfeld module `ϕ` is the positive natural number `r` such
  that, for all `a` in the coefficient ring `A`, `deg_τ (ϕ a) = r * addv(a) * d_∞`, where `addv`
  denotes the normalized additive valuation associated to `v`.

## Main results

* `DrinfeldModule.exists_nat_rank` : the result proving the existence of the tank of a
  Drinfeld module, as a positive natural number.
* `DrinfeldModule.rank_pos`: the rank of a Drinfeld module is positive.

## References

* D. Goss (1998), *Basic Structures of Function Field Arithmetic*.
* M. Rosen (2002), *Number Theory in Function Fields*.

## Tags
Drinfeld module, rank.

## Declaration of AI use
In this file, Xavier Généreux used the following tool(s):
`Claude Opus 4.8 (agent)`, closely supervised: prototyped some proofs.
-/

universe u

noncomputable section

open Algebra IsDedekindDomain HeightOneSpectrum RatFunc Valuation coeffRing WithZero

namespace DrinfeldModule

section Rank

variable {p n : ℕ} [Fact (Nat.Prime p)]
  {Fq : Type*} [Field Fq] [hF : Finite Fq] [h_card : Fact (Nat.card Fq = p ^ n)]
  {F : Type u} [Field F] [Algebra Fq F] [Algebra Fq⟮X⟯ F] [FunctionField Fq F]
  [IsScalarTower Fq Fq⟮X⟯ F] {v : Valuation F ℤᵐ⁰} [v.NonInteger (coeffRing Fq v)]
  {A : Type u} [CommRing A] [Algebra Fq A] [Algebra A F] [FaithfulSMul A F] [IsCoeffRing Fq v A]
  {R : Type*} [CommRing R] [Algebra A R] [RingFrobData R p n] [CharP R p] [Algebra Fq R]
  (ϕ : DrinfeldModule Fq v A R)

section NoZeroDivisors

variable [v.IsRankOneDiscrete] [DecidableEq (SkewPolynomial R)] [NoZeroDivisors R] [Nontrivial R]
  [Module.Finite Fq[coeffRing.nonInteger Fq v] (integralClosure (Fq[coeffRing.nonInteger Fq v]) F)]

lemma exists_nonzero_rank :
    ∃ (n : ℤ) (d : ℤ), 0 < n ∧ 0 < d ∧
      ∀ (a : F), (ϕ.valuation a) ^ d = v a ^ (n * (v.degree Fq)) := by
  have : (0 : ℤ) < v.degree Fq := Int.natCast_pos.mpr (v.degree_pos Fq)
  obtain ⟨n, d, hn, hd, h⟩ := isEquiv_iff_of_withZeroMulInt.mp (v_isEquiv_valuation ϕ).symm
  exact ⟨n, d * (v.degree Fq), hn, by positivity, by simp [zpow_mul, h]⟩

/-- There exists a positive rational number `r`, known as the rank of `ϕ`, such that
  `ϕ.valuation = v.normalized ^ r * (v.degree Fq)`.
  Since taking rational powers of elements in `ℤᵐ⁰` is not possible, we implement this by
  showing that there exist two positive integers `n, d` such that
  `ϕ.valuation ^ d = v.normalized ^ (n * (v.degree Fq))`.
  [Goss, Lemma 4.5.1], [Rosen, Proposition 13.7].
  See also `DrinfeldModule.exists_nat_rank`, which shows that the rank is actually a positive
  natural number. -/
lemma exists_nonzero_rank_normalized :
    ∃ (n : ℤ) (d : ℤ), 0 < n ∧ 0 < d ∧
      ∀ (a : F), (ϕ.valuation a) ^ d = v.normalized a ^ (n * (v.degree Fq)) := by
  have : (0 : ℤ) < v.degree Fq := Int.natCast_pos.mpr (v.degree_pos Fq)
  obtain ⟨n, d, hn, hd, h⟩ := isEquiv_iff_of_withZeroMulInt.mp
    ((v_isEquiv_valuation ϕ).symm.trans v.normalized_isEquiv)
  exact ⟨n, d * (v.degree Fq), hn, by positivity, by simp [zpow_mul, h]⟩

end NoZeroDivisors

variable [IsDomain R]

section TorsionCount

variable
  [Module.Finite Fq[coeffRing.nonInteger Fq v] (integralClosure (Fq[coeffRing.nonInteger Fq v]) F)]
  {L : Type*} [Field L] [Algebra R L] [FaithfulSMul R L] [CharP L p] [RingFrobData L p n]
  [IsAlgClosed L]

lemma card_torsion_prime_pow [IsDedekindDomain A] (P : HeightOneSpectrum A) (m : ℕ) :
    Nat.card (ϕ.torsion L (P.asIdeal ^ m)) = Nat.card (ϕ.torsion L P.asIdeal) ^ m := by
  simp only [torsion, Submodule.card_torsionBySet_prime_pow_eq P m]

variable [IsScalarTower Fq A F] [Algebra (FractionRing R) L] [IsScalarTower R (FractionRing R) L]

/-- Given `a : A`, a nonzero `m : ℕ`, and a prime ideal `P` of `A` such that `P ^ m = (a)`, we
  prove that `deg_τ(a) = hA * finrank (A ⧸ P) (ϕ.torsion L P) * deg (P.valuation)`, by counting
  the number of elements of `ϕ.torsion L (a)` in two different ways. -/
lemma natDegree_apply_of_pow_eq_span [IsDedekindDomain A] [IsFractionRing A F]
    (P : HeightOneSpectrum A) {a : A} {m : ℕ} (hm : m ≠ 0) (ha : P.asIdeal ^ m = Ideal.span {a})
    (hker : a ∉ RingHom.ker (algebraMap A R)) :
    (ϕ a).natDegree =
      m * Module.finrank (A ⧸ P.asIdeal) (ϕ.torsion L P.asIdeal) * (P.valuation F).degree Fq := by
  let : Field (A ⧸ P.asIdeal) := Ideal.Quotient.field P.asIdeal
  have hmem : a ∈ P.asIdeal := Ideal.pow_le_self hm (by simp [ha])
  have ha0 : a ≠ 0 := by contrapose hker; simp [hker]
  have : Finite (ϕ.torsion L P.asIdeal) := torsion_finite P.ne_bot
  have hq : 1 < p ^ n := by simp [← h_card.out, Finite.one_lt_card]
  /- Since `L` is algebraically closed, `ϕ.torsion L (a)` has `(p ^ n) ^ deg_τ(ϕ a)` elements.
    On the other hand, `(a) = P ^ m`, so
    `# ϕ.torsion L (a) = ϕ.torsion L (P ^ m) = (ϕ.torsion L P) ^ m =
      (p ^ n) ^ (m * finrank (A/P) (ϕ.torsion L P)) * ((P.valuation F).degree Fq)`. -/
  have hcount : (p ^ n) ^ (ϕ a).natDegree =
      (p ^ n) ^ (m * Module.finrank (A ⧸ P.asIdeal) (ϕ.torsion L P.asIdeal) *
        (P.valuation F).degree Fq) := by
    rw [← card_torsion_principal (L := L) hker, ← ha, card_torsion_prime_pow ϕ P m,
      Module.natCard_eq_pow_finrank (K := A ⧸ P.asIdeal),
      natCard_quotient_eq_pow_degree (Fq := Fq) (F := F), h_card.out]
    ring
  exact (Nat.pow_right_inj hq).mp hcount

end TorsionCount

variable [IsScalarTower Fq A F] [DecidableEq (SkewPolynomial R)] [v.IsRankOneDiscrete]
  [∀ x : F, Module.Finite Fq[x] (integralClosure Fq[x] F)]

/-- There exists a positive natural number `r` such that
  `ϕ.valuation = v.normalized ^ r * (v.degree Fq)`.
  This number `r` is known as the rank of `ϕ`.
  [Goss, Proposition 4.5.3], [Rosen, Theorem 13.1]. -/
lemma exists_nat_rank :
    ∃ (r : ℕ), 0 < r ∧  ∀ (f : F), ϕ.valuation f = v.normalized f ^ (r * v.degree Fq) := by
  -- We set up instances and notation for the coefficient ring A.
  have : IsDedekindDomain A := IsCoeffRing.isDedekindDomain Fq v A
  have : IsFractionRing A F := IsCoeffRing.isFractionRing Fq v A
  have : Nontrivial (HeightOneSpectrum A) := IsCoeffRing.nontrivial_heightOneSpectrum Fq v A
  set hA := classNumber A
  have hA0 : hA ≠ 0 := IsCoeffRing.classNumber_ne_zero Fq v A
  -- Let `L` be the algebraic closure of `FractionRing R`, endowed with `RingFrobData L p n`.
  let L := AlgebraicClosure (FractionRing R)
  have : FaithfulSMul R L := FaithfulSMul.trans _ (FractionRing R) _
  let : RingFrobData L p n := {}
  /- Obtain positive integers `n, d` such that the desired equation holds for the (a priori)
    rational number `r = n/d`. -/
  obtain ⟨n, d, hn0, hd0, hndA⟩ := exists_nonzero_rank_normalized ϕ
  /- Pick a prime ideal `P` in `A` different than the characteristic of `R` (that is, the kernel
    of `algebraMap A R`). Since `A` has finite class number `hA`, `P^hA` is equal to the ideal
    `(a)` for some nonzero `a ∈ P`. -/
  let charR := RingHom.ker (algebraMap A R)
  obtain ⟨P, hP⟩ := exists_asIdeal_ne charR
  obtain ⟨a, ha⟩ : ∃ (a : A), P.asIdeal ^ hA = Ideal.span {a} :=
    (ClassGroup.isPrincipal_pow_card P.asIdeal).principal
  have haker : a ∉ charR := fun hmem ↦ hP <|
    P.isMaximal.eq_of_le (RingHom.ker_ne_top _) <| (RingHom.ker_isPrime _).le_of_pow_le <|
      ha.le.trans ((Ideal.span_singleton_le_iff_mem _).mpr hmem)
  have ha0 : a ≠ 0 := fun h0 ↦ haker (h0 ▸ charR.zero_mem)
  have haϕ0 : ϕ a ≠ 0 := fun h0 ↦ ha0 (injective ϕ (by simp [h0]))
  have hamem : a ∈ P.asIdeal := Ideal.pow_le_self hA0 (by simp [ha])
  /- Let `e` be the rank of `ϕ.torsion L P` as an `A/P`-module.
    We will show that we can take `r = e`. -/
  set e := Module.finrank (A ⧸ P.asIdeal) (ϕ.torsion L P.asIdeal)
  /- We prove that `deg_τ(a) = hA * e * deg (P.valuation)`, by counting the number of elements
    of ``ϕ.torsion L (a)` in two different ways (see `natDegree_apply_of_pow_eq_span`). -/
  have hdeg : (ϕ a).natDegree = hA * e * (P.valuation F).degree Fq :=
    natDegree_apply_of_pow_eq_span ϕ P hA0 ha haker
  /- By definition of `n, d`, we have that
    `deg_τ(ϕ a) = n/d * (v.degree Fq) * (v.normalized a).log`. -/
  have hrank : d * ((ϕ a).natDegree : ℤ) =
      n * (v.degree Fq : ℤ) * (v.normalized (algebraMap A F a)).log := by
    have hlog := congr(log $(hndA (algebraMap A F a)))
    simp_all
  have hnn : 0 ≤ (v.normalized (algebraMap A F a)).log :=
    le_log_of_exp_le (by simpa [exp_zero, Valuation.normalized_one_le_iff] using
      IsCoeffRing.one_le_valuation_algebraMap Fq (v := v) (by simp [ha0]))
  /- We show that
    `(v.normalized a).log * (v.degree Fq) =  hA * ((P.valuation F).degree Fq)`. -/
  have heq : (v.normalized (algebraMap A F a)).log * (v.degree Fq : ℤ) =
      hA * ((P.valuation F).degree Fq : ℤ) := by
    have : (v.normalized (algebraMap A F a)).log.toNat * v.degree Fq =
        hA * (P.valuation F).degree Fq := by
      rw [IsCoeffRing.log_normalized_mul_degree_eq_finrank_quotient ha0, ← ha,
        finrank_quotient_pow_eq_mul_degree (F := F)]
    zify at this
    rwa [Int.toNat_of_nonneg hnn] at this
  /- By combining `heq, hrank` and `hdeg`, we deduce that `e = n/d`. -/
  have hde : n = d * e := by
    have hcancel : (hA : ℤ) * (P.valuation F).degree Fq ≠ 0 := by
      simp [hA0, ((P.valuation F).degree_pos Fq).ne']
    refine mul_right_cancel₀ hcancel ?_
    calc n * ((hA : ℤ) * (P.valuation F).degree Fq)
        = n * v.degree Fq * (v.normalized (algebraMap A F a)).log := by rw [← heq]; ring
      _ = d * (ϕ a).natDegree := hrank.symm
      _ = d * e * (hA * (P.valuation F).degree Fq) := by rw [hdeg]; push_cast; ring
  have he0 : 0 < e := by
    clear heq hdeg
    -- Note: `grind` crashes without the clear
    grind
  simp only [hde, mul_comm d, mul_assoc, zpow_mul, zpow_natCast, ← pow_mul] at hndA
  /- `e : ℕ` is positive and, since `e = n/d`, it satisfies the desired equation. -/
  refine ⟨e, he0, fun f ↦ ?_⟩
  specialize hndA f
  rwa [zpow_left_inj₀ (by simp) (by simp) (by grind)] at hndA

/-- Variant of `DrinfeldModule.exists_nat_rank` where we only consider elements in the
  coefficient ring `A`. We include it here for completeness, since it is the usual textbook
  formulation used in the definition of the rank. -/
lemma exists_nat_rank' :
    ∃ (r : ℕ), 0 < r ∧
      ∀ (a : A), valuationIsCoeffRing ϕ a =
        v.normalized (algebraMap A F a) ^ (r * v.degree Fq) := by
  obtain ⟨r, hr, h⟩ := exists_nat_rank ϕ
  exact ⟨r, hr, fun _ ↦ by rw [← h, valuation_algebraMap]⟩

/-- The rank of a Drinfeld module `ϕ` is the positive natural number `r` such that, for all `a`
  in the coefficient ring `A`, `deg_τ (ϕ a) = r * addv(a) * d_∞`, where `addv` denotes the
  normalized additive valuation associated to `v`. -/
def rank : ℕ := (exists_nat_rank ϕ).choose

lemma rank_pos : 0 < rank ϕ := (exists_nat_rank ϕ).choose_spec.1

lemma valuation_eq_v_pow_rank (f : F) :
     ϕ.valuation f = v.normalized f ^ (rank ϕ * v.degree Fq) :=
  (exists_nat_rank ϕ).choose_spec.2 _

lemma valuationIsCoeffRing_eq_v_pow_rank (a : A) :
     valuationIsCoeffRing ϕ a = v.normalized (algebraMap A F a) ^ (rank ϕ * v.degree Fq) := by
  rw [← valuation_eq_v_pow_rank, valuation_algebraMap]

end Rank

end DrinfeldModule
