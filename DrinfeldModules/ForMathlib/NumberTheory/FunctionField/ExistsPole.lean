/-
Copyright (c) 2026 María Inés de Frutos-Fernández, Xavier Généreux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: María Inés de Frutos-Fernández, Xavier Généreux
-/
import DrinfeldModules.ForMathlib.NumberTheory.FunctionField.RiemannRochSpace
import DrinfeldModules.Infrastructure.ValuationGrind
import Mathlib.Algebra.Polynomial.Basis

/-!
# Every place is the only pole of some element

For a place `P` of a function field `F/k`, we construct an element of `F` whose only pole is `P`
(Rosen, Theorem 14.5, single-place case), without the Riemann–Roch theorem.

## Main definitions

* `FunctionField.Divisor.polesDivisor k x`: the divisor of poles `(x)_∞` of `x : F`.

## Main results

* `FunctionField.Divisor.degree_polesDivisor`: `deg (x)_∞ = [F : k(x)]` for transcendental `x`,
  from the pole side of the product formula.
* `FunctionField.Divisor.exists_le_finrank_LSpace_nsmul_polesDivisor`: the lower bound
  `[F : k(x)] * (m - m₀ + 1) ≤ dim L(m • (x)_∞)`, a step in the proof of Riemann's theorem
  (Rosen, Theorem 6.6).
* `Place.exists_pole`: every place is the only pole of some element. The lower bound is played
  against the upper bound of Rosen, Exercise 5.17
  (`FunctionField.Divisor.finrank_LSpace_le_of_le`).
-/

noncomputable section

open Algebra IntermediateField Module Polynomial WithZero algebraAdjoinAdjoin

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-! ### Powers of a transcendental element are linearly independent -/

section Transcendental

variable {x : F}

lemma Transcendental.linearIndependent_pow (hx : Transcendental k x) (M : ℕ) :
    LinearIndependent k fun j : Fin M ↦ x ^ (j : ℕ) := by
  have h1 : LinearIndependent k fun n : ℕ ↦ (X : k[X]) ^ n := by
    simpa [X_pow_eq_monomial] using (basisMonomials k).linearIndependent
  -- (`aeval` alone would resolve to `Transcendental.aeval` in this declaration)
  simpa [Function.comp_def] using
    (h1.comp _ Fin.val_injective).map' (Polynomial.aeval x).toLinearMap
      (LinearMap.ker_eq_bot.mpr (transcendental_iff_injective.mp hx))

lemma Transcendental.linearIndependent_pow_gen (hx : Transcendental k x) (M : ℕ) :
    LinearIndependent k fun j : Fin M ↦ AdjoinSimple.gen k x ^ (j : ℕ) := by
  apply LinearIndependent.of_comp k⟮x⟯.val.toLinearMap
  simpa [Function.comp_def] using hx.linearIndependent_pow M

end Transcendental

/-- Every place admits a transcendental element with a pole there. -/
lemma Place.exists_transcendental_one_lt_valuation (P : Place k F) :
    ∃ x : F, Transcendental k x ∧ 1 < P.valuation x := by
  obtain ⟨y, hyI, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (IsDiscreteValuationRing.not_a_field P.toValuationSubring)
  have hyF : (y : F) ≠ 0 := by simpa using hy0
  have hylt : P.valuation y < 1 := (P.toValuationSubring.valuation_lt_one_iff y).mp hyI
  refine ⟨(y : F)⁻¹, mt IsAlgebraic.inv_iff.mp ?_, ?_⟩
  · exact P.valuation.transcendental_of_ne_one k y hyF hylt.ne
  · simpa [one_lt_inv₀, zero_lt_iff, hyF] using hylt

namespace FunctionField.Divisor

/-! ### The divisor of poles of an element -/

section PolesDivisor

variable (k) (x : F)

variable {k x} in
private lemma log_normalized_nonpos {w : Place k F} (hw : w.valuation x ≤ 1) :
    log (w.valuation.normalized x) ≤ 0 := by
  obtain rfl | hx := eq_or_ne x 0 <;> simp_all [log_le_iff_le_exp]

variable [Algebra (RatFunc k) F] [FunctionField k F] [IsScalarTower k (RatFunc k) F]
variable [∀ x : F, Module.Finite k[x] (integralClosure k[x] F)]

/-- The divisor of poles `(x)_∞` of an element `x`. -/
def polesDivisor : Divisor k F :=
  Finsupp.onFinset (Place.poles k x) (fun w ↦ max 0 (log (w.valuation.normalized x)))
    fun w hw ↦ by contrapose! hw; simp_all [log_normalized_nonpos]

@[simp]
lemma polesDivisor_apply (w : Place k F) :
    polesDivisor k x w = max 0 (log (w.valuation.normalized x)) := rfl

lemma polesDivisor_nonneg : 0 ≤ polesDivisor k x :=
  fun _ ↦ le_max_left _ _

variable {k x}

lemma polesDivisor_apply_of_one_lt {w : Place k F} (hw : 1 < w.valuation x) :
    polesDivisor k x w = log (w.valuation.normalized x) :=
  max_eq_right (le_log_of_exp_le (by simpa using hw.le))

lemma one_le_polesDivisor_apply {w : Place k F} (hw : 1 < w.valuation x) :
    1 ≤ polesDivisor k x w :=
  le_max_of_le_right (Order.one_le_iff_pos.mpr (lt_log_of_exp_lt (by simpa using hw)))

lemma polesDivisor_apply_of_le_one {w : Place k F} (hw : w.valuation x ≤ 1) :
    polesDivisor k x w = 0 :=
  max_eq_left (log_normalized_nonpos hw)

lemma _root_.Place.toDivisor_le_polesDivisor {P : Place k F} (hP : 1 < P.valuation x) :
    P.toDivisor ≤ polesDivisor k x :=
  (Place.toDivisor_le_iff_of_nonneg (polesDivisor_nonneg k x)).mpr (one_le_polesDivisor_apply hP)

lemma self_mem_LSpace_polesDivisor : x ∈ LSpace (polesDivisor k x) := fun _ ↦
  le_exp_of_log_le (le_max_right _ _)

variable (k x)

/-- `deg (x)_∞ = [F : k(x)]` (Rosen, Proposition 5.1). -/
lemma degree_polesDivisor [ht : Fact (Transcendental k x)] :
    (polesDivisor k x).degree = finrank k⟮x⟯ F := by
  have hsum : (polesDivisor k x).degree
      = ∑ w ∈ Place.poles k x, polesDivisor k x w * (w.degree : ℤ) :=
    Finsupp.sum_of_support_subset _ Finsupp.support_onFinset_subset _ fun w _ ↦ zero_mul _
  refine exp_injective ?_
  rw [hsum, exp_sum, ← Place.prod_poles_eq k x]
  refine Finset.prod_congr rfl fun w hw ↦ ?_
  rw [polesDivisor_apply_of_one_lt (by simpa using hw)]
  grind [ht.out.ne_zero]

/-! ### Integral elements lie in `L(m • (x)_∞)` -/

/-- A bound on the pole orders of `r` along the poles of `x`. -/
def poleBound (r : F) : ℕ :=
  (Place.poles k x).sup fun w ↦ (log (w.valuation.normalized r)).toNat

variable {k x}

lemma mem_LSpace_nsmul_polesDivisor {r : F} (hr : r ∈ integralClosure k[x] F) {m : ℕ}
    (hm : poleBound k x r ≤ m) : r ∈ LSpace (m • polesDivisor k x) := fun w ↦ by
  rw [Finsupp.smul_apply, nsmul_eq_mul]
  rcases le_or_gt (w.valuation x) 1 with hle | hlt
  · simpa [polesDivisor_apply_of_le_one hle, ValuationSubring.valuation_le_one_iff]
      using R_le_valuationSubring k x hle hr
  · have := le_mul_of_one_le_right (Int.natCast_nonneg m) (one_le_polesDivisor_apply hlt)
    have := (Place.mem_poles_iff k).mpr hlt
    grind [poleBound, Finset.le_sup]

lemma nsmul_polesDivisor_mono {m m' : ℕ} (hm : m ≤ m') :
    (m • polesDivisor k x : Divisor k F) ≤ m' • polesDivisor k x :=
  nsmul_le_nsmul_left (polesDivisor_nonneg k x) hm

/-- The members `x ^ j • r` of the standard family lie in `L(m • (x)_∞)` once
`j + poleBound r ≤ m`. -/
lemma gen_pow_smul_mem_LSpace_nsmul {r : F} (hr : r ∈ integralClosure k[x] F) {j m : ℕ}
    (hjm : j + poleBound k x r ≤ m) :
    AdjoinSimple.gen k x ^ j • r ∈ LSpace (m • polesDivisor k x) :=
  LSpace_mono (by simpa [add_nsmul] using nsmul_polesDivisor_mono hjm) <| mul_mem_LSpace
    (pow_mem_LSpace_nsmul self_mem_LSpace_polesDivisor j)
    (mem_LSpace_nsmul_polesDivisor hr le_rfl)

/-! ### The lower bound for `dim L(m • (x)_∞)` -/

/-- The counting step of Riemann's theorem (Rosen, proof of Theorem 6.6): given a basis `b` of
`F/k(x)` consisting of elements integral over `k[x]`, with pole orders bounded by `m₀`, the
elements `x ^ j • bᵢ` with `j ≤ m - m₀` are `k`-linearly independent in `L(m • (x)_∞)`, which
gives `[F : k(x)] * (m - m₀ + 1) ≤ dim L(m • (x)_∞)`. -/
lemma le_finrank_LSpace_nsmul_polesDivisor [ht : Fact (Transcendental k x)]
    {s : Finset F} (b : Basis s k⟮x⟯ F) (hb : ∀ i : s, IsIntegral k[x] (b i)) {m₀ m : ℕ}
    (hm₀ : ∀ i : s, poleBound k x (b i) ≤ m₀) (hm : m₀ ≤ m) :
    finrank k⟮x⟯ F * (m - m₀ + 1) ≤ finrank k (LSpace (m • polesDivisor k x)) := by
  have hcard := LinearIndependent.fintype_card_le_finrank (M := LSpace (m • polesDivisor k x)) <|
    (linearIndependent_smul (ht.out.linearIndependent_pow_gen (m - m₀ + 1))
      b.linearIndependent).codRestrict _ fun p ↦ gen_pow_smul_mem_LSpace_nsmul (hb p.2) <| by
        have := hm₀ p.2; omega
  simpa [finrank_eq_card_basis b, mul_comm] using hcard

variable (k x)

/-- The growth `[F : k(x)] * (m - m₀ + 1) ≤ dim L(m • (x)_∞)` (Rosen, proof of Theorem 6.6),
for `m₀` the pole bound of a basis of `F/k(x)` consisting of elements integral over `k[x]`. -/
theorem exists_le_finrank_LSpace_nsmul_polesDivisor [Fact (Transcendental k x)] :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
      finrank k⟮x⟯ F * (m - m₀ + 1) ≤ finrank k (LSpace (m • polesDivisor k x)) := by
  obtain ⟨s, b, hb⟩ := FiniteDimensional.exists_is_basis_integral k[x] k⟮x⟯ F
  exact ⟨Finset.univ.sup fun i ↦ poleBound k x (b i), fun m hm ↦
    le_finrank_LSpace_nsmul_polesDivisor b hb
      (fun i ↦ Finset.le_sup (f := fun i ↦ poleBound k x (b i)) (Finset.mem_univ i)) hm⟩

end PolesDivisor

/-! ### Existence of an element with only pole a given place -/

section ExistsPole

variable [Algebra (RatFunc k) F] [FunctionField k F] [IsScalarTower k (RatFunc k) F]
variable [∀ x : F, Module.Finite k[x] (integralClosure k[x] F)]

/-- Every place of a function field is the only pole of some element (Rosen, Theorem 14.5). -/
theorem _root_.Place.exists_pole (P : Place k F) :
    ∃ y : F, 1 < P.valuation y ∧ ∀ Q : Place k F, Q ≠ P → Q.valuation y ≤ 1 := by
  obtain ⟨x, htr, hPx⟩ := P.exists_transcendental_one_lt_valuation
  have : Fact (Transcendental k x) := ⟨htr⟩
  obtain ⟨m₀, hlow⟩ := exists_le_finrank_LSpace_nsmul_polesDivisor k x
  -- for `m` large enough, `dim L(m • P)` exceeds `dim L(0)`
  set m := m₀ * finrank k⟮x⟯ F + finrank k (LSpace (0 : Divisor k F)) + 1 with hm_def
  have hm₀m : m₀ ≤ m :=
    (Nat.le_mul_of_pos_right _ (finrank_pos (R := k⟮x⟯) (M := F))).trans (by omega)
  have hchain := finrank_LSpace_le_of_le
    (nsmul_le_nsmul_right (Place.toDivisor_le_polesDivisor hPx) m)
  rw [degree_nsmul, degree_nsmul, degree_polesDivisor, degree_toDivisor] at hchain
  set n := finrank k⟮x⟯ F
  have hkey : finrank k (LSpace (0 : Divisor k F))
      < finrank k (LSpace (m • P.toDivisor)) := by
    specialize hlow m hm₀m
    zify [hm₀m] at hlow ⊢
    calc (finrank k (LSpace (0 : Divisor k F)) : ℤ)
      _ < m - m₀ * n + n := by omega                                   -- choice of `m`
      _ ≤ m * P.degree - n * (m₀ - 1) := by linarith [Nat.le_mul_of_pos_right m P.degree_pos]
      _ = n * (m - m₀ + 1) - (m * n - m * P.degree) := by ring
      _ ≤ finrank k (LSpace (m • polesDivisor k x)) - (m * n - m * P.degree) := by
        omega                                                       -- counting bound
      _ ≤ finrank k (LSpace (m • P.toDivisor)) := by
        omega                                                       -- Exercise 5.17
  -- an element of `L(m • P) \ L(0)` has its only pole at `P`
  obtain ⟨y, hyP, hy0⟩ := SetLike.exists_of_lt
    (Submodule.lt_of_le_of_finrank_lt_finrank (LSpace_mono (nsmul_nonneg (by simp) m)) hkey)
  have hQle : ∀ Q : Place k F, Q ≠ P → Q.valuation y ≤ 1 := fun Q hQ ↦ by
    simpa [Place.toDivisor_apply_of_ne hQ] using hyP Q
  refine ⟨y, lt_of_not_ge fun hP ↦ hy0 fun w ↦ ?_, hQle⟩
  obtain rfl | hne := eq_or_ne w P <;> simp [*]

end ExistsPole

end FunctionField.Divisor
