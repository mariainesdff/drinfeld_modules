/-
Copyright (c) 2026 María Inés de Frutos-Fernández, Xavier Généreux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: María Inés de Frutos-Fernández, Xavier Généreux
-/
import DrinfeldModules.ForMathlib.Algebra.SkewPolynomial.Coeff
import DrinfeldModules.ForMathlib.Algebra.SkewPolynomial.Degree.Definitions
import DrinfeldModules.ForMathlib.Data.InjectiveSMul
import Mathlib.RingTheory.Ideal.Maps

/-!
# Lemmas for calculating the degree of univariate skew polynomials

## Main results

* `SkewPolynomial.coeff_mul_degree_add_degree` : the coefficient of `p * q` of degree
  `natDegree p + natDegree q` is equal to `leadingCoeff p * φ^[natDegree p] (leadingCoeff q)`.

* `SkewPolynomial.degree_mul'`: if `leadingCoeff p * φ^[natDegree p] (leadingCoeff q) ≠ 0`, then
  the degree of `p * q` is the sum of the degrees.
* `SkewPolynomial.Monic.degree_mul` if `q` is monic, then the degree of `p * q` is the sum
  of the degrees.

* `SkewPolynomial.leadingCoeff_add_of_degree_eq` : if `p` and `q` have the same degree and their
  leading coefficients do not add up to zero, then the leading coefficient of `p + q` is the sum
  of the leading coefficients of `p` and `q`.
* `SkewPolynomial.leadingCoeff_add_of_degree_lt` : if `degree p < degree q`, then the leading
  coefficient of `p + q` agrees with the one of `q`.

* `SkewPolynomial.leadingCoeff_add_of_degree_lt'` : if `degree q < degree p`, then the leading
  coefficient of `p + q` agrees with the one of `p`.


-/

noncomputable section

open Finsupp Finset

open SkewPolynomial

namespace SkewPolynomial

universe u v

variable {R : Type u} {S : Type v} {a b c d : R} {n m : ℕ}

section Semiring

variable [Semiring R] [Semiring S] {p q r : SkewPolynomial R}

theorem degree_lt_wf : WellFounded fun p q : SkewPolynomial R => degree p < degree q :=
  InvImage.wf degree wellFounded_lt

instance instWellFoundedRelation : WellFoundedRelation (SkewPolynomial R) := ⟨_, degree_lt_wf⟩

@[nontriviality]
theorem monic_of_subsingleton [Subsingleton R] (p : SkewPolynomial R) : Monic p :=
  Subsingleton.elim _ _

@[nontriviality]
theorem degree_of_subsingleton [Subsingleton R] : degree p = ⊥ := by
  rw [Subsingleton.elim p 0, degree_zero]

@[nontriviality]
theorem natDegree_of_subsingleton [Subsingleton R] : natDegree p = 0 := by
  rw [Subsingleton.elim p 0, natDegree_zero]

theorem le_natDegree_of_ne_zero (h : coeff p n ≠ 0) : n ≤ natDegree p := by
  rw [← Nat.cast_le (α := WithBot ℕ), ← degree_eq_natDegree]
  · exact le_degree_of_ne_zero h
  · rintro rfl
    exact h rfl

theorem degree_eq_of_le_of_coeff_ne_zero (pn : p.degree ≤ n) (p1 : p.coeff n ≠ 0) : p.degree = n :=
  pn.antisymm (le_degree_of_ne_zero p1)

theorem natDegree_eq_of_le_of_coeff_ne_zero (pn : p.natDegree ≤ n) (p1 : p.coeff n ≠ 0) :
    p.natDegree = n :=
  pn.antisymm (le_natDegree_of_ne_zero p1)

theorem natDegree_lt_natDegree {q : SkewPolynomial S} (hp : p ≠ 0) (hpq : p.degree < q.degree) :
    p.natDegree < q.natDegree := by
  by_cases hq : q = 0
  · exact (not_lt_bot <| hq ▸ hpq).elim
  · rwa [degree_eq_natDegree hp, degree_eq_natDegree hq, Nat.cast_lt] at hpq

lemma natDegree_eq_natDegree {q : SkewPolynomial S} (hpq : p.degree = q.degree) :
    p.natDegree = q.natDegree := by simp [natDegree, hpq]

open Finset Multiplicative

theorem coeff_eq_zero_of_degree_lt (h : p.degree < ↑n) : p.coeff n = 0 :=
  Classical.not_not.1 (mt le_degree_of_ne_zero (not_le_of_gt h))

theorem coeff_eq_zero_of_natDegree_lt {p : SkewPolynomial R} {n : ℕ} (h : p.natDegree < n) :
    p.coeff n = 0 := by
  apply coeff_eq_zero_of_degree_lt
  by_cases hp : p = 0
  · subst hp
    exact WithBot.bot_lt_coe n
  · rwa [degree_eq_natDegree hp, Nat.cast_lt]

theorem ext_iff_natDegree_le {p q : SkewPolynomial R} {n : ℕ} (hp : p.natDegree ≤ n)
    (hq : q.natDegree ≤ n) : p = q ↔ ∀ i ≤ n, p.coeff i = q.coeff i := by
  refine Iff.trans SkewPolynomial.ext_iff ?_
  refine forall_congr' fun i => ⟨fun h _ => h, fun h => ?_⟩
  refine (le_or_gt i n).elim h fun k => ?_
  exact (coeff_eq_zero_of_natDegree_lt (hp.trans_lt k)).trans
    (coeff_eq_zero_of_natDegree_lt (hq.trans_lt k)).symm

theorem ext_iff_degree_le {p q : SkewPolynomial R} {n : ℕ} (hp : p.degree ≤ n) (hq : q.degree ≤ n) :
    p = q ↔ ∀ i ≤ n, p.coeff i = q.coeff i :=
  ext_iff_natDegree_le (natDegree_le_of_degree_le hp) (natDegree_le_of_degree_le hq)

@[simp]
theorem coeff_natDegree_succ_eq_zero {p : SkewPolynomial R} : p.coeff (p.natDegree + 1) = 0 :=
  coeff_eq_zero_of_natDegree_lt (lt_add_one _)

theorem ite_le_natDegree_coeff (p : SkewPolynomial R) (n : ℕ) :
    ite (n < 1 + natDegree p) (coeff p n) 0 = coeff p n := by
  split_ifs with h
  · rfl
  · exact (coeff_eq_zero_of_natDegree_lt (not_le.1 fun w => h (Nat.lt_one_add_iff.2 w))).symm

end Semiring

section Ring

variable [Ring R] [MulSemiringAction (Multiplicative ℕ) R]

theorem coeff_mul_X_sub_C {p : SkewPolynomial R} {r : R} {a : ℕ} :
    coeff (p * (X - C r)) (a + 1) = coeff p a - coeff p (a + 1) * (⇑φ)^[a + 1] r := by
  simp [mul_sub]

theorem coeff_X_sub_C_mul {p : SkewPolynomial R} {r : R} {a : ℕ} :
    coeff ((X - C r) * p) (a + 1) = φ (coeff p a) - r * coeff p (a + 1) := by
  simp [sub_mul]

end Ring

section Semiring

variable [Semiring R] {p q : SkewPolynomial R} {ι : Type*}

theorem coeff_natDegree_eq_zero_of_degree_lt (h : degree p < degree q) :
    coeff p (natDegree q) = 0 :=
  coeff_eq_zero_of_degree_lt (lt_of_lt_of_le h degree_le_natDegree)

theorem ne_zero_of_degree_gt {n : WithBot ℕ} (h : n < degree p) : p ≠ 0 :=
  mt degree_eq_bot.2 h.ne_bot

theorem ne_zero_of_degree_ge_degree (hpq : p.degree ≤ q.degree) (hp : p ≠ 0) : q ≠ 0 :=
  SkewPolynomial.ne_zero_of_degree_gt
    (lt_of_lt_of_le (bot_lt_iff_ne_bot.mpr (by rwa [Ne, SkewPolynomial.degree_eq_bot])) hpq :
      q.degree > ⊥)

theorem ne_zero_of_natDegree_gt {n : ℕ} (h : n < natDegree p) : p ≠ 0 := fun H => by
  simp [H] at h

theorem degree_lt_degree (h : natDegree p < natDegree q) : degree p < degree q := by
  by_cases hp : p = 0
  · simp only [hp, degree_zero]
    rw [bot_lt_iff_ne_bot]
    intro hq
    simp [hp, degree_eq_bot.mp hq] at h
  · rwa [degree_eq_natDegree hp, degree_eq_natDegree <| ne_zero_of_natDegree_gt h, Nat.cast_lt]

theorem natDegree_lt_natDegree_iff (hp : p ≠ 0) : natDegree p < natDegree q ↔ degree p < degree q :=
  ⟨degree_lt_degree, fun h ↦ by
    have hq : q ≠ 0 := ne_zero_of_degree_gt h
    rwa [degree_eq_natDegree hp, degree_eq_natDegree hq, Nat.cast_lt] at h⟩

theorem eq_C_of_degree_le_zero (h : degree p ≤ 0) : p = C (coeff p 0) := by
  ext (_ | n)
  · simp
  rw [coeff_C, ite_eq_right (Nat.succ_ne_zero _), coeff_eq_zero_of_degree_lt]
  exact h.trans_lt (WithBot.coe_lt_coe.2 n.succ_pos)

theorem eq_C_of_degree_eq_zero (h : degree p = 0) : p = C (coeff p 0) :=
  eq_C_of_degree_le_zero h.le

theorem degree_le_zero_iff : degree p ≤ 0 ↔ p = C (coeff p 0) :=
  ⟨eq_C_of_degree_le_zero, fun h => h.symm ▸ degree_C_le⟩

theorem degree_add_eq_left_of_degree_lt (h : degree q < degree p) : degree (p + q) = degree p :=
  le_antisymm (max_eq_left_of_lt h ▸ degree_add_le _ _) <|
    degree_le_degree <| by
      rw [coeff_add, coeff_natDegree_eq_zero_of_degree_lt h, add_zero]
      exact mt leadingCoeff_eq_zero.1 (ne_zero_of_degree_gt h)

theorem degree_add_eq_right_of_degree_lt (h : degree p < degree q) : degree (p + q) = degree q := by
  rw [add_comm, degree_add_eq_left_of_degree_lt h]

theorem natDegree_add_eq_left_of_degree_lt (h : degree q < degree p) :
    natDegree (p + q) = natDegree p :=
  natDegree_eq_of_degree_eq (degree_add_eq_left_of_degree_lt h)

theorem natDegree_add_eq_left_of_natDegree_lt (h : natDegree q < natDegree p) :
    natDegree (p + q) = natDegree p :=
  natDegree_add_eq_left_of_degree_lt (degree_lt_degree h)

theorem natDegree_add_eq_right_of_degree_lt (h : degree p < degree q) :
    natDegree (p + q) = natDegree q :=
  natDegree_eq_of_degree_eq (degree_add_eq_right_of_degree_lt h)

theorem natDegree_add_eq_right_of_natDegree_lt (h : natDegree p < natDegree q) :
    natDegree (p + q) = natDegree q :=
  natDegree_add_eq_right_of_degree_lt (degree_lt_degree h)

theorem degree_add_C (hp : 0 < degree p) : degree (p + C a) = degree p :=
  add_comm (C a) p ▸ degree_add_eq_right_of_degree_lt <| lt_of_le_of_lt degree_C_le hp

@[simp] theorem natDegree_add_C {a : R} : (p + C a).natDegree = p.natDegree := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  by_cases! hpd : p.degree ≤ 0
  · rw [eq_C_of_degree_le_zero hpd, ← C_add, natDegree_C, natDegree_C]
  · rw [degree_eq_natDegree hp, Nat.cast_pos, ← natDegree_C a] at hpd
    exact natDegree_add_eq_left_of_natDegree_lt hpd

@[simp] theorem natDegree_C_add {a : R} : (C a + p).natDegree = p.natDegree := by
  simp [add_comm _ p]

theorem degree_add_eq_of_leadingCoeff_add_ne_zero (h : leadingCoeff p + leadingCoeff q ≠ 0) :
    degree (p + q) = max p.degree q.degree :=
  le_antisymm (degree_add_le _ _) <|
    match lt_trichotomy (degree p) (degree q) with
    | Or.inl hlt => by
      rw [degree_add_eq_right_of_degree_lt hlt, max_eq_right_of_lt hlt]
    | Or.inr (Or.inl HEq) =>
      le_of_not_gt fun hlt : max (degree p) (degree q) > degree (p + q) =>
        h <|
          show leadingCoeff p + leadingCoeff q = 0 by
            rw [HEq, max_self] at hlt
            rw [leadingCoeff, leadingCoeff, natDegree_eq_of_degree_eq HEq, ← coeff_add]
            exact coeff_natDegree_eq_zero_of_degree_lt hlt
    | Or.inr (Or.inr hlt) => by
      rw [degree_add_eq_left_of_degree_lt hlt, max_eq_left_of_lt hlt]

lemma natDegree_eq_of_natDegree_add_lt_left (p q : SkewPolynomial R)
    (H : natDegree (p + q) < natDegree p) : natDegree p = natDegree q := by
  by_contra h
  cases Nat.lt_or_lt_of_ne h with
  | inl h => exact lt_asymm h (by rwa [natDegree_add_eq_right_of_natDegree_lt h] at H)
  | inr h =>
    rw [natDegree_add_eq_left_of_natDegree_lt h] at H
    exact LT.lt.false H

lemma natDegree_eq_of_natDegree_add_lt_right (p q : SkewPolynomial R)
    (H : natDegree (p + q) < natDegree q) : natDegree p = natDegree q :=
  (natDegree_eq_of_natDegree_add_lt_left q p (add_comm p q ▸ H)).symm

lemma natDegree_eq_of_natDegree_add_eq_zero (p q : SkewPolynomial R)
    (H : natDegree (p + q) = 0) : natDegree p = natDegree q := by
  by_cases h₁ : natDegree p = 0; on_goal 1 => by_cases h₂ : natDegree q = 0
  · exact h₁.trans h₂.symm
  · apply natDegree_eq_of_natDegree_add_lt_right; rwa [H, Nat.pos_iff_ne_zero]
  · apply natDegree_eq_of_natDegree_add_lt_left; rwa [H, Nat.pos_iff_ne_zero]

theorem monic_of_natDegree_le_of_coeff_eq_one (n : ℕ) (pn : p.natDegree ≤ n) (p1 : p.coeff n = 1) :
    Monic p := by
  unfold Monic
  nontriviality
  refine (congr_arg _ <| natDegree_eq_of_le_of_coeff_ne_zero pn ?_).trans p1
  exact ne_of_eq_of_ne p1 one_ne_zero

theorem monic_of_degree_le (n : ℕ) (pn : p.degree ≤ n) (p1 : p.coeff n = 1) : Monic p :=
  monic_of_natDegree_le_of_coeff_eq_one n (natDegree_le_of_degree_le pn) p1

/-- If `degree p < degree q`, then the leading coefficient of `p + q` agrees with the one of `q`. -/
theorem leadingCoeff_add_of_degree_lt (h : degree p < degree q) :
    leadingCoeff (p + q) = leadingCoeff q := by
  have : coeff p (natDegree q) = 0 := coeff_natDegree_eq_zero_of_degree_lt h
  simp only [leadingCoeff, natDegree_eq_of_degree_eq (degree_add_eq_right_of_degree_lt h), this,
    coeff_add, zero_add]

/-- If `degree q < degree p`, then the leading coefficient of `p + q` agrees with the one of `p`. -/
theorem leadingCoeff_add_of_degree_lt' (h : degree q < degree p) :
    leadingCoeff (p + q) = leadingCoeff p := by
  rw [add_comm]
  exact leadingCoeff_add_of_degree_lt h

/-- If `p` and `q` have the same degree and their leading coefficients do not add up to zero, then
the leading coefficient of `p + q` is the sum of the leading coefficients of `p` and `q`. -/
theorem leadingCoeff_add_of_degree_eq (h : degree p = degree q)
    (hlc : leadingCoeff p + leadingCoeff q ≠ 0) :
    leadingCoeff (p + q) = leadingCoeff p + leadingCoeff q := by
  have : natDegree (p + q) = natDegree p := by
    apply natDegree_eq_of_degree_eq
    rw [degree_add_eq_of_leadingCoeff_add_ne_zero hlc, h, max_self]
  simp only [leadingCoeff, this, natDegree_eq_of_degree_eq h, coeff_add]

section MulSemiringAction

variable [MulSemiringAction (Multiplicative ℕ) R]

@[simp]
theorem coeff_mul_degree_add_degree :
    coeff (p * q) (natDegree p + natDegree q) = leadingCoeff p * φ^[natDegree p] (leadingCoeff q) :=
  calc
    coeff (p * q) (natDegree p + natDegree q) =
        ∑ x ∈ antidiagonal (natDegree p + natDegree q), coeff p x.1 * φ^[x.1] (coeff q x.2) :=
      coeff_mul _
    _ = coeff p (natDegree p) * φ^[natDegree p] (coeff q (natDegree q)) := by
      refine Finset.sum_eq_single (natDegree p, natDegree q) ?_ (by aesop)
      rintro ⟨i, j⟩ h₁ h₂
      rw [HasAntidiagonal.mem_antidiagonal] at h₁
      by_cases H : natDegree p < i
      · rw [coeff_eq_zero_of_degree_lt
            (lt_of_le_of_lt degree_le_natDegree (WithBot.coe_lt_coe.2 H)), zero_mul]
      · rw [not_lt_iff_eq_or_lt] at H
        rcases H with H | H
        · simp_all
        · suffices natDegree q < j by
            rw [coeff_eq_zero_of_degree_lt
                (lt_of_le_of_lt degree_le_natDegree (WithBot.coe_lt_coe.2 this)),
              iterate_map_zero φ (i, j).1, mul_zero]
          by_contra! H'
          exact ne_of_lt
            (Nat.lt_of_lt_of_le (Nat.add_lt_add_right H j) (Nat.add_le_add_left H' _)) h₁

theorem degree_mul' (h : leadingCoeff p * φ^[natDegree p] (leadingCoeff q) ≠ 0) :
    degree (p * q) = degree p + degree q :=
  have hp : p ≠ 0 := by refine mt ?_ h; exact fun hp => by simp [hp]
  have hq : q ≠ 0 := by refine mt ?_ h; exact fun hq => by simp [hq]
  le_antisymm (degree_mul_le _ _)
    (by
      rw [degree_eq_natDegree hp, degree_eq_natDegree hq]
      refine le_degree_of_ne_zero (n := natDegree p + natDegree q) ?_
      rwa [coeff_mul_degree_add_degree])

theorem Monic.degree_mul (hq : Monic q) : degree (p * q) = degree p + degree q := by
  classical
  by_cases hp : p = 0
  · simp [hp]
  · exact degree_mul' <| by simpa [hq.leadingCoeff, mul_one, Ne, leadingCoeff_eq_zero]

theorem degree_pow' [Nontrivial R] [NoZeroDivisors R] {n : ℕ} (h0 : p ^ n ≠ 0)
    (h : φ^[n * natDegree p] (leadingCoeff p) ≠ 0) : degree (p ^ n) = n * degree p := by
  induction n with
  | zero => simp
  | succ n hn =>
    by_cases hp0 : p = 0
    · simp only [hp0, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true,
      zero_pow, degree_zero, Nat.cast_add, Nat.cast_one]
      rw [WithBot.mul_bot (Nat.cast_add_one_ne_zero n)]
    · have h' : φ^[n * p.natDegree] p.leadingCoeff ≠ 0 := by
        by_contra h0
        simp [add_mul, add_comm (n * p.natDegree), Function.iterate_add, h0] at h
      have h0' : p ^ n ≠ 0 := by
        by_contra h0'
        simp [pow_add, h0'] at h0
      simp only [pow_add, pow_one, Nat.cast_add, Nat.cast_one]
      rw [degree_mul']
      · simp [hn h0' h', add_mul]
      · simp only [ne_eq, mul_eq_zero, leadingCoeff_eq_zero, not_or]
        rw [degree_eq_natDegree hp0, degree_eq_natDegree h0'] at hn
        simp only [← Nat.cast_mul, Nat.cast_inj] at hn
        simp only [hn h0' h']
        exact ⟨h0', h'⟩

theorem natDegree_mul' (h : leadingCoeff p * φ^[natDegree p] (leadingCoeff q) ≠ 0) :
    natDegree (p * q) = natDegree p + natDegree q :=
  have hp : p ≠ 0 := mt leadingCoeff_eq_zero.2 fun h₁ => h <| by rw [h₁, zero_mul]
  have hq : q ≠ 0 := fun h0 ↦ by simp [h0] at h
  natDegree_eq_of_degree_eq_some <| by
    rw [degree_mul' h, Nat.cast_add, degree_eq_natDegree hp, degree_eq_natDegree hq]

theorem leadingCoeff_mul' (h : leadingCoeff p * φ^[natDegree p] (leadingCoeff q) ≠ 0) :
    leadingCoeff (p * q) = leadingCoeff p * φ^[natDegree p] (leadingCoeff q) := by
  unfold leadingCoeff
  rw [natDegree_mul' h, coeff_mul_degree_add_degree]
  rfl

theorem natDegree_pow' [Nontrivial R] [NoZeroDivisors R] {n : ℕ} (h0 : p ^ n ≠ 0)
    (h : φ^[n * natDegree p] (leadingCoeff p) ≠ 0) : natDegree (p ^ n) = n * natDegree p := by
  by_cases hn : n = 0
  · simp [hn]
  · have hp0 : p ≠ 0 := by
      by_contra hp0; simp [hp0, hn] at h0
    apply natDegree_eq_of_degree_eq_some
    simp [degree_pow' h0 h, degree_eq_natDegree hp0]

theorem leadingCoeff_pow' {R : Type u} {n : ℕ} [CommSemiring R] [Nontrivial R] [NoZeroDivisors R]
    [MulSemiringAction (Multiplicative ℕ) R] {p : SkewPolynomial R} (h0 : p ^ n ≠ 0)
    (h : φ^[n * natDegree p] (leadingCoeff p) ≠ 0) :
    leadingCoeff (p ^ n) = ∏ k ∈ range n, φ^[p.natDegree *k] (leadingCoeff p)  := by
  induction n with
  | zero => simp
  | succ n hn =>
      have h' : φ^[n * p.natDegree] p.leadingCoeff ≠ 0 := by
        by_contra h0
        simp [add_mul, add_comm (n * p.natDegree), Function.iterate_add, h0] at h
      have h0' : p ^ n ≠ 0 := by
        by_contra h0'
        simp [pow_add, h0'] at h0
      rw [pow_succ, leadingCoeff_mul', hn h0' h']
      · simp only [range_add_one, mem_range, lt_self_iff_false, not_false_eq_true, prod_insert]
        rw [mul_comm]
        congr
        rw [natDegree_pow' h0' h', mul_comm]
      · simp [h0', natDegree_pow' h0' h', h']

lemma degree_C_mul_of_isUnit (ha : IsUnit a) (p : SkewPolynomial R) :
    (C a * p).degree = p.degree := by
  obtain rfl | hp := eq_or_ne p 0
  · simp
  nontriviality R
  rw [degree_mul', degree_C ha.ne_zero]
  · simp
  · simpa [ha.mul_right_eq_zero]

lemma natDegree_C_mul_of_isUnit (ha : IsUnit a) (p : SkewPolynomial R) :
   (C a * p).natDegree = p.natDegree := by
  simp [natDegree, degree_C_mul_of_isUnit ha]

lemma leadingCoeff_C_mul_of_isUnit (ha : IsUnit a) (p : SkewPolynomial R) :
    (C a * p).leadingCoeff = a * p.leadingCoeff := by
  rwa [leadingCoeff, coeff_C_mul, natDegree_C_mul_of_isUnit, leadingCoeff]

end MulSemiringAction

theorem coeff_mul_add_eq_of_natDegree_le [MulSemiringAction (Multiplicative ℕ) R] {df dg : ℕ}
    {f g : SkewPolynomial R} (hdf : natDegree f ≤ df) (hdg : natDegree g ≤ dg) :
    (f * g).coeff (df + dg) = f.coeff df * (⇑φ)^[df] (g.coeff dg) := by
  rw [coeff_mul, Finset.sum_eq_single_of_mem (df, dg)]
  · rw [HasAntidiagonal.mem_antidiagonal]
  rintro ⟨df', dg'⟩ hmem hne
  obtain h | hdf' := lt_or_ge df df'
  · rw [coeff_eq_zero_of_natDegree_lt (hdf.trans_lt h), zero_mul]
  obtain h | hdg' := lt_or_ge dg dg'
  · rw [coeff_eq_zero_of_natDegree_lt (hdg.trans_lt h), iterate_map_zero, mul_zero]
  obtain ⟨rfl, rfl⟩ :=
    (add_eq_add_iff_eq_and_eq hdf' hdg').mp (mem_antidiagonal.1 hmem)
  exact (hne rfl).elim

theorem degree_smul_le {S : Type*} [SMulZeroClass S R] (a : S) (p : SkewPolynomial R) :
    degree (a • p) ≤ degree p := by
  refine (degree_le_iff_coeff_zero _ _).2 fun m hm => ?_
  rw [degree_lt_iff_coeff_zero] at hm
  simp [hm m le_rfl]

theorem natDegree_smul_le {S : Type*} [SMulZeroClass S R] (a : S) (p : SkewPolynomial R) :
    natDegree (a • p) ≤ natDegree p :=
  natDegree_le_natDegree (degree_smul_le a p)

theorem degree_smul_of_isRightRegular_leadingCoeff (ha : a ≠ 0)
    (hp : IsRightRegular p.leadingCoeff) : (a • p).degree = p.degree := by
  refine le_antisymm (degree_smul_le a p) <| degree_le_degree ?_
  rw [coeff_smul, coeff_natDegree, smul_eq_mul, ne_eq]
  exact hp.mul_right_eq_zero_iff.ne.mpr ha

theorem degree_lt_degree_mul_X [MulSemiringAction (Multiplicative ℕ) R] (hp : p ≠ 0) :
    p.degree < (p * X).degree := by
  have := Nontrivial.of_polynomial_ne hp
  have : leadingCoeff p * (⇑φ)^[p.natDegree] X.leadingCoeff ≠ 0 := by simpa
  rw [degree_mul' this, degree_eq_natDegree hp, degree_X, ← Nat.cast_one, ← Nat.cast_add]
  norm_cast
  exact Nat.lt_succ_self _

theorem eq_C_of_natDegree_le_zero (h : natDegree p ≤ 0) : p = C (coeff p 0) :=
  eq_C_of_degree_le_zero <| degree_le_of_natDegree_le h

theorem eq_C_of_natDegree_eq_zero (h : natDegree p = 0) : p = C (coeff p 0) :=
  eq_C_of_natDegree_le_zero h.le

lemma natDegree_eq_zero {p : SkewPolynomial R} : p.natDegree = 0 ↔ ∃ x, C x = p :=
  ⟨fun h ↦ ⟨_, (eq_C_of_natDegree_eq_zero h).symm⟩, by aesop⟩

theorem eq_C_coeff_zero_iff_natDegree_eq_zero : p = C (p.coeff 0) ↔ p.natDegree = 0 :=
  ⟨fun h ↦ by rw [h, natDegree_C], eq_C_of_natDegree_eq_zero⟩

section MulSemiringAction

variable [MulSemiringAction (Multiplicative ℕ) R]

theorem eq_one_of_monic_natDegree_zero (hf : p.Monic) (hfd : p.natDegree = 0) : p = 1 := by
  rw [Monic.def, leadingCoeff, hfd] at hf
  rw [eq_C_of_natDegree_eq_zero hfd, hf, ← CRingHom_eq_C, map_one]

@[simp]
theorem Monic.natDegree_eq_zero (hf : p.Monic) : p.natDegree = 0 ↔ p = 1 :=
  ⟨eq_one_of_monic_natDegree_zero hf, by rintro rfl; simp⟩

theorem degree_sum_fin_lt {n : ℕ} (f : Fin n → R) :
    degree (∑ i : Fin n, C (f i) * X ^ (i : ℕ)) < n :=
  (degree_sum_le _ _).trans_lt <|
    (Finset.sup_lt_iff <| WithBot.bot_lt_coe n).2 fun k _hk =>
      (degree_C_mul_X_pow_le _ _).trans_lt <| WithBot.coe_lt_coe.2 k.is_lt

theorem degree_C_lt_degree_C_mul_X (ha : a ≠ 0) : degree (C b) < degree (C a * X) := by
  simpa only [degree_C_mul_X ha] using degree_C_lt

theorem iterate_leadingCoeff_ne_zero (hφ : Function.Injective (φ : R →+* R)) (hp : p ≠ 0) :
    (⇑φ)^[n] p.leadingCoeff ≠ 0 := by
  induction n with
  | zero => simp [hp]
  | succ n hn =>
    simp only [Function.iterate_succ', Function.comp_apply]
    exact (map_ne_zero_iff φ hφ).mpr hn

end MulSemiringAction

end Semiring

section NontrivialSemiring

variable [Semiring R] [Nontrivial R] {p q : SkewPolynomial R} (n : ℕ)
variable [MulSemiringAction (Multiplicative ℕ) R]

@[simp] lemma natDegree_mul_X (hp : p ≠ 0) : natDegree (p * X) = natDegree p + 1 := by
  rw [natDegree_mul' (by simpa), natDegree_X]

@[simp] lemma natDegree_X_mul (hφ : Function.Injective (φ : R →+* R)) (hp : p ≠ 0) :
   natDegree (X * p) = natDegree p + 1 := by
  rw [natDegree_mul', natDegree_X, add_comm]
  simp only [monic_X, Monic.leadingCoeff, natDegree_X,one_mul, ne_eq, Function.iterate_one]
  simp only [ne_eq, ← leadingCoeff_eq_zero] at hp
  exact (map_ne_zero_iff φ hφ).mpr hp

@[simp] lemma natDegree_mul_X_pow (hp : p ≠ 0) : natDegree (p * X ^ n) = natDegree p + n := by
  rw [natDegree_mul' (by simpa), natDegree_X_pow]

@[simp] lemma natDegree_X_pow_mul (hφ : Function.Injective (φ : R →+* R)) (hp : p ≠ 0) :
    natDegree (X ^ n * p) = natDegree p + n := by
  rw [natDegree_mul', natDegree_X_pow, add_comm]
  simp [iterate_leadingCoeff_ne_zero hφ hp]

--  This lemma does not require the `Nontrivial R` assumption.
theorem natDegree_X_pow_le {R : Type*} [Semiring R] [MulSemiringAction (Multiplicative ℕ) R]
   (n : ℕ) : (X ^ n : SkewPolynomial R).natDegree ≤ n := by
  nontriviality R
  rw [SkewPolynomial.natDegree_X_pow]

theorem not_isUnit_X : ¬IsUnit (X : SkewPolynomial R) := fun ⟨⟨_, g, _hfg, hgf⟩, rfl⟩ =>
  zero_ne_one' R <| by
    rw [← coeff_one_zero, ← hgf]
    simp

@[simp]
theorem degree_mul_X : degree (p * X) = degree p + 1 := by simp [monic_X.degree_mul]

@[simp]
theorem degree_mul_X_pow : degree (p * X ^ n) = degree p + n := by
  simp [(monic_X_pow n).degree_mul]

end NontrivialSemiring

section Ring

variable [Ring R] {p q : SkewPolynomial R}

section MulSemiringAction

variable [MulSemiringAction (Multiplicative ℕ) R]

theorem degree_sub_C (hp : 0 < degree p) : degree (p - C a) = degree p := by
  rw [sub_eq_add_neg, ← C_neg, degree_add_C hp]

@[simp]
theorem natDegree_sub_C {a : R} : natDegree (p - C a) = natDegree p := by
  rw [sub_eq_add_neg, ← C_neg, natDegree_add_C]

end MulSemiringAction

theorem leadingCoeff_sub_of_degree_lt (h : SkewPolynomial.degree q < SkewPolynomial.degree p) :
    (p - q).leadingCoeff = p.leadingCoeff := by
  rw [← q.degree_neg] at h
  rw [sub_eq_add_neg, leadingCoeff_add_of_degree_lt' h]

theorem leadingCoeff_sub_of_degree_lt' (h : SkewPolynomial.degree p < SkewPolynomial.degree q) :
    (p - q).leadingCoeff = -q.leadingCoeff := by
  rw [← q.degree_neg] at h
  rw [sub_eq_add_neg, leadingCoeff_add_of_degree_lt h, leadingCoeff_neg]

theorem leadingCoeff_sub_of_degree_eq (h : degree p = degree q)
    (hlc : leadingCoeff p ≠ leadingCoeff q) :
    leadingCoeff (p - q) = leadingCoeff p - leadingCoeff q := by
  replace h : degree p = degree (-q) := by rwa [q.degree_neg]
  replace hlc : leadingCoeff p + leadingCoeff (-q) ≠ 0 := by
    rwa [← sub_ne_zero, sub_eq_add_neg, ← q.leadingCoeff_neg] at hlc
  rw [sub_eq_add_neg, leadingCoeff_add_of_degree_eq h hlc, leadingCoeff_neg, sub_eq_add_neg]

theorem degree_sub_eq_left_of_degree_lt (h : degree q < degree p) : degree (p - q) = degree p := by
  rw [← degree_neg q] at h
  rw [sub_eq_add_neg, degree_add_eq_left_of_degree_lt h]

theorem degree_sub_eq_right_of_degree_lt (h : degree p < degree q) : degree (p - q) = degree q := by
  rw [← degree_neg q] at h
  rw [sub_eq_add_neg, degree_add_eq_right_of_degree_lt h, degree_neg]

theorem natDegree_sub_eq_left_of_natDegree_lt (h : natDegree q < natDegree p) :
    natDegree (p - q) = natDegree p :=
  natDegree_eq_of_degree_eq (degree_sub_eq_left_of_degree_lt (degree_lt_degree h))

theorem natDegree_sub_eq_right_of_natDegree_lt (h : natDegree p < natDegree q) :
    natDegree (p - q) = natDegree q :=
  natDegree_eq_of_degree_eq (degree_sub_eq_right_of_degree_lt (degree_lt_degree h))

end Ring

section Nontrivial

variable [Nontrivial R] [Semiring R]

@[simp]
theorem degree_X_add_C (a : R) : degree (X + C a) = 1 := by
  have : degree (C a) < degree (X : SkewPolynomial R) :=
    calc
      degree (C a) ≤ 0 := degree_C_le
      _ < 1 := WithBot.coe_lt_coe.mpr zero_lt_one
      _ = degree X := degree_X.symm
  rw [degree_add_eq_left_of_degree_lt this, degree_X]

theorem natDegree_X_add_C (x : R) : (X + C x).natDegree = 1 :=
  natDegree_eq_of_degree_eq_some <| degree_X_add_C x

@[simp]
theorem nextCoeff_X_add_C [Semiring S] (c : S) :
    nextCoeff (X + C c) = c := by
  nontriviality S
  simp [nextCoeff_of_natDegree_pos]

variable [MulSemiringAction (Multiplicative ℕ) R]

theorem degree_X_pow_add_C {n : ℕ} (hn : 0 < n) (a : R) :
    degree ((X : SkewPolynomial R) ^ n + C a) = n := by
  have : degree (C a) < degree ((X : SkewPolynomial R) ^ n) := degree_C_le.trans_lt <| by
    rwa [degree_X_pow, Nat.cast_pos]
  rw [degree_add_eq_left_of_degree_lt this, degree_X_pow]

theorem X_pow_add_C_ne_zero {n : ℕ} (hn : 0 < n) (a : R) : (X : SkewPolynomial R) ^ n + C a ≠ 0 :=
  mt degree_eq_bot.2
    (show degree ((X : SkewPolynomial R) ^ n + C a) ≠ ⊥ by
      rw [degree_X_pow_add_C hn a]; exact WithBot.coe_ne_bot)

theorem X_add_C_ne_zero (r : R) : X + C r ≠ 0 :=
  pow_one (X : SkewPolynomial R) ▸ X_pow_add_C_ne_zero zero_lt_one r

theorem zero_notMem_multiset_map_X_add_C {α : Type*} (m : Multiset α) (f : α → R) :
    (0 : SkewPolynomial R) ∉ m.map fun a => X + C (f a) := fun mem =>
  let ⟨_a, _, ha⟩ := Multiset.mem_map.mp mem
  X_add_C_ne_zero _ ha

@[deprecated (since := "2025-05-24")]
alias zero_nmem_multiset_map_X_add_C := zero_notMem_multiset_map_X_add_C

theorem natDegree_X_pow_add_C {n : ℕ} {r : R} : (X ^ n + C r).natDegree = n := by
  simp

theorem X_pow_add_C_ne_one {n : ℕ} (hn : 0 < n) (a : R) :
    (X : SkewPolynomial R) ^ n + C a ≠ 1 := fun h =>
  hn.ne' <| by simpa only [natDegree_X_pow_add_C, natDegree_one] using congr_arg natDegree h

theorem X_add_C_ne_one (r : R) : X + C r ≠ 1 :=
  pow_one (X : SkewPolynomial R) ▸ X_pow_add_C_ne_one zero_lt_one r

end Nontrivial

section Semiring

variable [Semiring R] [MulSemiringAction (Multiplicative ℕ) R]

@[simp]
theorem leadingCoeff_X_pow_add_C {n : ℕ} (hn : 0 < n) {r : R} :
    (X ^ n + C r).leadingCoeff = 1 := by
  nontriviality R
  rw [leadingCoeff, natDegree_X_pow_add_C, coeff_add, coeff_X_pow_self, coeff_C,
    ite_eq_right (pos_iff_ne_zero.mp hn), add_zero]

@[simp]
theorem leadingCoeff_X_add_C [Semiring S] (r : S) [MulSemiringAction (Multiplicative ℕ) S] :
    (X + C r).leadingCoeff = 1 := by
  rw [← pow_one (X : SkewPolynomial S), leadingCoeff_X_pow_add_C zero_lt_one]

@[simp]
theorem leadingCoeff_X_pow_add_one {n : ℕ} (hn : 0 < n) :
    (X ^ n + 1 : SkewPolynomial R).leadingCoeff = 1 := leadingCoeff_X_pow_add_C hn

@[simp]
theorem leadingCoeff_pow_X_add_C (r : R) (i : ℕ) : leadingCoeff ((X + C r) ^ i) = 1 := by
  nontriviality
  induction i with
  | zero => simp
  | succ i hi =>
    rw [pow_succ, leadingCoeff_mul' (by simp [hi]), hi, one_mul]
    simp only [leadingCoeff_X_add_C, iterate_map_one]

variable [NoZeroDivisors R] {p q : SkewPolynomial R}

@[simp]
lemma NoZeroDivisors.degree_mul (h : φ^[natDegree p] (leadingCoeff q) ≠ 0) :
    degree (p * q) = degree p + degree q := by
  classical
  by_cases hp0 : p = 0
  · simp only [hp0, degree_zero, zero_mul, WithBot.bot_add]
  · by_cases hq0 : q = 0
    · simp only [hq0, degree_zero, mul_zero, WithBot.add_bot]
    · refine degree_mul' <| mul_ne_zero (mt leadingCoeff_eq_zero.1 hp0) h

@[simp]
theorem φ_iterate_eq_zero_iff {R : Type*} [Semiring R] [MulSemiringAction (Multiplicative ℕ) R]
    [InjectiveSMul (Multiplicative ℕ) R] {a : R} {n : ℕ} :
    φ^[n] a = 0 ↔ a = 0 := by
  rw [φ_iterate_apply]
  exact ⟨InjectiveSMul.eq_zero_of_smul_eq_zero, fun h ↦ by simp [h]⟩

theorem InjectiveSMul.injective {R : Type*} [Ring R]
    [MulSemiringAction (Multiplicative ℕ) R] [InjectiveSMul (Multiplicative ℕ) R] :
    Function.Injective (φ : R →+* R) := by
  rw [RingHom.injective_iff_ker_eq_bot]
  ext x
  simp only [RingHom.mem_ker, MulSemiringAction.toRingHom_apply, Submodule.mem_bot]
  exact ⟨InjectiveSMul.eq_zero_of_smul_eq_zero, fun h ↦ by simp [h]⟩

@[simp]
lemma degree_mul {R : Type*} [Semiring R] [NoZeroDivisors R]
  [MulSemiringAction (Multiplicative ℕ) R] [InjectiveSMul (Multiplicative ℕ) R]
  (p q : SkewPolynomial R) :
    degree (p * q) = degree p + degree q := by
  classical
  by_cases hp0 : p = 0
  · simp only [hp0, degree_zero, zero_mul, WithBot.bot_add]
  · by_cases hq0 : q = 0
    · simp only [hq0, degree_zero, mul_zero, WithBot.add_bot]
    · exact degree_mul' <| mul_ne_zero (mt leadingCoeff_eq_zero.1 hp0)
        fun h ↦ hq0 (leadingCoeff_eq_zero.mp (φ_iterate_eq_zero_iff.mp h))

@[simp]
theorem leadingCoeff_mul_of_ne (h : φ^[natDegree p] (leadingCoeff q) ≠ 0) :
    leadingCoeff (p * q) = leadingCoeff p * φ^[natDegree p] (leadingCoeff q) := by
  by_cases hp : p = 0
  · simp only [hp, zero_mul, leadingCoeff_zero]
  · by_cases hq : q = 0
    · simp [hq]
    · rw [leadingCoeff_mul']
      aesop

@[simp]
theorem leadingCoeff_mul {R : Type*} [Semiring R] [NoZeroDivisors R]
    [MulSemiringAction (Multiplicative ℕ) R] [InjectiveSMul (Multiplicative ℕ) R]
    (p q : SkewPolynomial R) :
    (p * q).leadingCoeff = p.leadingCoeff * φ^[natDegree p] (leadingCoeff q) := by
  by_cases hp : p = 0
  · simp only [hp, zero_mul, leadingCoeff_zero]
  · by_cases hq : q = 0
    · simp [hq]
    · rw [leadingCoeff_mul']
      exact mul_ne_zero (mt leadingCoeff_eq_zero.1 hp)
        fun h ↦ hq (leadingCoeff_eq_zero.mp (φ_iterate_eq_zero_iff.mp h))

instance [InjectiveSMul (Multiplicative ℕ) R] : NoZeroDivisors (SkewPolynomial R) where
  eq_zero_or_eq_zero_of_mul_eq_zero {p} {q} hpq := by
    simpa only [← leadingCoeff_eq_zero, leadingCoeff_mul, mul_eq_zero,
      φ_iterate_eq_zero_iff] using hpq

lemma degree_le_mul_left {R : Type*} [Ring R] [NoZeroDivisors R]
    [MulSemiringAction (Multiplicative ℕ) R] [InjectiveSMul (Multiplicative ℕ) R]
    (p q : SkewPolynomial R) (hq : q ≠ 0) : degree p ≤ degree (p * q) := by
  classical
  obtain rfl | hp := eq_or_ne p 0
  · simp
  · have := degree_mul p q
    rw [degree_mul, degree_eq_natDegree hp, degree_eq_natDegree hq]
    exact WithBot.coe_le_coe.2 (Nat.le_add_right _ _)

@[simp]
theorem leadingCoeff_pow {R : Type*} [CommRing R] [Nontrivial R] [NoZeroDivisors R]
    [MulSemiringAction (Multiplicative ℕ) R] [InjectiveSMul (Multiplicative ℕ) R]
    (p : SkewPolynomial R) (n : ℕ) :
    (p ^ n).leadingCoeff = ∏ k ∈ range n, φ^[p.natDegree *k] (leadingCoeff p)  := by
  by_cases hn : n = 0
  · simp [hn]
  by_cases hp : p = 0
  · simp [hp, hn]
  · rw [leadingCoeff_pow' (pow_ne_zero n hp)
      (iterate_leadingCoeff_ne_zero InjectiveSMul.injective hp)]

end Semiring

section CommSemiring
variable [CommSemiring R] [MulSemiringAction (Multiplicative ℕ) R] {a p : SkewPolynomial R}
  (hp : p.Monic)

include hp

lemma Monic.natDegree_pos : 0 < natDegree p ↔ p ≠ 1 :=
  Nat.pos_iff_ne_zero.trans hp.natDegree_eq_zero.not

lemma Monic.degree_pos : 0 < degree p ↔ p ≠ 1 :=
  natDegree_pos_iff_degree_pos.symm.trans hp.natDegree_pos

end CommSemiring

section Ring

variable [Ring R]

@[simp]
theorem degree_X_sub_C [Nontrivial R] (a : R) : degree (X - C a) = 1 := by
  rw [sub_eq_add_neg, ← map_neg C a, degree_X_add_C]

variable [MulSemiringAction (Multiplicative ℕ) R]

instance [NoZeroDivisors R] [InjectiveSMul (Multiplicative ℕ) R] [Nontrivial R] :
    IsDomain (SkewPolynomial R) :=
  NoZeroDivisors.to_isDomain _

@[simp]
theorem leadingCoeff_X_pow_sub_C {n : ℕ} (hn : 0 < n) {r : R} :
    (X ^ n - C r).leadingCoeff = 1 := by
  rw [sub_eq_add_neg, ← map_neg C r, leadingCoeff_X_pow_add_C hn]

@[simp]
theorem leadingCoeff_X_pow_sub_one {n : ℕ} (hn : 0 < n) :
    (X ^ n - 1 : SkewPolynomial R).leadingCoeff = 1 :=
  leadingCoeff_X_pow_sub_C hn

variable [Nontrivial R]

theorem natDegree_X_sub_C (x : R) : (X - C x).natDegree = 1 := by
  rw [natDegree_sub_C, natDegree_X]

@[simp]
theorem nextCoeff_X_sub_C [Ring S] (c : S) :
    nextCoeff (X - C c) = -c := by
  rw [sub_eq_add_neg, ← map_neg C c, nextCoeff_X_add_C]

theorem degree_X_pow_sub_C {n : ℕ} (hn : 0 < n) (a : R) :
    degree ((X : SkewPolynomial R) ^ n - C a) = n := by
  rw [sub_eq_add_neg, ← map_neg C a, degree_X_pow_add_C hn]

theorem X_pow_sub_C_ne_zero {n : ℕ} (hn : 0 < n) (a : R) :
    (X : SkewPolynomial R) ^ n - C a ≠ 0 := by
  rw [sub_eq_add_neg, ← map_neg C a]
  exact X_pow_add_C_ne_zero hn _

theorem X_sub_C_ne_zero (r : R) : X - C r ≠ 0 :=
  pow_one (X : SkewPolynomial R) ▸ X_pow_sub_C_ne_zero zero_lt_one r

theorem zero_notMem_multiset_map_X_sub_C {α : Type*} (m : Multiset α) (f : α → R) :
    (0 : SkewPolynomial R) ∉ m.map fun a => X - C (f a) := fun mem =>
  let ⟨_a, _, ha⟩ := Multiset.mem_map.mp mem
  X_sub_C_ne_zero _ ha

@[deprecated (since := "2025-05-24")]
alias zero_nmem_multiset_map_X_sub_C := zero_notMem_multiset_map_X_sub_C

theorem natDegree_X_pow_sub_C {n : ℕ} {r : R} : (X ^ n - C r).natDegree = n := by
  rw [sub_eq_add_neg, ← map_neg C r, natDegree_X_pow_add_C]

@[simp]
theorem leadingCoeff_X_sub_C [Ring S] (r : S) [MulSemiringAction (Multiplicative ℕ) S] :
    (X - C r).leadingCoeff = 1 := by
  rw [sub_eq_add_neg, ← map_neg C r, leadingCoeff_X_add_C]

end Ring

end SkewPolynomial
