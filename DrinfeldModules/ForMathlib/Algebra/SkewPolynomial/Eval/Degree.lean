import DrinfeldModules.ForMathlib.Algebra.SkewPolynomial.Degree.Support
import DrinfeldModules.ForMathlib.Algebra.SkewPolynomial.Degree.Units
import DrinfeldModules.ForMathlib.Algebra.SkewPolynomial.Eval.Coeff
import Mathlib.Algebra.GroupWithZero.NonZeroDivisors
import Mathlib.Data.Nat.Choose.Basic


/-!
# Evaluation of polynomials and degrees

This file contains results on the interaction of `Polynomial.eval` and `Polynomial.degree`.

-/

noncomputable section

open Finset SkewMonoidAlgebra

open SkewPolynomial

namespace SkewPolynomial

universe u v w y

variable {R : Type u} {S : Type v} {T : Type w} {ι : Type y} {a b : R} {m n : ℕ}

section Semiring

variable [Semiring R] {p q r : SkewPolynomial R}

section Eval₂

section

variable [Semiring S] [MulSemiringAction (Multiplicative ℕ) S] (f : R →+* S) (x : S)

theorem eval₂_eq_sum_range :
    p.eval₂ f x = ∑ i ∈ Finset.range (p.natDegree + 1), f (p.coeff i) * φ x ^ i :=
  _root_.trans (congr_arg _ p.as_sum_range)
    (_root_.trans (eval₂_finset_sum f _ _ x) (congr_arg _ (by simp)))

theorem eval₂_eq_sum_range' (f : R →+* S) {p : SkewPolynomial R} {n : ℕ} (hn : p.natDegree < n)
    (x : S) :
    eval₂ f x p = ∑ i ∈ Finset.range n, f (p.coeff i) * φ x ^ i := by
  rw [eval₂_eq_sum, p.sum_over_range' _ _ hn]
  intro i
  rw [f.map_zero, zero_mul]

end

end Eval₂

section Eval

variable [MulSemiringAction (Multiplicative ℕ) R] {x : R}

theorem eval_eq_sum_range {p : SkewPolynomial R} (x : R) :
    p.eval x = ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * φ x ^ i := by
  rw [eval_eq_sum, sum_over_range]; simp

theorem eval_eq_sum_range' {p : SkewPolynomial R} {n : ℕ} (hn : p.natDegree < n) (x : R) :
    p.eval x = ∑ i ∈ Finset.range n, p.coeff i * φ x ^ i := by
  rw [eval_eq_sum, p.sum_over_range' _ _ hn]; simp

--TODO: delete after updating Mathlib

open Nat in
theorem _root_.Nat.add_one_mul_choose_eq (n k : ℕ) :
  ∀ n k, (n + 1) * choose n k = choose (n + 1) (k + 1) * (k + 1) := sorry

/-- A reformulation of the expansion of (1 + y)^d:
$$(d + 1) (1 + y)^d - (d + 1)y^d = \sum_{i = 0}^d {d + 1 \choose i} \cdot i \cdot y^{i - 1}.$$
-/
theorem eval_monomial_one_add_sub [CommRing S] [MulSemiringAction (Multiplicative ℕ) S] (d : ℕ)
    (y : S) :
    eval (1 + y) (monomial d (d + 1 : S)) - eval y (monomial d (d + 1 : S)) =
      ∑ n ∈ range (d + 1), ↑((d + 1).choose n) * (↑n * φ y ^ (n - 1)) := by
  have cast_succ : (d + 1 : S) = ((d.succ : ℕ) : S) := by simp only [Nat.cast_succ]
  rw [cast_succ, eval_monomial, eval_monomial, add_comm, map_add, add_pow, map_one]
  simp only [one_pow, mul_one, mul_comm (φ y ^ _) (d.choose _)]
  rw [sum_range_succ, mul_add, Nat.choose_self, Nat.cast_one, one_mul, add_sub_cancel_right,
    Finset.mul_sum, sum_range_succ', Nat.cast_zero, zero_mul, mul_zero, add_zero]
  refine sum_congr rfl fun k _hk => ?_
  rw [← mul_assoc, ← mul_assoc, ← Nat.cast_mul, Nat.add_one_mul_choose_eq d k, Nat.cast_mul,
    Nat.add_sub_cancel]

end Eval

section Comp

--TODO: move these lemmas to more basic file (up to coeff_comp_degree_mul_degree)

--instance [MulSemiringAction (Multiplicative ℕ) R] : IsScalarTower (Multiplicative ℕ) R R := sorry

@[simp]
lemma coeff_phi [Nontrivial R] [MulSemiringAction (Multiplicative ℕ) R] (d : ℕ) :
    (φ q).coeff d = φ (q.coeff d) := by
  simp

@[simp]
lemma support_phi [Nontrivial R] [MulSemiringAction (Multiplicative ℕ) R] :
    support (φ q) ⊆ support q := by
  intro d
  simp only [mem_support_iff, ne_eq, coeff_phi, not_imp_not]
  intro hd
  simp [hd]

@[simp]
lemma support_phi_eq_of_injective [Nontrivial R] [MulSemiringAction (Multiplicative ℕ) R]
    (hφ : Function.Injective (φ : R → R)) :
    support (φ q) = support q := by
  ext d
  simp only [mem_support_iff, ne_eq, not_iff_not, coeff_phi]
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  rw [← map_zero φ] at h
  exact hφ h

@[simp]
lemma degree_phi [Nontrivial R] [MulSemiringAction (Multiplicative ℕ) R] :
    degree (φ q) ≤ degree q := by
  simp only [degree]
  exact max_mono support_phi

@[simp]
lemma degree_phi_eq_of_injective [Nontrivial R] [MulSemiringAction (Multiplicative ℕ) R]
    (hφ : Function.Injective (φ : R → R)) :
    degree (φ q) = degree q := by
  simp only [degree, support_phi_eq_of_injective hφ]

@[simp]
lemma natDegree_phi_eq_of_injective [Nontrivial R] [MulSemiringAction (Multiplicative ℕ) R]
    (hφ : Function.Injective (φ : R → R)) : natDegree (φ q) = natDegree q :=
  natDegree_eq_natDegree (degree_phi_eq_of_injective hφ)

@[simp]
lemma natDegree_phi [Nontrivial R] [MulSemiringAction (Multiplicative ℕ) R] :
    natDegree (φ q) ≤ natDegree q := natDegree_le_natDegree degree_phi

@[simp]
lemma leadingCoeff_phi_eq_of_injective [Nontrivial R] [MulSemiringAction (Multiplicative ℕ) R]
    (hφ : Function.Injective (φ : R → R)) :
    leadingCoeff (φ q) = φ (leadingCoeff q) := by
  simp only [leadingCoeff, natDegree_phi_eq_of_injective hφ, coeff_phi]

/- theorem coeff_comp_degree_mul_degree [Nontrivial R] [MulSemiringAction (Multiplicative ℕ) R]
    (hqd0 : natDegree q ≠ 0) :
    coeff (p.comp q) (natDegree p * natDegree q) =
    leadingCoeff p * leadingCoeff (φ q) ^ natDegree p := by
  rw [comp, eval₂_def, coeff_sum]
  refine Eq.trans (Finset.sum_eq_single p.natDegree ?h₀ ?h₁) ?h₂
  case h₂ =>
    simp only [toFinsupp_apply, CRingHom_eq_C, coeff_C_mul]
    --simp only [coeff_natDegree, coeff_C_mul,/-  coeff_pow_mul_natDegree -/]
    congr
    sorry
  case h₀ =>
    intro b hbs hbp
    refine coeff_eq_zero_of_natDegree_lt (natDegree_mul_le.trans_lt ?_)
    simp only [CRingHom_eq_C]
    rw [natDegree_C, zero_add]
    refine natDegree_pow_le.trans_lt ?_
    gcongr
    have hbs' : Multiplicative.toAdd b ∈ p.support := sorry
    exact lt_of_le_of_ne (le_natDegree_of_mem_supp _ hbs') hbp
    sorry
  case h₁ =>
    simp +contextual -/

end Comp

section Map

variable [Semiring S] [Nontrivial S] [MulSemiringAction (Multiplicative ℕ) S] {f : R →+* S}
  {p : SkewPolynomial R}

theorem map_monic_eq_zero_iff (hp : p.Monic) : p.map f = 0 ↔ ∀ x, f x = 0 :=
  ⟨fun hfp x =>
    calc
      f x = f x * f p.leadingCoeff := by simp only [mul_one, hp.leadingCoeff, f.map_one]
      _ = f x * (p.map f).coeff p.natDegree := congr_arg _ (coeff_map _ _).symm
      _ = 0 := by simp only [hfp, mul_zero, coeff_zero],
    fun h => ext fun n => by simp only [h, coeff_map, coeff_zero]⟩

theorem map_monic_ne_zero (hp : p.Monic) : p.map f ≠ 0 := fun h =>
  f.map_one_ne_zero ((map_monic_eq_zero_iff hp).mp h _)

lemma degree_map_le : degree (p.map f) ≤ degree p := by
  refine (degree_le_iff_coeff_zero _ _).2 fun m hm => ?_
  rw [degree_lt_iff_coeff_zero] at hm
  simp [hm m le_rfl]

lemma natDegree_map_le : natDegree (p.map f) ≤ natDegree p := natDegree_le_natDegree degree_map_le

lemma degree_map_lt (hp : f p.leadingCoeff = 0) (hp₀ : p ≠ 0) : (p.map f).degree < p.degree := by
  refine degree_map_le.lt_of_ne fun hpq ↦ hp₀ ?_
  rw [leadingCoeff, ← coeff_map, ← natDegree_eq_natDegree hpq, ← leadingCoeff, leadingCoeff_eq_zero]
    at hp
  rw [← degree_eq_bot, ← hpq, hp, degree_zero]

lemma natDegree_map_lt (hp : f p.leadingCoeff = 0) (hp₀ : map f p ≠ 0) :
    (p.map f).natDegree < p.natDegree :=
  natDegree_lt_natDegree hp₀ <| degree_map_lt hp <| by rintro rfl; simp at hp₀

/-- Variant of `natDegree_map_lt` that assumes `0 < natDegree p` instead of `map f p ≠ 0`. -/
lemma natDegree_map_lt' (hp : f p.leadingCoeff = 0) (hp₀ : 0 < natDegree p) :
    (p.map f).natDegree < p.natDegree := by
  by_cases H : map f p = 0
  · rwa [H, natDegree_zero]
  · exact natDegree_map_lt hp H

theorem degree_map_eq_of_leadingCoeff_ne_zero (f : R →+* S) (hf : f (leadingCoeff p) ≠ 0) :
    degree (p.map f) = degree p := by
  refine degree_map_le.antisymm ?_
  have hp0 : p ≠ 0 :=
    leadingCoeff_ne_zero.mp fun hp0 => hf (_root_.trans (congr_arg _ hp0) f.map_zero)
  rw [degree_eq_natDegree hp0]
  refine le_degree_of_ne_zero ?_
  rw [coeff_map]
  exact hf

theorem natDegree_map_of_leadingCoeff_ne_zero (f : R →+* S) (hf : f (leadingCoeff p) ≠ 0) :
    natDegree (p.map f) = natDegree p :=
  natDegree_eq_of_degree_eq (degree_map_eq_of_leadingCoeff_ne_zero f hf)

theorem leadingCoeff_map_of_leadingCoeff_ne_zero (f : R →+* S) (hf : f (leadingCoeff p) ≠ 0) :
    leadingCoeff (p.map f) = f (leadingCoeff p) := by
  unfold leadingCoeff
  rw [coeff_map, natDegree_map_of_leadingCoeff_ne_zero f hf]

theorem nextCoeff_map_of_leadingCoeff_ne_zero (f : R →+* S) (hf : f p.leadingCoeff ≠ 0) :
    (p.map f).nextCoeff = f p.nextCoeff := by
  simp only [nextCoeff, natDegree_map_of_leadingCoeff_ne_zero f hf, coeff_map]
  split_ifs
  · simp
  · rfl

end Map

end Semiring

section

variable [Semiring R] [MulSemiringAction (Multiplicative ℕ) R] [CommRing S] [IsDomain S]
  [MulSemiringAction (Multiplicative ℕ) S] [NoZeroSMulDivisors' (Multiplicative ℕ) S]
  (φ : R →+* S) {f : SkewPolynomial R}

lemma isUnit_of_isUnit_leadingCoeff_of_isUnit_map (hf : IsUnit f.leadingCoeff)
    (H : IsUnit (map φ f)) : IsUnit f := by
  have dz := degree_eq_zero_of_isUnit H
  rw [degree_map_eq_of_leadingCoeff_ne_zero] at dz
  · rw [eq_C_of_degree_eq_zero dz, ← CRingHom_eq_C]
    refine IsUnit.map CRingHom ?_
    convert hf
    change coeff f 0 = coeff f (natDegree f)
    rw [(degree_eq_iff_natDegree_eq _).1 dz]
    · rfl
    rintro rfl
    simp at H
  · intro h
    have u : IsUnit (φ f.leadingCoeff) := IsUnit.map φ hf
    rw [h] at u
    simp at u

end

end SkewPolynomial
