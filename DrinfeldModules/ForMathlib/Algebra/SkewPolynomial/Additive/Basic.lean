/-
Copyright (c) 2026 María Inés de Frutos-Fernández, Xavier Généreux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: María Inés de Frutos-Fernández, Xavier Généreux
-/
import DrinfeldModules.ForMathlib.Algebra.SkewPolynomial.Additive.RingFrobData
import DrinfeldModules.ForMathlib.Algebra.SkewPolynomial.Degree.Support
import DrinfeldModules.ForMathlib.Algebra.SkewPolynomial.Eval.Defs

/-!
# Additive Polynomials

Let `R` be a commutative semiring endowed with `RingFrobData p n`. Denote by `R{τ}` the semiring
`SkewPolynomial R`, where multiplication is determined by `RingFrobData.mulSemiringAction`,
induced by the `p^n`-th Frobenius map.

To a skew polynomial `f = ∑ a_m τ ^ m`, we can associate the polynomial
`F = ∑ a_m X ^ ((p ^ n) ^ m)`. If `R` has prime characteristic `p`, then `F` is an additive
polynomial, that is, for every characteristic `p` `R`-algebra `S` and every `s t : S`, we have
`F (s + t) = F s + F t`.

## Main definitions

* `SkewPolynomial.toPolynomial` : the map sending the skew polynomial `f = ∑ a_m τ ^ m` to the
polynomial `∑ a_m X ^ ((p ^ n) ^ m)`.

## Main results

* `SkewPolynomial.toPolynomial_eval₂_add'` : given a characteristic `p` semiring `S` and
  `h : R →+* S`, the map `f.toPolynomial.eval₂ h` is additive.
-/

noncomputable section

open Multiplicative

variable {R : Type*} {p n : ℕ} [CommSemiring R] (f g : SkewPolynomial R)

namespace SkewPolynomial

/-- Given a skew polynomial `f = ∑ a_m τ ^ m` with coefficients on a commutative semiring `R`
endowed with `RingFrobData R p n`, `f.toPolynomial` is the polynomial `∑ a_m X ^ ((p ^ n) ^ m)`. -/
@[nolint unusedArguments]
def toPolynomial [RingFrobData R p n] (f : SkewPolynomial R) : Polynomial R :=
  f.sum fun e a => (.C a) * ((.X : Polynomial R) ^ ((p ^ n) ^ e))

variable [RingFrobData R p n]

theorem toPolynomial_def :
    f.toPolynomial = f.sum fun e c => (.C c) * ((.X : Polynomial R) ^ ((p ^ n) ^ e)) := rfl

@[simp]
theorem toPolynomial_monomial (a : R) (m : ℕ) :
    (monomial m a).toPolynomial = Polynomial.monomial ((p ^ n) ^ m) a := by
  simp [toPolynomial, Polynomial.C_mul_X_pow_eq_monomial]

@[simp]
theorem toPolynomial_add : (f + g).toPolynomial = f.toPolynomial + g.toPolynomial := by
  simp only [toPolynomial_def]
  apply sum_add_index <;> simp [add_mul]

@[simp]
theorem toPolynomial_coeff (hp : 2 ≤ p) (hn : n ≠ 0) (m : ℕ) :
    f.toPolynomial.coeff ((p ^ n) ^ m) = f.coeff m := by
  induction f using SkewPolynomial.induction with
  | h0 => simp [SkewPolynomial.toPolynomial]
  | ha m' b f hm' hb ih =>
    simp_all only [mem_support_iff, ne_eq, not_not, toPolynomial_add, toPolynomial_monomial,
      Polynomial.coeff_add, Polynomial.coeff_monomial, coeff_add, coeff_monomial]
    by_cases h : m' = m
    · have : (p ^ n) ^ m' = (p ^ n) ^ m := by rw [h]
      rw [ite_eq_left h, ite_eq_left this]
    · have : (p ^ n) ^ m' ≠ (p ^ n) ^ m := by
        rw [ne_eq, pow_right_inj₀ (Nat.pow_pos (by omega))]
        · exact h
        · simp only [← pow_zero p, ne_eq, pow_right_inj₀ (a := p) (by omega) (by omega), hn,
            not_false_eq_true]
      rw [ite_eq_right h, ite_eq_right this]

@[simp]
theorem toPolynomial_coeff_one (hp : 2 ≤ p) (hn : n ≠ 0) :
    f.toPolynomial.coeff 1 = f.coeff 0 := f.toPolynomial_coeff hp hn 0

theorem toPolynomial_coeff_ne_zero_iff (hp : 2 ≤ p) (hn : n ≠ 0) (d : ℕ) :
    ¬(f.toPolynomial).coeff d = 0 ↔ ∃ m, ¬ (f.coeff m = 0) ∧ d = (p ^ n) ^ m := by
  constructor
  · intro h
    contrapose! h
    simp_all only [toPolynomial, sum_def, ne_eq, Polynomial.finsetSum_coeff,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_of_false ?_ f.coeff fun x => 0] <;> aesop
  · rintro ⟨_, ⟨_, rfl⟩⟩
    simp_all [toPolynomial_coeff _ hp hn]

theorem toPolynomial_support_eq_map (hp : 2 ≤ p) (hn : n ≠ 0) :
    f.toPolynomial.support = f.support.map ⟨fun m ↦ (p ^ n) ^ m, Nat.pow_right_injective
      (le_trans (by omega) (Nat.le_self_pow hn p))⟩ := by
  ext x
  aesop (add norm toPolynomial_coeff_ne_zero_iff)

@[simp]
theorem toPolynomial_eq_zero_iff (hp : 2 ≤ p) (hn : n ≠ 0) :
    f.toPolynomial = 0 ↔ f = 0 := by
  rw [← Polynomial.support_eq_empty]
  aesop (add norm toPolynomial_support_eq_map)

variable {f} in
theorem toPolynomial_degree (hp : 2 ≤ p) (hn : n ≠ 0) (h0 : f ≠ 0) :
    f.toPolynomial.natDegree = (p ^ n) ^ f.natDegree := by
  convert congr(Finset.max' $(f.toPolynomial_support_eq_map hp hn) ?_)
  · rw [← Polynomial.natDegree_eq_support_max' (by simpa [hp, hn])]
  · simp [Finset.map_eq_image, natDegree_eq_support_max' h0,
      Finset.max'_image (pow_right_monotone (Nat.one_le_pow n p (by omega)))]
  · simp [Polynomial.support_nonempty, h0, hp, hn]
  · simp [nonempty_support_iff, h0]

theorem toPolynomial_derivative [CharP R p] (hp : 2 ≤ p) (hn : n ≠ 0) :
    f.toPolynomial.derivative = Polynomial.C (f.coeff 0) := by
  simp only [Polynomial.derivative, map_mul, map_natCast, Polynomial.sum_def, LinearMap.coe_mk,
    AddHom.coe_mk]
  rw [Finset.sum_eq_single 1]
  · simp [hn, hp]
  · aesop (add norm toPolynomial_support_eq_map)
  · aesop

variable [Fact (Nat.Prime p)]

lemma eval₂_eq_toPolynomial {S : Type*} [CommSemiring S] (h : R →+* S) [CharP S p]
    [RingFrobData S p n] (x : S) : eval₂ h x f = f.toPolynomial.eval₂ h x := by
  simp only [eval₂, sum_def, toPolynomial, Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul,
    Polynomial.eval₂_C, Polynomial.eval₂_X_pow]
  congr; ext n
  rw [φ_iterate_apply n x, RingFrobData.smul_apply, show toAdd (ofAdd n) = n from rfl]

lemma eval_eq_toPolynomial [CharP R p] (x : R) :
    eval x g = g.toPolynomial.eval x := by
  simp only [eval, Polynomial.eval, eval₂_eq_toPolynomial]

@[simp]
theorem toPolynomial_eval₂_add' {S : Type*} [CommSemiring S] (h : R →+* S) [CharP S p]
    [RingFrobData S p n] (x y : S) :
    f.toPolynomial.eval₂ h (x + y) = f.toPolynomial.eval₂ h x+ f.toPolynomial.eval₂ h y := by
  simp only [← f.eval₂_eq_toPolynomial h, eval₂_add']

@[simp]
theorem toPolynomial_eval_add' [CharP R p] (r s : R) :
    f.toPolynomial.eval (r + s) = f.toPolynomial.eval r + f.toPolynomial.eval s := by
  simp only [← eval_eq_toPolynomial, eval_add']

end SkewPolynomial
