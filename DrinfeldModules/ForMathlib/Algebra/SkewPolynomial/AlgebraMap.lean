/-
Copyright (c) 2025 María Inés de Frutos-Fernández, Xavier Généreux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: María Inés de Frutos-Fernández, Xavier Généreux
-/
import Mathlib.Algebra.Algebra.Pi
import Mathlib.Algebra.Algebra.Prod
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Algebra.Algebra.Tower
import DrinfeldModules.ForMathlib.Algebra.SkewPolynomial.Basic
import DrinfeldModules.ForMathlib.Algebra.SkewPolynomial.Coeff
import DrinfeldModules.ForMathlib.Algebra.SkewPolynomial.Degree.Definitions
import DrinfeldModules.ForMathlib.Algebra.SkewPolynomial.Degree.Domain
import DrinfeldModules.ForMathlib.Algebra.SkewPolynomial.Degree.Operations
import DrinfeldModules.ForMathlib.Algebra.SkewPolynomial.Degree.Support
import DrinfeldModules.ForMathlib.Algebra.SkewPolynomial.Degree.Units
--import Mathlib.Algebra.Polynomial.Eval.Algebra
--import Mathlib.Algebra.Polynomial.Eval.Degree
import DrinfeldModules.ForMathlib.Algebra.SkewPolynomial.Eval.Coeff
import DrinfeldModules.ForMathlib.Algebra.SkewPolynomial.Monomial

/-!
# Theory of univariate polynomials

TODO: rewrite docs

We show that `SkewPolynomial A` is an R-algebra when `A` is an R-algebra.
We promote `eval₂` to an algebra hom in `aeval`.

## Main definitions

- `Polynomial.aeval`: given a valuation `x` of the variable in an `R`-algebra `A`, `aeval R A x` is
the unique `R`-algebra homomorphism from `SkewPolynomial R` to `A` sending `X` to `x`.

- `Polynomial.mapAlgHom` : given `φ : S →ₐ[R] S'`, `mapAlgHom φ` applies `φ` on the
coefficients of a polynomial in `SkewPolynomial S`.

-/

set_option autoImplicit false -- DO NOT DELETE BEFORE PRing

--assert_not_exists Ideal

noncomputable section

open Finset

open SkewPolynomial

namespace SkewPolynomial

universe u v w z

variable {R : Type u} {S : Type v} {T : Type w} {A : Type z} {A' B : Type*} {a b : R} {n : ℕ}

section CommSemiring

variable [CommSemiring R] [Semiring A] [MulSemiringAction (Multiplicative ℕ) A]
  [Algebra R A] [SMulCommClass (Multiplicative ℕ) R A] [Semiring B] [Algebra R B]
  {p q r : SkewPolynomial R}

instance instAlgebra : Algebra R (SkewPolynomial A) :=
  SkewMonoidAlgebra.instAlgebraOfSMulCommClass

@[simp]
theorem algebraMap_apply (r : R) : algebraMap R (SkewPolynomial A) r = C (algebraMap R A r) := rfl

/-- When we have `[CommSemiring R]`, the function `C` is the same as
  `algebraMap R (SkewPolynomial R)`.

(But note that `C` is defined when `R` is not necessarily commutative, in which case
`algebraMap` is not available.)

-- NOTE: This requires `SkewPolynomial R` to be commutative (so only applies in the trivial case).
-/
theorem C_eq_algebraMap [MulSemiringAction (Multiplicative ℕ) R]
    [SMulCommClass (Multiplicative ℕ) R R] (r : R) :  C r = algebraMap R (SkewPolynomial R) r :=
  rfl

@[simp]
theorem algebraMap_eq [MulSemiringAction (Multiplicative ℕ) R]
    [SMulCommClass (Multiplicative ℕ) R R] :
    algebraMap R (SkewPolynomial R) = CRingHom := rfl

/-- `SkewPolynomial.C` as an `AlgHom`. -/
@[simps! apply]
def CAlgHom : A →ₐ[R] (SkewPolynomial A) where
  toRingHom := CRingHom
  commutes' _ := rfl

/-- Extensionality lemma for algebra maps out of `A'[X]` over a smaller base ring than `A'`
-/
@[ext 1100]
theorem algHom_ext' {f g : (SkewPolynomial A) →ₐ[R] B}
    (hC : f.comp CAlgHom = g.comp CAlgHom)
    (hX : f X = g X) : f = g :=
  AlgHom.coe_ringHom_injective (ringHom_ext' (congr_arg AlgHom.toRingHom hC) hX)

instance subalgebraNontrivial [Nontrivial A] : Nontrivial (Subalgebra R (SkewPolynomial A)) :=
  ⟨⟨⊥, ⊤, by
      rw [Ne, SetLike.ext_iff, not_forall]
      refine ⟨X, ?_⟩
      simp only [Algebra.mem_bot, not_exists, Set.mem_range, iff_true, Algebra.mem_top,
        algebraMap_apply]
      intro x
      rw [ext_iff, not_forall]
      refine ⟨1, ?_⟩
      simp⟩⟩

@[simp]
theorem algHom_eval₂_algebraMap {R A B : Type*} [CommSemiring R] [Semiring A] [Semiring B]
    [MulSemiringAction (Multiplicative ℕ) A] [MulSemiringAction (Multiplicative ℕ) B]
    [Algebra R A] [Algebra R B] (p : (SkewPolynomial R)) (f : A →ₐ[R] B) (a : A) :
    f (eval₂ (algebraMap R A) a p) = eval₂ (algebraMap R B) (f a) p := by
  simp only [eval₂_eq_sum, sum_def]
  simp only [map_sum, map_mul, map_pow, AlgHom.commutes]
  sorry

-- TODO : Assumes commutativity of SkewPolynomial R; do we want to keep it?
@[simp]
theorem eval₂_algebraMap_X {R A : Type*} [CommSemiring R] [MulSemiringAction (Multiplicative ℕ) R]
    [SMulCommClass (Multiplicative ℕ) R R] [Semiring A] [Algebra R A]
    [MulSemiringAction (Multiplicative ℕ) A] (p : (SkewPolynomial R))
    (f : (SkewPolynomial R) →ₐ[R] A) : eval₂ (algebraMap R A) (f X) p = f p := by
  conv_rhs => rw [← SkewPolynomial.sum_C_mul_X_pow_eq p]
  simp only [eval₂_eq_sum, sum_def]
  simp only [map_sum, map_mul, map_pow]
  simp [C_eq_algebraMap, -algebraMap_eq, -algebraMap_apply]
  sorry

-- these used to be about `algebraMap ℤ R`, but now the simp-normal form is `Int.castRingHom R`.
@[simp]
theorem ringHom_eval₂_intCastRingHom {R S : Type*} [Ring R] [MulSemiringAction (Multiplicative ℕ) R]
  [Ring S] [MulSemiringAction (Multiplicative ℕ) S] (p : SkewPolynomial ℤ)
    (f : R →+* S) (r : R) : f (eval₂ (Int.castRingHom R) r p) = eval₂ (Int.castRingHom S) (f r) p :=
  algHom_eval₂_algebraMap p f.toIntAlgHom r

end CommSemiring

section aeval

variable [CommSemiring R] [Semiring A] [CommSemiring A'] [Semiring B]
variable [Algebra R A] [Algebra R B]
variable {p q : SkewPolynomial R} (x : A)

theorem comp_neg_X_comp_neg_X {R : Type*} [CommRing R] [Nontrivial R]
    [MulSemiringAction (Multiplicative ℕ) R] (p : SkewPolynomial R) :
    (p.comp (-X)).comp (-X) = p := by
  classical
  have h1 (n : ℕ) : (-1 : SkewPolynomial R)^n = C ((-1) ^ n) := by simp [← CRingHom_eq_C]
  simp only [comp_eq_sum_left]
  ext n
  sorry
  /- simp only [neg_pow X, ← mul_assoc, coeff_sum, h1, ← CRingHom_eq_C, ← map_mul]
  simp only [CRingHom_eq_C, sum_def, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero,
    finset_sum_coeff, sum_ite_eq, mem_support_iff, ne_eq, ite_not, ite_mul, zero_mul,
    ite_eq_left_iff, mul_neg_one_pow_eq_zero_iff, _root_.not_imp_self]
  split_ifs with h0
  · exact h0.symm
  · simp [mul_assoc, ← pow_add] -/

section Semiring

variable [Semiring S] {f : R →+* S}

theorem isRoot_of_eval₂_map_eq_zero [Nontrivial R] [Nontrivial S]
    [MulSemiringAction (Multiplicative ℕ) R] [MulSemiringAction (Multiplicative ℕ) S]
    [MulActionHomClass (R →+* S) (Multiplicative ℕ) R S] (hf : Function.Injective f) {r : R} :
    eval₂ f (f r) p = 0 → p.IsRoot r := by
  intro h
  apply hf
  rw [← eval₂_hom, h, f.map_zero]

end Semiring

section CommSemiring

/- open LinearMap TensorProduct in
lemma X_pow_smul_rTensor_monomial [CommSemiring S] [MulSemiringAction (Multiplicative ℕ) S]
    [Algebra R S] {N : Type*}
    [AddCommMonoid N] [Module R N] (k : ℕ) (sn : S ⊗[R] N) :
      X (R := S) ^ k • (LinearMap.rTensor N ((monomial 0).restrictScalars R)) sn =
        (LinearMap.rTensor N ((monomial k).restrictScalars R)) sn := by
    induction sn using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp [hx, hy]
    | tmul s n =>
      simp only [rTensor_tmul, coe_restrictScalars, monomial_zero_left]
      rw [smul_tmul', smul_eq_mul, mul_comm, C_mul_X_pow_eq_monomial] -/


end CommSemiring

section CommRing

variable [CommRing S] {f : R →+* S}

theorem dvd_term_of_dvd_eval_of_dvd_terms [MulSemiringAction (Multiplicative ℕ) S] {z p : S}
    {f : SkewPolynomial S} (i : ℕ)
    (dvd_eval : p ∣ f.eval z)
    (dvd_terms : ∀ j ≠ i, p ∣ f.coeff j * z ^ j) : p ∣ f.coeff i * z ^ i := by
  by_cases hi : i ∈ f.support
  · rw [eval, eval₂_eq_sum, sum_def] at dvd_eval
    sorry
    /- rw [← Finset.insert_erase hi, Finset.sum_insert (Finset.notMem_erase _ _)] at dvd_eval
    refine (dvd_add_left ?_).mp dvd_eval
    apply Finset.dvd_sum
    intro j hj
    exact dvd_terms j (Finset.ne_of_mem_erase hj) -/
  · convert dvd_zero p
    rw [notMem_support_iff] at hi
    simp [hi]

theorem dvd_term_of_isRoot_of_dvd_terms [MulSemiringAction (Multiplicative ℕ) S] {r p : S}
    {f : SkewPolynomial S} (i : ℕ) (hr : f.IsRoot r) (h : ∀ j ≠ i, p ∣ f.coeff j * r ^ j) :
    p ∣ f.coeff i * r ^ i :=
  dvd_term_of_dvd_eval_of_dvd_terms i (Eq.symm hr ▸ dvd_zero p) h

end CommRing

end aeval

section CommRing
variable [CommRing R] [Nontrivial R] [MulSemiringAction (Multiplicative ℕ) R]
  {p : SkewPolynomial R} {t : R}

lemma comp_X_add_C_eq_zero_iff : p.comp (X + C t) = 0 ↔ p = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, zero_comp]⟩
  --simp only [comp, eval₂_def, sum_def] at h
  --rw [← leadingCoeff_eq_zero] at h ⊢
  --rw [leadingCoeff_eq_zero_iff_deg_eq_bot] at h ⊢
  simp only [← degree_eq_bot] at h ⊢
  simp only [comp, eval₂_def] at h
  simp at h
  sorry

lemma comp_X_add_C_ne_zero_iff : p.comp (X + C t) ≠ 0 ↔ p ≠ 0 := comp_X_add_C_eq_zero_iff.not

lemma dvd_comp_C_mul_X_add_C_iff (p q : SkewPolynomial R) (a b : R) [Invertible a] :
    p ∣ q.comp (C a * X + C b) ↔ p.comp (C ⅟a * (X - C b)) ∣ q := by
  sorry/- convert map_dvd_iff <| algEquivCMulXAddC a b using 2
  simp [← comp_eq_aeval, comp_assoc, ← mul_assoc, ← C_mul] -/

lemma dvd_comp_X_sub_C_iff (p q : SkewPolynomial R) (a : R) :
    p ∣ q.comp (X - C a) ↔ p.comp (X + C a) ∣ q := by
  let _ := invertibleOne (α := R)
  sorry --simpa using dvd_comp_C_mul_X_add_C_iff p q 1 (-a)

lemma dvd_comp_X_add_C_iff (p q : SkewPolynomial R) (a : R) :
    p ∣ q.comp (X + C a) ↔ p.comp (X - C a) ∣ q := by
  simpa using dvd_comp_X_sub_C_iff p q (-a)

lemma dvd_comp_neg_X_iff (p q : SkewPolynomial R) : p ∣ q.comp (-X) ↔ p.comp (-X) ∣ q := by
  let _ := invertibleOne (α := R)
  let _ := invertibleNeg (R := R) 1
  sorry --simpa using dvd_comp_C_mul_X_add_C_iff p q (-1) 0

variable [IsDomain R]

lemma units_coeff_zero_smul (c : (SkewPolynomial R)ˣ) (p : SkewPolynomial R) :
    (c : SkewPolynomial R).coeff 0 • p = c * p := by
  sorry --rw [← Polynomial.C_mul', ← Polynomial.eq_C_of_degree_eq_zero (degree_coe_units c)]

end CommRing

section CommSemiring

variable [CommSemiring R] [MulSemiringAction (Multiplicative ℕ) R] {a p : SkewPolynomial R}

theorem eq_zero_of_mul_eq_zero_of_smul (P : SkewPolynomial R) (h : ∀ r : R, r • P = 0 → r = 0)
    (Q : SkewPolynomial R) (hQ : P * Q = 0) : Q = 0 := by
  sorry
  /- suffices ∀ i, P.coeff i • Q = 0 by
    rw [← leadingCoeff_eq_zero]
    apply h
    simpa [ext_iff, mul_comm Q.leadingCoeff] using fun i ↦ congr_arg (·.coeff Q.natDegree) (this i)
  apply Nat.strong_decreasing_induction
  · use P.natDegree
    intro i hi
    rw [coeff_eq_zero_of_natDegree_lt hi, zero_smul]
  intro l IH
  obtain _ | hl := (natDegree_smul_le (P.coeff l) Q).lt_or_eq
  · apply eq_zero_of_mul_eq_zero_of_smul _ h (P.coeff l • Q)
    sorry --rw [smul_eq_C_mul, mul_left_comm, hQ, mul_zero]
  suffices P.coeff l * Q.leadingCoeff = 0 by
    rwa [← leadingCoeff_eq_zero, ← coeff_natDegree, coeff_smul, hl, coeff_natDegree, smul_eq_mul]
  let m := Q.natDegree
  suffices (P * Q).coeff (l + m) = P.coeff l * Q.leadingCoeff by rw [← this, hQ, coeff_zero]
  rw [coeff_mul] -/
  /- apply Finset.sum_eq_single (l, m) _ (by simp)
  simp only [Finset.mem_antidiagonal, ne_eq, Prod.forall, Prod.mk.injEq, not_and]
  intro i j hij H
  obtain hi | rfl | hi := lt_trichotomy i l
  · have hj : m < j := by omega
    rw [coeff_eq_zero_of_natDegree_lt hj, mul_zero]
  · sorry --lia
  · rw [← coeff_C_mul, ← smul_eq_C_mul, IH _ hi, coeff_zero] -/
 --termination_by Q.natDegree

open nonZeroDivisors

/-- *McCoy theorem*: a polynomial `P : SkewPolynomial R` is a zerodivisor if and only if there is `a : R`
such that `a ≠ 0` and `a • P = 0`. -/
theorem notMem_nonZeroDivisors_iff {P : SkewPolynomial R} :
    P ∉ (SkewPolynomial R)⁰ ↔ ∃ a : R, a ≠ 0 ∧ a • P = 0 := by
  sorry
  /- refine ⟨fun hP ↦ ?_, fun ⟨a, ha, h⟩ h1 ↦ ha <| C_eq_zero.1 <| (h1.2 _) <| smul_eq_C_mul a ▸ h⟩
  by_contra! h
  obtain ⟨Q, hQ⟩ := notMem_nonZeroDivisors_iff_right.1 hP
  refine hQ.2 (eq_zero_of_mul_eq_zero_of_smul P (fun a ha ↦ ?_) Q (mul_comm P _ ▸ hQ.1))
  contrapose! ha
  exact h a ha -/

@[deprecated (since := "2025-05-24")] alias nmem_nonZeroDivisors_iff := notMem_nonZeroDivisors_iff

protected lemma mem_nonZeroDivisors_iff {P : SkewPolynomial R} :
    P ∈ (SkewPolynomial R)⁰ ↔ ∀ a : R, a • P = 0 → a = 0 := by
  simpa [not_imp_not] using (notMem_nonZeroDivisors_iff (P := P)).not

lemma mem_nonzeroDivisors_of_coeff_mem {p : SkewPolynomial R} (n : ℕ) (hp : p.coeff n ∈ R⁰) :
    p ∈ (SkewPolynomial R)⁰ :=
  SkewPolynomial.mem_nonZeroDivisors_iff.mpr fun r hr ↦ hp.2 _ (by simpa using congr(coeff $hr n))

lemma X_mem_nonzeroDivisors : X ∈ (SkewPolynomial R)⁰ :=
  mem_nonzeroDivisors_of_coeff_mem 1 (by simp [one_mem])

end CommSemiring

end SkewPolynomial
