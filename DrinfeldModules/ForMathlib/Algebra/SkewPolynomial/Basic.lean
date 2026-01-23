/-
Copyright (c) 2025 María Inés de Frutos-Fernández, Xavier Généreux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: María Inés de Frutos-Fernández, Xavier Généreux
-/
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.SkewMonoidAlgebra.Basic
import Mathlib.Algebra.SkewMonoidAlgebra.Lift
import Mathlib.Algebra.SkewMonoidAlgebra.Single
import Mathlib.Algebra.SkewMonoidAlgebra.Support
import Mathlib.Algebra.SkewPolynomial.Basic
/-!
# Univariate skew polynomials

Given a ring `R` and an action of `Multiplicative ℕ` on `R` the skew polynomials over `R`
are $$\sum_{i= 0}^n a_iX^n, n\geq 0, a_i\in R$$.

The addition is the usual addition of polynomials
$$\sum_{i= 0}^n a_iX^n + \sum_{i= 0}^n b_iX^n= \sum_{i= 0}^n (a_i + b_i)X^n.$$

Finally, given $1 \in \mathbb{Nat}$, we introduce special notation so that
$(\text{ofAdd} 1) \cdot a = \varphi(a)$. The multiplication is determined by
$$Xa = \varphi (a)X$$
by extending it to all polynomials in the obvious way.


Skew polynomials are represented as `SkewMonoidAlgebra R (Multiplicative ℕ)`,
where `R` is usually at least a Semiring.
In this file, we define `SkewPolynomial`, provide basic instances, and prove an `ext` lemma.

## Notation

We introduce the notation `φ` to denote the action of `1` on `R`. With this notation
`φ^[n](a) = (ofAdd n) • a`, see `φ_iterate_apply`.

## Implementation notes

The implementation uses `Muliplicative ℕ` instead of `ℕ` and some notion of `AddSkewMonoidAlgebra`
like the current implementation of `Polynomials` in Mathlib.
This decision was made for two reasons:
  (1) To not have to create two essentially equivalent notions of skew monoid algebras -
  one additive and one multiplicative
  (2) Because we use the type class `MulSemiringAction` to specify the properties the action
  needs to respects for associativity. There are no version of this that uses an acting
  `AddMonoid M` and so we need to use `Multiplicative ℕ` for the action anyways.

For associativity to hold, there should be an instance of `MulSemiringAction (Multiplicative ℕ) R`
present in the context. For example, in the context of $\mathbb{F}_q$-linear polynomials,
this can be the $q$-th Frobenius endomorphism - so $\varphi(a) = a^q$.


## Reference

The definition is inspired of [Add Papikian ref in `docs/references.bib`].
-/

set_option autoImplicit false -- DO NOT DELETE BEFORE PRing

noncomputable section

/- WIP:
These following lemmas are missing from SkewMonoidAlgebra :
- Finsupp.support_single_ne_zero
- Finsupp.support_single_subset
- Finsupp.single_left_inj
- Finsupp.support_neg
-/
open Function Multiplicative SkewMonoidAlgebra


namespace SkewPolynomial
universe u
variable {R : Type u} {a b : R} {m n : ℕ}

section Semiring
variable [Semiring R] {p q : SkewPolynomial R}


/- This section presents adapted lemmas from `SkewMonoidAlgebra`. In particular,
these lemmas quantify/take argument over `ℕ` as oposed to `Multiplicative ℕ`.
This make them more easily usable for the user.-/
section SkewPolynomial

open SkewPolynomial Multiplicative

/-- coeff p n is the coefficient of X^n in p -/
def coeff (p : SkewPolynomial R) : ℕ → R := fun n ↦ (SkewMonoidAlgebra.coeff p (ofAdd n))

@[simp]
theorem mem_support_iff : n ∈ p.support ↔ p.coeff n ≠ 0 := by
  simp [support, coeff]

theorem notMem_support_iff : n ∉ p.support ↔ p.coeff n = 0 := by simp

-- MI: We should define `SkewPolynomial.sum` rather than using `SkewMonoidAlgebra.sum` by
-- abusing defeq (also, note that we defined `SkewPolynomial.support` as a `Finset ℕ`, not
-- as a `Finset (Multiplicative ℕ)`.

/-- Summing the values of a function applied to the coefficients of a polynomial -/
def sum {S : Type*} [AddCommMonoid S] (p : SkewPolynomial R) (f : ℕ → R → S) : S :=
  SkewMonoidAlgebra.sum p (fun n r ↦ f (toAdd n : ℕ) r)

/- -- We could instead define it like this directly (like for `Polynomial`).
def sum {S : Type*} [AddCommMonoid S] (p : SkewPolynomial R) (f : ℕ → R → S) : S :=
  ∑ n ∈ p.support, f n (p.coeff n) -/

theorem sum_def' {S : Type*} [AddCommMonoid S] (p : SkewPolynomial R) (f : ℕ → R → S) :
    p.sum f = SkewMonoidAlgebra.sum p (fun n r ↦ f (toAdd n : ℕ) r) :=
  rfl

-- MI: The proof abuses definitional equality (could be avoided).
theorem sum_def {S : Type*} [AddCommMonoid S] (p : SkewPolynomial R) (f : ℕ → R → S) :
    p.sum f = ∑ n ∈ p.support, f n (p.coeff n) := by
  simp only [sum_def', SkewMonoidAlgebra.sum_def, Finsupp.sum, toFinsupp_apply]
  congr
  rw [eq_comm]
  --see support_to_SkewMonoidAlgebra below
  ext n
  simp only [mem_support_iff, ne_eq, Finsupp.mem_support_iff, toFinsupp_apply, coeff]
  rfl

-- MI: I don't like abusing defeq here either, but I don't think it is avoidable, given how we
-- defined the multiplication on `SkewPolynomial`.
theorem mul_def {f g : SkewPolynomial R} [MulSemiringAction (Multiplicative ℕ) R] : f * g =
    f.sum fun (a₁ : ℕ) b₁ => g.sum fun (a₂ : ℕ) b₂ => monomial (a₁ + a₂) (b₁ * (φ^[a₁] b₂)) := by
  simp_rw [φ_iterate_apply]
  rfl

@[simp]
theorem sum_monomial_index {N} [AddCommMonoid N] {n : ℕ} {b : R} {h : ℕ → R → N}
    (h_zero : h n 0 = 0) : (monomial n b).sum h = h n b :=
  SkewMonoidAlgebra.sum_single_index h_zero

/- Note: the proof "rw [sum_sum_index] <;> aesop" complains about termination.-/
theorem sum_sum_index {R' P : Type*} [AddCommMonoid P] [Semiring R']
    {f : SkewPolynomial R} {g : ℕ → R → SkewPolynomial R'} {h : ℕ → R' → P}
    (h_zero : ∀ (a : ℕ), h a 0 = 0)
    (h_add : ∀ (a : ℕ) (b₁ b₂ : R'), h a (b₁ + b₂) = h a b₁ + h a b₂) :
    sum (sum f g) h = sum f fun (a : ℕ) (b : R) => sum (g a b) h := by
  simp only [sum_def']
  rw [SkewMonoidAlgebra.sum_def, toFinsupp_sum', Finsupp.sum_sum_index (fun a ↦ h_zero (toAdd a))
    (fun n ↦ h_add (toAdd n))]
  simp only [SkewMonoidAlgebra.sum_def]

@[simp]
theorem sum_zero {N : Type*} [AddCommMonoid N] {f : SkewPolynomial R} :
    (f.sum fun (_ : ℕ) _ => (0 : N)) = 0 :=
  SkewMonoidAlgebra.sum_zero

theorem sum_monomial (f : SkewPolynomial R) :
    f.sum (fun (a : ℕ) ↦ monomial a) = f := SkewMonoidAlgebra.sum_single _

theorem monomial_injective (n : ℕ) : Function.Injective (monomial n : R → SkewPolynomial R) := by
  intro a b h
  simp only [monomial_def] at h
  rw [← toFinsupp_inj] at h
  simp only [toFinsupp_single, Finsupp.single_eq_single_iff] at h
  rcases h with (⟨_, h⟩ | ⟨ha, hb⟩)
  · exact h
  · rw [ha, hb]

@[simp]
theorem monomial_eq_zero_iff (t : R) (n : ℕ) : monomial n t = 0 ↔ t = 0 :=
  LinearMap.map_eq_zero_iff _ (SkewPolynomial.monomial_injective n)

theorem monomial_eq_monomial_iff {m n : ℕ} {a b : R} :
    monomial m a = monomial n b ↔ m = n ∧ a = b ∨ a = 0 ∧ b = 0 := by
  rw [← Finsupp.single_eq_single_iff m n a b]
  simp only [monomial_def, ← toFinsupp_single, toFinsupp_inj]
  rfl -- abuses ℕ ≃ Multiplicative ℕ

end SkewPolynomial

section Constant

/-- `C a` is the constant SkewPolynomial `a`. `C` is provided as a ring homomorphism. -/
def C : R →+ SkewPolynomial R := SkewMonoidAlgebra.singleAddHom 1

@[simp] lemma monomial_zero_left (a : R) : monomial 0 a = C a := rfl

lemma C_0 : C (0 : R) = 0 := single_zero _

lemma C_add : C (a + b) = C a + C b := C.map_add a b

@[simp]
lemma sum_C_index {a} {β} [AddCommMonoid β] {f : ℕ → R → β} (h : f 0 0 = 0) :
  (C a).sum f = f 0 a := sum_single_index h

section RingHom

variable [MulSemiringAction (Multiplicative ℕ) R]

/-- `C a` is the constant SkewPolynomial `a`. `C` is provided as a ring homomorphism. -/
def CRingHom : R →+* SkewPolynomial R := SkewMonoidAlgebra.singleOneRingHom

lemma CRingHom_eq_C : CRingHom a = C a := rfl

lemma C_1 : C (1 : R) = 1 := rfl

lemma C_mul : C (a * b) = C a * C b := CRingHom.map_mul a b

lemma C_pow : C (a ^ n) = C a ^ n := CRingHom.map_pow a n

lemma C_eq_natCast (n : ℕ) : C (n : R) = (n : SkewPolynomial R) := map_natCast CRingHom n

@[simp]
theorem C_mul_monomial : C a * monomial n b = monomial n (a * b) := by
  simp [← monomial_zero_left, monomial_mul_monomial, zero_add]

@[simp]
theorem monomial_mul_C : monomial n a * C b = monomial n (a * (⇑φ)^[n] b) := by
  simp [← monomial_zero_left, monomial_mul_monomial, add_zero]

end RingHom

end Constant

section Variable

/-- `X` is the SkewPolynomial variable (aka indeterminate). -/
def X : SkewPolynomial R := monomial 1 1

lemma monomial_one_one_eq_X : monomial 1 (1 : R) = X := rfl

variable [MulSemiringAction (Multiplicative ℕ) R]

lemma monomial_one_right_eq_X_pow (n : ℕ) : monomial n (1 : R) = X^n := by
  induction n with
  | zero      => simp only [monomial_zero_left, ← CRingHom_eq_C, map_one, pow_zero]
  | succ n ih =>
    rw [pow_succ', ←ih, ←monomial_one_one_eq_X, monomial_mul_monomial]
    simp only [iterate_map_one, mul_one, add_comm]

lemma X_mul : X * p = sum p (fun a b ↦ monomial a (φ b)) * X := by
  simp only [X, mul_def]
  rw [sum_monomial_index]
  simp only [one_mul]
  rw [sum_sum_index]
  all_goals congr
  · simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq,
      iterate_map_zero, mul_zero, map_zero, sum_monomial_index, iterate_map_one, mul_one]
    funext; rw [add_comm]
  · simp only [zero_mul, map_zero, sum_zero, forall_const]
  · simp only [iterate_map_zero, mul_zero, map_zero, sum_monomial_index, iterate_map_one, mul_one,
      map_add, forall_const]
  simp only [zero_mul, map_zero, sum_zero]

lemma X_pow_mul {n : ℕ} : X^n * p = sum p (fun (a : ℕ) b ↦ monomial a (φ^[n] b)) * X^n := by
  induction n generalizing p with
  | zero      => simp only [pow_zero, one_mul, Function.iterate_zero, id_eq, sum_monomial, mul_one]
  | succ n ih =>
    conv_lhs => { rw [pow_succ] }
    rw [mul_assoc, X_mul, ← mul_assoc, ih, mul_assoc, ←pow_succ, sum_sum_index]
    · congr! with a b
      simp only [MulSemiringAction.toRingHom_apply, iterate_map_zero, map_zero, sum_monomial_index,
        Function.iterate_succ, Function.comp_apply]
    · simp only [iterate_map_zero, map_zero, forall_const]
    · simp only [iterate_map_add, map_add, forall_const]

@[simp]
lemma monomial_mul_X (n : ℕ) (r : R) : monomial n r * X = monomial (n+1) r := by
  erw [monomial_mul_monomial, iterate_map_one, mul_one]

@[simp]
lemma monomial_mul_X_pow (n : ℕ) (r : R) (k : ℕ) : monomial n r * X^k = monomial (n+k) r := by
  induction k with
  | zero      => simp only [pow_zero, mul_one, add_zero]
  | succ n ih => simp only [pow_succ, ← mul_assoc, ih, monomial_mul_X, add_assoc]

@[simp]
lemma X_mul_monomial (n : ℕ) (r : R) : X * monomial n r = monomial (n+1) (φ r) := by
  rw [X_mul]
  simp only [map_zero, sum_monomial_index, monomial_mul_X]

@[simp]
lemma X_pow_mul_monomial (k n : ℕ) (r : R) : X^k * monomial n r = monomial (n+k) (φ^[k] r) := by
  rw [X_pow_mul]
  simp only [iterate_map_zero, map_zero, sum_monomial_index, monomial_mul_X_pow]

end Variable

section Coefficient

lemma coeff_monomial : coeff (monomial n a) m = if n = m then a else 0 :=
  SkewMonoidAlgebra.coeff_single_apply

@[simp] lemma coeff_zero (n : ℕ) : coeff (0 : SkewPolynomial R) n = 0 := rfl

@[simp] lemma coeff_one_zero [MulSemiringAction (Multiplicative ℕ) R] :
    coeff (1 : SkewPolynomial R) 0 = 1 := coeff_monomial

lemma coeff_one [MulSemiringAction (Multiplicative ℕ) R] (n : ℕ) :
    coeff (1 : SkewPolynomial R) n = if 0 = n then 1 else 0 := by
  have : (1 : SkewPolynomial R) = monomial 0 1 := by simp [← CRingHom_eq_C]
  rw [this, coeff_monomial]

@[simp] lemma coeff_X_one : coeff (X : SkewPolynomial R) 1 = 1 := coeff_monomial

@[simp] lemma coeff_X_zero : coeff (X : SkewPolynomial R) 0 = 0 := coeff_monomial

@[simp] lemma coeff_monomial_succ : coeff (monomial (n+1) a) 0 = 0 :=
by simp [coeff_monomial]

lemma coeff_X : coeff (X : SkewPolynomial R) n = if 1 = n then 1 else 0 := coeff_monomial

lemma coeff_X_of_ne_one {n : ℕ} (hn : n ≠ 1) : coeff (X : SkewPolynomial R) n = 0 :=
by rw [coeff_X, if_neg hn.symm]

lemma coeff_C : coeff (C a) n = ite (n = 0) a 0 := by
convert coeff_monomial using 2; simp [eq_comm]

@[simp] lemma coeff_C_zero : coeff (C a) 0 = a := coeff_monomial

lemma coeff_C_ne_zero (h : n ≠ 0) : (C a).coeff n = 0 :=
by rw [coeff_C, if_neg h]

@[simp]
lemma coeff_C_succ {r : R} {n : ℕ} : coeff (C r) (n + 1) = 0 := by simp [coeff_C]

@[simp]
theorem coeff_natCast_ite [MulSemiringAction (Multiplicative ℕ) R] :
    (Nat.cast m : SkewPolynomial R).coeff n = ite (n = 0) m 0 := by
  simp only [← C_eq_natCast, coeff_C, Nat.cast_ite, Nat.cast_zero]

@[simp]
theorem coeff_ofNat_zero [MulSemiringAction (Multiplicative ℕ) R] (a : ℕ) [a.AtLeastTwo] :
    coeff (ofNat(a) : SkewPolynomial R) 0 = ofNat(a) := by simp [OfNat.ofNat]

@[simp]
theorem coeff_ofNat_succ [MulSemiringAction (Multiplicative ℕ) R] (a n : ℕ) [h : a.AtLeastTwo] :
    coeff (ofNat(a) : SkewPolynomial R) (n + 1) = 0 := by
  rw [← Nat.cast_ofNat]
  simp [-Nat.cast_ofNat]

theorem C_mul_X_pow_eq_monomial [MulSemiringAction (Multiplicative ℕ) R] :
    ∀ {n : ℕ}, C a * X ^ n = monomial n a
  | 0 => mul_one _
  | n + 1 => by
    rw [pow_succ, ← mul_assoc, C_mul_X_pow_eq_monomial, X, monomial_mul_monomial,
      iterate_map_one, mul_one]

theorem C_mul_X_eq_monomial [MulSemiringAction (Multiplicative ℕ) R] : C a * X = monomial 1 a := by
  rw [← C_mul_X_pow_eq_monomial, pow_one]

theorem C_injective : Injective (C : R → SkewPolynomial R) :=
  monomial_injective 0

@[simp] lemma C_inj : C a = C b ↔ a = b :=
  ⟨fun h => coeff_C_zero.symm.trans (h.symm ▸ coeff_C_zero), congr_arg C⟩

@[simp] lemma C_eq_zero : C a = 0 ↔ a = 0 :=
  calc C a = 0 ↔ C a = C 0 := by rw [C_0]
    _ ↔ a = 0 := C_inj

variable [MulSemiringAction (Multiplicative ℕ) R]

theorem Nontrivial.of_polynomial_ne (h : p ≠ q) : Nontrivial R :=
⟨⟨0, 1, fun h01 : 0 = 1 ↦ h <|
    by rw [← mul_one p, ← mul_one q, ← C_1, ← h01, C_0, mul_zero, mul_zero] ⟩⟩

end Coefficient

theorem ext_iff {p q : SkewPolynomial R} : p = q ↔ ∀ n, coeff p n = coeff q n :=
  SkewMonoidAlgebra.ext_iff

@[ext] lemma ext {p q : SkewPolynomial R} : (∀ n, coeff p n = coeff q n) → p = q :=
  SkewMonoidAlgebra.ext

@[ext] lemma addHom_ext' {M : Type*} [AddMonoid M] {f g : SkewPolynomial R →+ M}
  (h : ∀ n, f.comp (monomial n).toAddMonoidHom = g.comp (monomial n).toAddMonoidHom) :
  f = g := SkewMonoidAlgebra.addHom_ext' h

lemma add_hom_ext {M : Type*} [AddMonoid M] {f g : SkewPolynomial R →+ M}
  (h : ∀ n a, f (monomial n a) = g (monomial n a)) :
  f = g := SkewMonoidAlgebra.addHom_ext h

@[ext] lemma lhom_ext' {M : Type*} [AddCommMonoid M] [Module R M] {f g : SkewPolynomial R →ₗ[R] M}
  (h : ∀ n, f.comp (monomial n) = g.comp (monomial n)) :
  f = g := SkewMonoidAlgebra.lhom_ext' h

-- this has the same content as the subsingleton
lemma eq_zero_of_eq_zero (h : (0 : R) = (1 : R)) (p : SkewPolynomial R) : p = 0 := by
  rw [←one_smul R p, ←h, zero_smul]

/-- Though `SkewPolynomial.support` is not defeq to `SkewMonoidAlgebra.support` we can
relate them using the following theorem. -/
theorem support_to_SkewMonoidAlgebra (p : SkewPolynomial R) :
    p.support = SkewMonoidAlgebra.support p := by
  aesop (add norm support)

lemma support_monomial (n) {a : R} (H : a ≠ 0) : (monomial n a).support = singleton n := by
  simpa [support_to_SkewMonoidAlgebra] using SkewMonoidAlgebra.support_single_ne_zero _ H

lemma support_monomial' (n) {a : R} : (monomial n a).support ⊆ singleton n := by
    simpa [support_to_SkewMonoidAlgebra] using  SkewMonoidAlgebra.support_single_subset

theorem support_C {a : R} (h : a ≠ 0) : (C a).support = singleton 0 :=
  support_monomial 0 h

theorem support_C_subset (a : R) : (C a).support ⊆ singleton 0 :=
  support_monomial' 0

theorem support_C_mul_X [MulSemiringAction (Multiplicative ℕ) R] {c : R} (h : c ≠ 0) :
    support (C c * X) = singleton 1 := by
  rw [C_mul_X_eq_monomial, support_monomial 1 h]

theorem support_C_mul_X' [MulSemiringAction (Multiplicative ℕ) R] (c : R) :
    support (C c * X) ⊆ singleton 1 := by
  simpa only [C_mul_X_eq_monomial] using support_monomial' 1

theorem support_C_mul_X_pow [MulSemiringAction (Multiplicative ℕ) R] (n : ℕ) {c : R} (h : c ≠ 0) :
    support (C c * X ^ n) = singleton n := by
  rw [C_mul_X_pow_eq_monomial, support_monomial n h]

theorem support_C_mul_X_pow' [MulSemiringAction (Multiplicative ℕ) R] (n : ℕ) (c : R) :
    support (C c * X ^ n) ⊆ singleton n := by
  simpa only [C_mul_X_pow_eq_monomial] using support_monomial' n

open Finset
theorem support_binomial' [MulSemiringAction (Multiplicative ℕ) R] (k m : ℕ) (x y : R) :
    support (C x * X ^ k + C y * X ^ m) ⊆ {k, m} :=
  support_add.trans
    (union_subset
      ((support_C_mul_X_pow' k x).trans (singleton_subset_iff.mpr (mem_insert_self k {m})))
      ((support_C_mul_X_pow' m y).trans
        (singleton_subset_iff.mpr (mem_insert_of_mem (mem_singleton_self m)))))

theorem support_trinomial' [MulSemiringAction (Multiplicative ℕ) R] (k m n : ℕ) (x y z : R) :
    support (C x * X ^ k + C y * X ^ m + C z * X ^ n) ⊆ {k, m, n} :=
  support_add.trans
    (union_subset
      (support_add.trans
        (union_subset
          ((support_C_mul_X_pow' k x).trans (singleton_subset_iff.mpr (mem_insert_self k {m, n})))
          ((support_C_mul_X_pow' m y).trans
            (singleton_subset_iff.mpr (mem_insert_of_mem (mem_insert_self m {n}))))))
      ((support_C_mul_X_pow' n z).trans
        (singleton_subset_iff.mpr (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self n))))))

lemma X_pow_eq_monomial (n) [MulSemiringAction (Multiplicative ℕ) R] :
    X ^ n = monomial n (1:R) := by
  induction n with
  | zero      => simp only [pow_zero, monomial_zero_left, ← CRingHom_eq_C, map_one]
  | succ n hn =>
    rw [pow_succ', hn, X, monomial_mul_monomial]
    simp only [add_comm, Function.iterate_one, MulSemiringAction.toRingHom_apply, smul_one, mul_one]

lemma smul_X_eq_monomial {n} [MulSemiringAction (Multiplicative ℕ) R] :
    a • X^n = monomial n (a : R) := by
  rw [eq_comm]
  calc monomial n a = monomial n (a * 1) := by simp only [mul_one]
    _ = monomial n (a • 1) := by simp_all only [mul_one, smul_eq_mul]
    _ = a • monomial n 1 := (SkewMonoidAlgebra.smul_single _ _ _).symm
    _ = a • X^n  := by rw [X_pow_eq_monomial]

lemma support_X_pow (H : ¬ (1:R) = 0) (n : ℕ) [MulSemiringAction (Multiplicative ℕ) R] :
    (X^n : SkewPolynomial R).support = singleton n := by
  convert support_monomial n H
  exact X_pow_eq_monomial n

lemma support_X_empty (H : (1:R)=0) : (X : SkewPolynomial R).support = ∅ := by
  rw [X, H, monomial_zero_right, support_zero]

lemma support_X (H : ¬ (1 : R) = 0) [MulSemiringAction (Multiplicative ℕ) R] :
    (X : SkewPolynomial R).support = singleton 1 := by
  rw [← pow_one X, support_X_pow H 1]

lemma monomial_left_inj {R : Type*} [Semiring R] {a : R} (ha : a ≠ 0) {i j : ℕ} :
    (monomial i a) = (monomial j a) ↔ i = j :=
  SkewMonoidAlgebra.single_left_inj ha

lemma nat_cast_mul {R : Type*} [Semiring R] (n : ℕ) (p : SkewPolynomial R)
    [MulSemiringAction (Multiplicative ℕ) R] : (n : SkewPolynomial R) * p = n • p :=
  (nsmul_eq_mul _ _).symm
section sum

theorem sum_eq_of_subset {S : Type*} [AddCommMonoid S] {p : SkewPolynomial R} (f : ℕ → R → S)
    (hf : ∀ i, f i 0 = 0) {s : Finset ℕ} (hs : p.support ⊆ s) :
    p.sum f = ∑ n ∈ s, f n (p.coeff n) := by
  rw [sum_def , Finset.sum_subset hs]
  intro _ _ hx
  simp only [mem_support_iff, ne_eq, not_not] at hx
  simp [hx, hf]

@[simp]
theorem sum_zero_index {S : Type*} [AddCommMonoid S] (f : ℕ → R → S) :
    (0 : SkewPolynomial R).sum f = 0 := by
  simp [sum]

-- the assumption `hf` is only necessary when the ring is trivial
@[simp]
theorem sum_X_index {S : Type*} [AddCommMonoid S] {f : ℕ → R → S} (hf : f 1 0 = 0) :
    (X : SkewPolynomial R).sum f = f 1 1 :=
  sum_monomial_index hf

theorem sum_add_index {S : Type*} [AddCommMonoid S] (p q : SkewPolynomial R) (f : ℕ → R → S)
    (hf : ∀ i, f i 0 = 0) (h_add : ∀ a b₁ b₂, f a (b₁ + b₂) = f a b₁ + f a b₂) :
    (p + q).sum f = p.sum f + q.sum f := by
  simp only [sum_def']
  exact SkewMonoidAlgebra.sum_add_index (fun n _ ↦ hf (toAdd n)) (fun n _ ↦ h_add (toAdd n))

theorem sum_add' {S : Type*} [AddCommMonoid S] (p : SkewPolynomial R) (f g : ℕ → R → S) :
    p.sum (f + g) = p.sum f + p.sum g := by simp [sum_def, Finset.sum_add_distrib]

theorem sum_add {S : Type*} [AddCommMonoid S] (p : SkewPolynomial R) (f g : ℕ → R → S) :
    (p.sum fun n x => f n x + g n x) = p.sum f + p.sum g :=
  sum_add' _ _ _

theorem sum_smul_index {S : Type*} [AddCommMonoid S] (p : SkewPolynomial R) (b : R) (f : ℕ → R → S)
    (hf : ∀ i, f i 0 = 0) : (b • p).sum f = p.sum fun n a => f n (b * a) :=
  Finsupp.sum_smul_index hf

theorem sum_smul_index' {S T : Type*} [DistribSMul T R] [AddCommMonoid S] (p : SkewPolynomial R) (b : T)
    (f : ℕ → R → S) (hf : ∀ i, f i 0 = 0) : (b • p).sum f = p.sum fun n a => f n (b • a) :=
  Finsupp.sum_smul_index' hf

protected theorem smul_sum {S T : Type*} [AddCommMonoid S] [DistribSMul T S] (p : SkewPolynomial R) (b : T)
    (f : ℕ → R → S) : b • p.sum f = p.sum fun n a => b • f n a :=
  Finsupp.smul_sum

end sum

end Semiring

section Ring

variable [Ring R] [MulSemiringAction (Multiplicative ℕ) R]

instance instRing : Ring (SkewPolynomial R) := SkewMonoidAlgebra.instRing

@[simp] lemma coeff_neg (p : SkewPolynomial R) (n : ℕ) : coeff (-p) n = -coeff p n := by
  simp_rw [← add_eq_zero_iff_eq_neg, coeff, ← coeff_add, neg_add_cancel,
    SkewMonoidAlgebra.coeff_zero]

@[simp]
lemma coeff_sub (p q : SkewPolynomial R) (n : ℕ) : coeff (p - q) n = coeff p n - coeff q n := by
  simp_rw [sub_eq_add_neg, ← coeff_neg, coeff, coeff_add _]

@[simp] lemma monomial_neg (n : ℕ) (a : R) : monomial n (-a) = -(monomial n a) := by
  rw [eq_neg_iff_add_eq_zero, ← monomial_add, neg_add_cancel, monomial_zero_right]

@[simp] lemma support_neg {p : SkewPolynomial R} : (-p).support = p.support := by
  simpa [support_to_SkewMonoidAlgebra] using SkewMonoidAlgebra.support_neg p

theorem monomial_sub (n : ℕ) : monomial n (a - b) = monomial n a - monomial n b := by
  rw [sub_eq_add_neg, monomial_add, monomial_neg, sub_eq_add_neg]

theorem C_eq_intCast (n : ℤ) : C (n : R) = n := by simp [← CRingHom_eq_C]

@[deprecated (since := "2024-04-17")]
alias C_eq_int_cast := C_eq_intCast

theorem C_neg : C (-a) = -C a :=
  RingHom.map_neg CRingHom a

theorem C_sub : C (a - b) = C a - C b :=
  RingHom.map_sub CRingHom a b

omit [MulSemiringAction (Multiplicative ℕ) R] in
theorem sum_neg {S : Type*} [Ring S] (p : SkewPolynomial R) (f : ℕ → R → S) :
    (p.sum fun n x => - f n x) = - p.sum f := by
  simp [sum_def, Finset.sum_neg_distrib]

omit [MulSemiringAction (Multiplicative ℕ) R] in
theorem sum_sub {S : Type*} [Ring S] (p : SkewPolynomial R) (f g : ℕ → R → S) :
    (p.sum fun n x => f n x - g n x) = p.sum f - p.sum g := by
  simp only [sub_eq_add_neg, sum_add, sum_neg]

end Ring

section NonzeroSemiring

variable [Semiring R] [Nontrivial R]

instance instNontrivial : Nontrivial (SkewPolynomial R) := SkewMonoidAlgebra.instNontrivialOfNonempty

lemma X_ne_zero : (X : SkewPolynomial R) ≠ 0 := mt (congr_arg (fun p ↦ coeff p 1)) (by simp)

end NonzeroSemiring

section erase

variable [Semiring R]

/-- `erase p n` is the polynomial `p` in which the `X^n` term has been erased. -/
def erase (n : ℕ) (p :  SkewPolynomial R) : SkewPolynomial R :=
  SkewMonoidAlgebra.erase (ofAdd n) p

@[simp]
theorem support_erase (p : SkewPolynomial R) (n : ℕ) :
    support (p.erase n) = (support p).erase (ofAdd n) := by
  simp [support_to_SkewMonoidAlgebra, erase]

theorem monomial_add_erase (p : SkewPolynomial R) (n : ℕ) :
    monomial n (coeff p n) + p.erase n = p := by
  simp only [coeff, monomial_def, erase]
  rw [SkewMonoidAlgebra.single_add_erase]

theorem coeff_erase (p : SkewPolynomial R) (n i : ℕ) :
    (p.erase n).coeff i = if i = n then 0 else p.coeff i := by
  exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)

@[simp]
theorem erase_zero (n : ℕ) : (0 : SkewPolynomial R).erase n = 0 := by
  simp [erase]

@[simp]
theorem erase_monomial {n : ℕ} {a : R} : erase n (monomial n a) = 0 := by
  simp [erase, monomial_def]

@[simp]
theorem erase_same (p : SkewPolynomial R) (n : ℕ) : coeff (p.erase n) n = 0 := by simp [coeff_erase]

@[simp]
theorem erase_ne (p : SkewPolynomial R) (n i : ℕ) (h : i ≠ n) : coeff (p.erase n) i = coeff p i := by
  simp [coeff_erase, h]

end erase

section update

variable [Semiring R]

/-- Replace the coefficient of a `p : SkewPolynomial R` at a given degree `n : ℕ`
by a given value `a : R`. If `a = 0`, this is equal to `p.erase n`
If `p.natDegree < n` and `a ≠ 0`, this increases the degree to `n`. -/
def update (p : SkewPolynomial R) (n : ℕ) (a : R) : SkewPolynomial R :=
  SkewMonoidAlgebra.update p (ofAdd n) a

theorem coeff_update (p : SkewPolynomial R) (n : ℕ) (a : R) :
    (p.update n a).coeff = Function.update p.coeff (ofAdd n) a :=
  SkewMonoidAlgebra.coeff_update _ _ _

theorem coeff_update_apply (p : SkewPolynomial R) (n : ℕ) (a : R) (i : ℕ) :
    (p.update n a).coeff i = if i = n then a else p.coeff i :=
  SkewMonoidAlgebra.coeff_update_apply _ _ _ _

@[simp]
theorem coeff_update_same (p : SkewPolynomial R) (n : ℕ) (a : R) : (p.update n a).coeff n = a := by
  rw [p.coeff_update_apply, if_pos rfl]

theorem coeff_update_ne (p : SkewPolynomial R) {n : ℕ} (a : R) {i : ℕ} (h : i ≠ n) :
    (p.update n a).coeff i = p.coeff i := by rw [p.coeff_update_apply, if_neg h]

@[simp]
theorem update_zero_eq_erase (p : SkewPolynomial R) (n : ℕ) : p.update n 0 = p.erase n := by
  ext
  rw [coeff_update_apply, coeff_erase]

theorem support_update (p : SkewPolynomial R) (n : ℕ) (a : R) [DecidableEq R] :
    support (p.update n a) = if a = 0 then p.support.erase n else insert n p.support := by
  simpa [support_to_SkewMonoidAlgebra] using SkewMonoidAlgebra.support_update ..

theorem support_update_zero (p : SkewPolynomial R) (n : ℕ) :
    support (p.update n 0) = p.support.erase (ofAdd n) := by
  simp

theorem support_update_ne_zero (p : SkewPolynomial R) (n : ℕ) {a : R} (ha : a ≠ 0) :
    support (p.update n a) = insert n p.support := by classical rw [support_update, if_neg ha]

end update

end SkewPolynomial
