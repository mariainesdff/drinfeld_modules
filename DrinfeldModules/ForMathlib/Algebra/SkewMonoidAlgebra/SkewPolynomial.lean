/-
Copyright (c) 2018 Chris Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Hughes, Johannes Hölzl, Scott Morrison, Jens Wagemaker
-/

import DrinfeldModules.ForMathlib.Algebra.SkewMonoidAlgebra.SkMonoidAlgebra_structure

/-!
# Theory of univariate polynomials

Polynomials are represented as `add_monoid_algebra R ℕ`, where `R` is a commutative Semiring.
In this file, we define `SkewPolynomial`, provide basic instances, and prove an `ext` lemma.
-/

noncomputable section

open SkewMonoidAlgebra

/-- `SkewPolynomial R` is the type of univariate polynomials over `R`.

Polynomials should be seen as (semi-)rings with the additional constructor `X`.
The embedding from `R` is called `C`. -/
def SkewPolynomial (R : Type*) [Semiring R] := SkewMonoidAlgebra R (Multiplicative ℕ)

namespace SkewPolynomial
universe u
variable {R : Type u} {a b : R} {m n : ℕ}

section Semiring
variable [Semiring R] {p q : SkewPolynomial R}

instance inhabited : Inhabited (SkewPolynomial R) := SkewMonoidAlgebra.inhabited

instance addCommMonoid : AddCommMonoid (SkewPolynomial R) := SkewMonoidAlgebra.addCommMonoid

instance semiring [MulSemiringAction (Multiplicative ℕ) R] : Semiring (SkewPolynomial R) :=
  SkewMonoidAlgebra.semiring

instance module {S} [Semiring S] [Module S R] : Module S (SkewPolynomial R) :=
  SkewMonoidAlgebra.module

instance smulCommClass {S₁ S₂} [Semiring S₁] [Semiring S₂] [Module S₁ R] [Module S₂ R]
    [SMulCommClass S₁ S₂ R] : SMulCommClass S₁ S₂ (SkewPolynomial R) :=
  SkewMonoidAlgebra.smulCommClass

/-
instance isScalarTower {S₁ S₂} [SMul S₁ S₂] [SMulZeroClass S₁ R] [SMulZeroClass S₂ R]
  [IsScalarTower S₁ S₂ R] : IsScalarTower S₁ S₂ (SkewPolynomial R) :=
  SkewMonoidAlgebra.isScalarTower

instance {S₁ S₂} [has_scalar S₁ S₂] [Semiring S₁] [Semiring S₂] [Module S₁ R] [Module S₂ R]
  [is_scalar_tower S₁ S₂ R] : is_scalar_tower S₁ S₂ (SkewPolynomial R) :=
add_monoid_algebra.is_scalar_tower-/

instance unique [Subsingleton R] : Unique (SkewPolynomial R) :=
  SkewMonoidAlgebra.unique

/--
The set of all `n` such that `X^n` has a non-zero coefficient.
-/
def support (p : SkewPolynomial R) : Finset ℕ := SkewMonoidAlgebra.support p

@[simp] lemma support_zero : (0 : SkewPolynomial R).support = ∅ := rfl

@[simp] lemma support_eq_empty : p.support = ∅ ↔ p = 0 :=
by simp [support]

lemma card_support_eq_zero : p.support.card = 0 ↔ p = 0 :=
by simp


--instance smul : SMul ℕ R := ⟨fun n b ↦ Multiplicative.ofAdd n • b⟩
variable [MulSemiringAction (Multiplicative ℕ) R]

--instance MulSemiringAction' : MulSemiringAction ℕ R :=
--  ⟨fun n b ↦ Multiplicative.ofAdd n • b, _, _⟩

example (a : R) : 1 • 1 • a = 2 • a := by simp; sorry -- a = 2 * a
example (a : R) : Multiplicative.ofAdd 0 • a = a := by simp
def single (a : ℕ) (b : R) : SkewPolynomial R :=
  SkewMonoidAlgebra.single (Multiplicative.ofAdd a) b
def single' (a : Multiplicative ℕ) (b : R) : SkewPolynomial R :=
  SkewMonoidAlgebra.single a b
def single'' (a : ℕ) (b : R) : SkewPolynomial R :=
  SkewMonoidAlgebra.single a b
example : single'' 0 (1 : R) * single'' 1 1 = sorry := by
  rw [mul_def, single'', single'']
  rw [sum_single_index];
  rw [sum_single_index];
  simp -- 0 * 1 `==` 0 + 1 = 1
  sorry
  sorry
  sorry

example : (fun a ↦  1 * (a : Multiplicative ℕ)) = fun a ↦ a := by simp?
example (a : ℕ) (b : R) : single a b * single a b = 0 := by
  rw [single, single_mul_single]
  rw [mul_def, single];
  rw [sum_single_index];
  simp
  rw [← single]
  rw [← ofAdd_toAdd 0]
  rw [sum_single_index];

example (a : ℕ) (b : R) : single 0 b * f = f * single 0 b := by
  rw [mul_def, single, sum_single_index]
  rw [mul_def]
  simp
  rw [single, single_mul_single]
  rw [mul_def, single];
  rw [sum_single_index];
  simp
  rw [← single]
  rw [← ofAdd_toAdd 0]
  rw [sum_single_index];



/-- `monomial s a` is the monomial `a * X^s` -/
def monomial (n : ℕ) : R →ₗ[R] SkewPolynomial R := lsingle (Multiplicative.ofAdd n)
def monomial' (n : ℕ) : R →ₗ[R] SkewPolynomial R := lsingle n


#check (single (Multiplicative.ofAdd n) a : SkewPolynomial R)
example : single (Multiplicative.ofAdd n) a = single n a := by rfl --?????????
example : (Multiplicative ℕ) = ℕ := rfl -- ??????
example (a b : ℕ) : Multiplicative.ofAdd (a + b) =
  (Multiplicative.ofAdd a) * (Multiplicative.ofAdd b) := rfl -- ??????
example (a : ℕ) : Multiplicative.ofAdd a = a := rfl -- ??????
example (a b : ℕ) : Multiplicative.ofAdd (0 + 0) = 1 * 1 := rfl -- ??????
example : single (Multiplicative.ofAdd 0) a = single 1 a := by rfl -- 1 : Multiplicative ℕ
/- SkewMonoidAlgebra R (Multiplicative ℕ) ; SkewMonoidAlgebra R ℕ-/
@[simp]
lemma monomial_zero_right (n : ℕ) :
  monomial n (0 : R) = 0 := single_zero _

-- This is not a `simp` lemma as `monomial_zero_left` is more general.
lemma monomial_zero_one : monomial (0 : ℕ) (1 : R) = 1 := by rfl

lemma monomial_def (n : ℕ) (a : R) : monomial n a = single n a := rfl

lemma monomial_add (n : ℕ) (r s : R) :
    monomial n (r + s) = monomial n r + monomial n s :=
  single_add _ _ _

open Multiplicative
lemma monomial_mul_monomial (n m : ℕ) (r s : R) :
    monomial n r * monomial m s = monomial (n + m) (r * ((ofAdd n) • s)) :=
  @SkewMonoidAlgebra.single_mul_single _ _ _ monoid _ _ _ _ _

lemma smul_monomial {S} [Semiring S] [Module S R] (a : S) (n : ℕ) (b : R) :
  a • monomial n b = monomial n (a • b) :=
smul_single _ _ _

/- Need SkewMonoidAlgebra.support_add -/
lemma support_add : (p + q).support ⊆ p.support ∪ q.support := sorry --support_add

/--
`C a` is the constant SkewPolynomial `a`.
`C` is provided as a ring homomorphism.
-/
def C : R →+* SkewPolynomial R :=
  SkewMonoidAlgebra.singleOneRingHom

@[simp] lemma monomial_zero_left (a : R) : monomial 0 a = C a := rfl

lemma C_0 : C (0 : R) = 0 := single_zero _

lemma C_1 : C (1 : R) = 1 := rfl

lemma C_mul : C (a * b) = C a * C b := C.map_mul a b

lemma C_add : C (a + b) = C a + C b := C.map_add a b

lemma C_pow : C (a ^ n) = C a ^ n := C.map_pow a n

@[simp]
lemma C_eq_natCast (n : ℕ) : C (n : R) = (n : SkewPolynomial R) :=
  map_natCast C n

@[simp]
lemma sum_C_index {a} {β} [AddCommMonoid β] {f : ℕ → R → β} (h : f 0 0 = 0) :
  (C a).sum f = f 0 a :=
sum_single_index h

/-- `X` is the SkewPolynomial variable (aka indeterminate). -/
def X : SkewPolynomial R := monomial 1 1

lemma monomial_one_one_eq_X : monomial 1 (1 : R) = X := rfl
lemma monomial_one_right_eq_X_pow (n : ℕ) : monomial n (1 : R) = X^n := by
  induction' n with n ih
  · simp [monomial_zero_one]
  · rw [pow_succ, ←ih, ←monomial_one_one_eq_X, monomial_mul_monomial, add_comm, smul_one, one_mul];

/- The fact that `monomial` takes a different input than single makes it very hard to change-/
lemma aux_rw :
    (sum (sum p fun (a) b => (monomial a) (ofAdd 1 • b)) fun a₁ b₁ =>
    single (a₁ * ofAdd 1) b₁) =
    sum (sum p fun a b => single (a) (ofAdd 1 • b)) fun (a₁) b₁ =>
    single (a₁ * ofAdd 1) b₁ := rfl

/-- `X` commutes with everything, even when the coefficients are noncommutative. -/
lemma X_mul : X * p = sum p (fun a b ↦ monomial a ((ofAdd 1) • b)) * X := by
  --simp [X, monomial, mul_apply, sum_single_index, add_comm]
  rw [X, mul_def, mul_def];
  simp_rw [show (monomial 1) (1 : R) = single (ofAdd 1) 1 by rfl]
  simp [sum_single_index]; rw [sum_single_index]
  · simp
    rw [aux_rw]; simp [sum_sum_index, mul_comm];
  simp [single_zero]



lemma X_pow_mul {n : ℕ} : X^n * p = sum p (fun a b ↦ monomial a ((ofAdd n) • b)) * X^n := by
  induction' n with n ih
  · simp [sum_single]; rw [show (fun a b => (monomial a) b = monomial) by sorry]
  · sorry --conv_lhs { rw pow_succ', },
    --rw [mul_assoc, X_mul, ←mul_assoc, ih, mul_assoc, ←pow_succ']


lemma X_pow_mul_assoc {n : ℕ} : (p * X^n) * q = (p * q) * X^n :=
by rw [mul_assoc, X_pow_mul, ←mul_assoc]

lemma commute_X (p : SkewPolynomial R) : commute X p := X_mul

@[simp]
lemma monomial_mul_X (n : ℕ) (r : R) : monomial n r * X = monomial (n+1) r :=
by erw [monomial_mul_monomial, mul_one]

@[simp]
lemma monomial_mul_X_pow (n : ℕ) (r : R) (k : ℕ) : monomial n r * X^k = monomial (n+k) r :=
begin
  induction k with k ih,
  { simp, },
  { simp [ih, pow_succ', ←mul_assoc, add_assoc], },
end

@[simp]
lemma X_mul_monomial (n : ℕ) (r : R) : X * monomial n r = monomial (n+1) r :=
by rw [X_mul, monomial_mul_X]

@[simp]
lemma X_pow_mul_monomial (k n : ℕ) (r : R) : X^k * monomial n r = monomial (n+k) r :=
by rw [X_pow_mul, monomial_mul_X_pow]

/-- coeff p n is the coefficient of X^n in p -/
def coeff (p : SkewPolynomial R) : ℕ → R := @coe_fn (ℕ →₀ R) _ p

@[simp] lemma coeff_mk (s) (f) (h) : coeff (finsupp.mk s f h : SkewPolynomial R) = f := rfl

lemma coeff_monomial : coeff (monomial n a) m = if n = m then a else 0 :=
finsupp.single_apply

@[simp] lemma coeff_zero (n : ℕ) : coeff (0 : SkewPolynomial R) n = 0 := rfl

@[simp] lemma coeff_one_zero : coeff (1 : SkewPolynomial R) 0 = 1 := coeff_monomial

@[simp] lemma coeff_X_one : coeff (X : SkewPolynomial R) 1 = 1 := coeff_monomial

@[simp] lemma coeff_X_zero : coeff (X : SkewPolynomial R) 0 = 0 := coeff_monomial

@[simp] lemma coeff_monomial_succ : coeff (monomial (n+1) a) 0 = 0 :=
by simp [coeff_monomial]

lemma coeff_X : coeff (X : SkewPolynomial R) n = if 1 = n then 1 else 0 := coeff_monomial

lemma coeff_X_of_ne_one {n : ℕ} (hn : n ≠ 1) : coeff (X : SkewPolynomial R) n = 0 :=
by rw [coeff_X, if_neg hn.symm]

lemma coeff_C : coeff (C a) n = ite (n = 0) a 0 :=
by { convert coeff_monomial using 2, simp [eq_comm], }

@[simp] lemma coeff_C_zero : coeff (C a) 0 = a := coeff_monomial

lemma coeff_C_ne_zero (h : n ≠ 0) : (C a).coeff n = 0 :=
by rw [coeff_C, if_neg h]

theorem nontrivial.of_polynomial_ne (h : p ≠ q) : nontrivial R :=
⟨⟨0, 1, λ h01 : 0 = 1, h $
    by rw [← mul_one p, ← mul_one q, ← C_1, ← h01, C_0, mul_zero, mul_zero] ⟩⟩

lemma single_eq_C_mul_X : ∀{n}, monomial n a = C a * X^n
| 0     := (mul_one _).symm
| (n+1) :=
  calc monomial (n + 1) a = monomial n a * X : by { rw [X, monomial_mul_monomial, mul_one], }
    ... = (C a * X^n) * X : by rw [single_eq_C_mul_X]
    ... = C a * X^(n+1) : by simp only [pow_add, mul_assoc, pow_one]

@[simp] lemma C_inj : C a = C b ↔ a = b :=
⟨λ h, coeff_C_zero.symm.trans (h.symm ▸ coeff_C_zero), congr_arg C⟩

@[simp] lemma C_eq_zero : C a = 0 ↔ a = 0 :=
calc C a = 0 ↔ C a = C 0 : by rw C_0
         ... ↔ a = 0 : C_inj

theorem ext_iff {p q : SkewPolynomial R} : p = q ↔ ∀ n, coeff p n = coeff q n :=
finsupp.ext_iff

@[ext] lemma ext {p q : SkewPolynomial R} : (∀ n, coeff p n = coeff q n) → p = q :=
finsupp.ext

@[ext] lemma add_hom_ext' {M : Type*} [add_monoid M] {f g : SkewPolynomial R →+ M}
  (h : ∀ n, f.comp (monomial n).to_add_monoid_hom = g.comp (monomial n).to_add_monoid_hom) :
  f = g :=
finsupp.add_hom_ext' h

lemma add_hom_ext {M : Type*} [add_monoid M] {f g : SkewPolynomial R →+ M}
  (h : ∀ n a, f (monomial n a) = g (monomial n a)) :
  f = g :=
finsupp.add_hom_ext h

@[ext] lemma lhom_ext' {M : Type*} [add_comm_monoid M] [Module R M] {f g : SkewPolynomial R →ₗ[R] M}
  (h : ∀ n, f.comp (monomial n) = g.comp (monomial n)) :
  f = g :=
finsupp.lhom_ext' h

-- this has the same content as the subsingleton
lemma eq_zero_of_eq_zero (h : (0 : R) = (1 : R)) (p : SkewPolynomial R) : p = 0 :=
by rw [←one_smul R p, ←h, zero_smul]

lemma support_monomial (n) (a : R) (H : a ≠ 0) : (monomial n a).support = singleton n :=
finsupp.support_single_ne_zero H

lemma support_monomial' (n) (a : R) : (monomial n a).support ⊆ singleton n :=
finsupp.support_single_subset

lemma X_pow_eq_monomial (n) : X ^ n = monomial n (1:R) :=
begin
  induction n with n hn,
  { refl, },
  { rw [pow_succ', hn, X, monomial_mul_monomial, one_mul] },
end

lemma monomial_eq_smul_X {n} : monomial n (a : R) = a • X^n :=
calc monomial n a = monomial n (a * 1) : by simp
  ... = a • monomial n 1 : (smul_single' _ _ _).symm
  ... = a • X^n  : by rw X_pow_eq_monomial


lemma support_X_pow (H : ¬ (1:R) = 0) (n : ℕ) : (X^n : SkewPolynomial R).support = singleton n :=
begin
  convert support_monomial n 1 H,
  exact X_pow_eq_monomial n,
end

lemma support_X_empty (H : (1:R)=0) : (X : SkewPolynomial R).support = ∅ :=
begin
  rw [X, H, monomial_zero_right, support_zero],
end

lemma support_X (H : ¬ (1 : R) = 0) : (X : SkewPolynomial R).support = singleton 1 :=
begin
  rw [← pow_one X, support_X_pow H 1],
end

lemma monomial_left_inj {R : Type*} [Semiring R] {a : R} (ha : a ≠ 0) {i j : ℕ} :
  (monomial i a) = (monomial j a) ↔ i = j :=
finsupp.single_left_inj ha

lemma nat_cast_mul {R : Type*} [Semiring R] (n : ℕ) (p : SkewPolynomial R) :
  (n : SkewPolynomial R) * p = n • p :=
(nsmul_eq_mul _ _).symm

end Semiring

section comm_Semiring
variables [comm_Semiring R]

instance : comm_Semiring (SkewPolynomial R) := add_monoid_algebra.comm_Semiring

end comm_Semiring

section ring
variables [ring R]

instance : ring (SkewPolynomial R) := add_monoid_algebra.ring

@[simp] lemma coeff_neg (p : SkewPolynomial R) (n : ℕ) : coeff (-p) n = -coeff p n := rfl

@[simp]
lemma coeff_sub (p q : SkewPolynomial R) (n : ℕ) : coeff (p - q) n = coeff p n - coeff q n := rfl

@[simp] lemma monomial_neg (n : ℕ) (a : R) : monomial n (-a) = -(monomial n a) :=
by rw [eq_neg_iff_add_eq_zero, ←monomial_add, neg_add_self, monomial_zero_right]

@[simp] lemma support_neg {p : SkewPolynomial R} : (-p).support = p.support :=
by simp [support]

end ring

instance [comm_ring R] : comm_ring (SkewPolynomial R) := add_monoid_algebra.comm_ring

section nonzero_Semiring

variables [Semiring R] [nontrivial R]
instance : nontrivial (SkewPolynomial R) := add_monoid_algebra.nontrivial

lemma X_ne_zero : (X : SkewPolynomial R) ≠ 0 :=
mt (congr_arg (λ p, coeff p 1)) (by simp)

end nonzero_Semiring

section repr
variables [Semiring R]
local attribute [instance, priority 100] classical.prop_decidable

instance [has_repr R] : has_repr (SkewPolynomial R) :=
⟨λ p, if p = 0 then "0"
  else (p.support.sort (≤)).foldr
    (λ n a, a ++ (if a = "" then "" else " + ") ++
      if n = 0
        then "C (" ++ repr (coeff p n) ++ ")"
        else if n = 1
          then if (coeff p n) = 1 then "X" else "C (" ++ repr (coeff p n) ++ ") * X"
          else if (coeff p n) = 1 then "X ^ " ++ repr n
            else "C (" ++ repr (coeff p n) ++ ") * X ^ " ++ repr n) ""⟩

end repr

end SkewPolynomial
