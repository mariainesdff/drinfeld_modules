/-
Copyright (c) 2025 María Inés de Frutos-Fernández, Xavier Généreux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: María Inés de Frutos-Fernández, Xavier Généreux
-/
import DrinfeldModules.ForMathlib.Algebra.SkewPolynomial.Basic
import DrinfeldModules.ForMathlib.Algebra.SkewMonoidAlgebra.Defs
import Mathlib.Data.Finset.NatAntidiagonal
import Mathlib.Algebra.CharP.Defs
import Mathlib.Data.Nat.Choose.Sum

/-!
# Theory of univariate polynomials

The theorems include formulas for computing coefficients, such as
`coeff_add`, `coeff_sum`, `coeff_mul`

-/

noncomputable section

open Finsupp Finset

open SkewPolynomial Multiplicative

namespace SkewPolynomial

universe u v

variable {R : Type u} {S : Type v} {a b : R} {n m : ℕ}
variable [Semiring R] {p q r : SkewPolynomial R}

section Coeff

@[simp]
theorem coeff_add (p q : SkewPolynomial R) (n : ℕ) : coeff (p + q) n = coeff p n + coeff q n :=
  SkewMonoidAlgebra.coeff_add ..

@[simp]
theorem coeff_smul [SMulZeroClass S R] (r : S) (p : SkewPolynomial R) (n : ℕ) :
    coeff (r • p) n = r • coeff p n := by
  rfl

theorem support_smul [SMulZeroClass S R] (r : S) (p : SkewPolynomial R) :
    support (r • p) ⊆ support p := by
  intro i hi
  rw [mem_support_iff] at hi ⊢
  contrapose! hi
  simp [hi]

variable (R) in
/-- The nth coefficient, as a linear map. -/
def lcoeff (n : ℕ) : SkewPolynomial R →ₗ[R] R where
  toFun p := coeff p n
  map_add' p q := coeff_add p q n
  map_smul' r p := coeff_smul r p n

@[simp]
theorem finset_sum_coeff {ι : Type*} (s : Finset ι) (f : ι → SkewPolynomial R) (n : ℕ) :
    coeff (∑ b ∈ s, f b) n = ∑ b ∈ s, coeff (f b) n :=
  map_sum (lcoeff R n) _ _


@[simp]
theorem lcoeff_apply (n : ℕ) (f : SkewPolynomial R) : lcoeff R n f = coeff f n :=
  rfl

@[simp]
theorem coeff_sum [Semiring S] (n : ℕ) (f : ℕ → R → SkewPolynomial S) :
    coeff (p.sum f) n = p.sum fun a b => coeff (f a b) n :=
  SkewMonoidAlgebra.coeff_sum ..

@[simp]
theorem sum_monomial_eq (p : SkewPolynomial R) : (p.sum fun n a => monomial n a) = p := by
  ext n
  simp [sum_def, coeff_monomial, eq_comm (a := p.coeff n)]

variable [MulSemiringAction (Multiplicative ℕ) R]

theorem sum_C_mul_X_pow_eq (p : SkewPolynomial R) :
    (p.sum fun n a => C a * X ^ n) = p := by
  simp_rw [C_mul_X_pow_eq_monomial, sum_monomial_eq]

@[elab_as_elim]
protected theorem induction_on {motive : SkewPolynomial R → Prop} (p : SkewPolynomial R)
    (C : ∀ a, motive (C a)) (add : ∀ p q, motive p → motive q → motive (p + q))
    (monomial : ∀ (n : ℕ) (a : R),
      motive (SkewPolynomial.C a * X ^ n) → motive (SkewPolynomial.C a * X ^ (n + 1))) :
    motive p := by
  have A : ∀ {n : ℕ} {a}, motive (SkewPolynomial.C a * X ^ n) := by
    intro n a
    induction n with
    | zero => rw [pow_zero, mul_one]; exact C a
    | succ n ih => exact monomial _ _ ih
  have B : ∀ s : Finset ℕ, motive (s.sum fun n : ℕ => SkewPolynomial.C (p.coeff n) * X ^ n) := by
    apply Finset.induction
    · convert C 0
      exact C_0.symm
    · intro n s ns ih
      rw [Finset.sum_insert ns]
      exact add _ _ A ih
  rw [← sum_C_mul_X_pow_eq p, SkewPolynomial.sum_def]
  exact B (support p)

/-- To prove something about skew polynomials,
it suffices to show the condition is closed under taking sums,
and it holds for monomials.
-/
@[elab_as_elim]
protected theorem induction_on'
    {motive : SkewPolynomial R → Prop} (p : SkewPolynomial R)
    (add : ∀ p q, motive p → motive q → motive (p + q))
    (monomial : ∀ (n : ℕ) (a : R), motive (monomial n a)) : motive p :=
  SkewPolynomial.induction_on p (monomial 0) add fun n a _h =>
    by rw [C_mul_X_pow_eq_monomial]; exact monomial _ _

/-- `SkewPolynomial.sum` as a linear map. -/
@[simps]
def lsum {R A M : Type*} [Semiring R] [Semiring A] [AddCommMonoid M] [Module R A] [Module R M]
    (f : ℕ → A →ₗ[R] M) : (SkewPolynomial A) →ₗ[R] M where
  toFun p := p.sum (f · ·)
  map_add' p q := SkewMonoidAlgebra.sum_add_index (f := p) (g := q) (by simp) (by simp)
  map_smul' c p := by
    simp [sum_def', SkewMonoidAlgebra.sum]
    rw [SkewMonoidAlgebra.toFinsupp_smul]
    simp [Finsupp.smul_sum]

lemma coeff_list_sum (l : List (SkewPolynomial R)) (n : ℕ) :
    l.sum.coeff n = (l.map (lcoeff R n)).sum :=
  map_list_sum (lcoeff R n) _

lemma coeff_list_sum_map {ι : Type*} (l : List ι) (f : ι → SkewPolynomial R) (n : ℕ) :
    (l.map f).sum.coeff n = (l.map (fun a => (f a).coeff n)).sum := by
  simp_rw [coeff_list_sum, List.map_map, Function.comp_def, lcoeff_apply]


-- TODO: move to some Finset file
section Antidiagonal

variable {A : Type*} [AddMonoid A] [HasAntidiagonal A] (a : A)

abbrev ofAdd_antidiagonal : Finset (Multiplicative A × Multiplicative A) :=
  Finset.map ⟨fun p ↦ (ofAdd p.1 , ofAdd p.2), fun _ _ a => a⟩ (antidiagonal a : Finset (A × A))

lemma mem_ofAdd_antidiagonal_iff_prod_eq {p : Multiplicative A × Multiplicative A} :
    p ∈ ofAdd_antidiagonal a ↔ p.1 * p.2 = ofAdd a := by
  rw [mem_map, ← ofAdd_toAdd (p.1 * p.2), Equiv.apply_eq_iff_eq ofAdd]
  refine ⟨fun h ↦ ?_, fun h ↦ ⟨(toAdd p.1, toAdd p.2), ⟨by simpa using h, by simp⟩⟩⟩
  obtain ⟨a, ha, h⟩ := h
  simpa [← h] using ha

lemma mem_ofAdd_antidiagonal_iff_toAdd_mem_antidiagonal {p : Multiplicative A × Multiplicative A} :
    p ∈ ofAdd_antidiagonal a ↔ toAdd p ∈ antidiagonal a := by
  rw [mem_ofAdd_antidiagonal_iff_prod_eq, mem_antidiagonal]
  rfl

/- lemma ofAdd_mem_ofAdd_antidiagonal_iff_mem_antidiagonal {p : A × A} :
    ofAdd p ∈ ofAdd_antidiagonal a ↔ p ∈ antidiagonal a := by
  rw [mem_ofAdd_antidiagonal_iff_toAdd_mem_antidiagonal]
  rfl  -/

end Antidiagonal

/-- Decomposes the coefficient of the product `p * q` as a sum
over `antidiagonal`. A version which sums over `range (n + 1)` can be obtained
by using `Finset.Nat.sum_antidiagonal_eq_sum_range_succ`. -/
theorem coeff_mul (n : ℕ) :
    coeff (p * q) n = ∑ x ∈ antidiagonal n, coeff p x.1 * φ^[x.1] (coeff q x.2) := by
  set s : Finset (Multiplicative ℕ × Multiplicative ℕ) := ofAdd_antidiagonal n
  have hs {p : Multiplicative ℕ × Multiplicative ℕ} : p ∈ s ↔ p.1 * p.2 = ofAdd n := by
    rw [mem_map, ← ofAdd_toAdd (p.1 * p.2), Equiv.apply_eq_iff_eq ofAdd]
    refine ⟨fun h ↦ ?_, fun h ↦ ⟨(toAdd p.1, toAdd p.2), ⟨by simpa using h, by simp⟩⟩⟩
    obtain ⟨a, ha, h⟩ := h
    simpa [← h] using ha
  rw [coeff, SkewMonoidAlgebra.mul_apply_antidiagonal _ _ _ s hs]
  exact Finset.sum_bij (fun a _ ↦ (toAdd a.1, toAdd a.2))
    (fun _ hd ↦ (mem_ofAdd_antidiagonal_iff_toAdd_mem_antidiagonal n).mp hd)
    (fun _ _ _ _ h ↦ by simpa [Prod.ext_iff] using h)
    (fun d _ ↦ ⟨(ofAdd d.1, ofAdd d.2),
      ⟨by rwa [mem_ofAdd_antidiagonal_iff_toAdd_mem_antidiagonal], by simp⟩⟩)
    (fun _ _ ↦ by simp [coeff, ofAdd_toAdd, φ_iterate_apply])

@[simp]
theorem mul_coeff_zero (p q : SkewPolynomial R) : coeff (p * q) 0 = coeff p 0 * coeff q 0 := by simp [coeff_mul]

theorem mul_coeff_one (p q : SkewPolynomial R) :
    coeff (p * q) 1 = coeff p 0 * coeff q 1 + coeff p 1 * φ (coeff q 0) := by
  rw [coeff_mul, Nat.antidiagonal_eq_map]
  simp [sum_range_succ]

/-- `constantCoeff p` returns the constant term of the polynomial `p`,
  defined as `coeff p 0`. This is a ring homomorphism. -/
@[simps]
def constantCoeff : SkewPolynomial R →+* R where
  toFun p := coeff p 0
  map_one' := coeff_one_zero
  map_mul' := mul_coeff_zero
  map_zero' := coeff_zero 0
  map_add' p q := coeff_add p q 0

lemma constantCoeff_surjective : Function.Surjective (constantCoeff (R := R)) :=
  fun x ↦ ⟨C x, by simp⟩

theorem isUnit_C {x : R} : IsUnit (C x) ↔ IsUnit x :=
  ⟨fun h => (congr_arg IsUnit coeff_C_zero).mp (h.map <| @constantCoeff R _ _),
    fun h => h.map CRingHom⟩

theorem coeff_mul_X_zero (p : SkewPolynomial R) : coeff (p * X) 0 = 0 := by simp

theorem coeff_X_mul_zero (p : SkewPolynomial R) : coeff (X * p) 0 = 0 := by simp

theorem coeff_C_mul_X_pow (r : R) (k n : ℕ) :
    coeff (C r * X ^ k : SkewPolynomial R) n = if n = k then r else 0 := by
  rw [C_mul_X_pow_eq_monomial, coeff_monomial]
  simp [eq_comm]

theorem coeff_C_mul_X (r : R) (n : ℕ) :
    coeff (C r * X : SkewPolynomial R) n = if n = 1 then r else 0 := by
  rw [← pow_one X, coeff_C_mul_X_pow]

@[simp]
theorem coeff_C_mul (p : SkewPolynomial R) : coeff (C a * p) n = a * coeff p n := by
  induction p using SkewPolynomial.induction_on with
  | C b => simp [← C_mul, coeff_C]
  | add p q hp hq => simp [mul_add, hp, hq]
  | monomial m b h => simp [← mul_assoc, ← C_mul, coeff_C_mul_X_pow]

theorem C_mul' (a : R) (f : SkewPolynomial R) : C a * f = a • f := by
  ext
  rw [coeff_C_mul, coeff_smul, smul_eq_mul]

@[simp]
theorem coeff_X_pow (k n : ℕ) : coeff (X ^ k : SkewPolynomial R) n = if n = k then 1 else 0 := by
  simp only [← CRingHom_eq_C, one_mul, RingHom.map_one, ← coeff_C_mul_X_pow]

theorem coeff_X_pow_self (n : ℕ) : coeff (X ^ n : SkewPolynomial R) n = 1 := by simp

--TODO: move to more basic file
lemma C_mul_X_pow (n : ℕ) : C (φ^[n] a) * X ^ n = X ^ n * (C a) := by
  simp [X_pow_eq_monomial, C_mul_monomial, monomial_mul_C]

lemma C_mul_X : C (φ a) * X = X * (C a) := by
  rw[← pow_one X, ← C_mul_X_pow, Function.iterate_one]

theorem coeff_X_pow_mul_C (r : R) (k n : ℕ) :
    coeff ((X ^ k : SkewPolynomial R) * C r) n = if n = k then φ^[n] r else 0 := by
  rw [← C_mul_X_pow, coeff_C_mul_X_pow]
  split_ifs with h
  · simp [h]
  · rfl

theorem coeff_X_mul_C (x : R) (n : ℕ) :
    coeff (C x * X : SkewPolynomial R) n = if n = 1 then x else 0 := by
  rw [← pow_one X, coeff_C_mul_X_pow]

@[simp]
theorem coeff_mul_C (p : SkewPolynomial R) :
    coeff (p * C a) n = coeff p n * φ^[n] a := by
  induction p using SkewPolynomial.induction_on with
  | C b =>
    simp only [← C_mul, coeff_C, ite_mul, zero_mul]
    split_ifs with hn
    · simp [hn]
    · rfl
  | add p q hp hq => simp [add_mul, hp, hq]
  | monomial m b h => simp [mul_assoc, coeff_C_mul, coeff_X_pow_mul_C, coeff_X_pow]

@[simp] lemma coeff_mul_natCast {a k : ℕ} :
    coeff (p * (a : SkewPolynomial R)) k = coeff p k * ((⇑φ)^[k] a : R) := by
  rw [← C_eq_natCast, coeff_mul_C]

@[simp] lemma coeff_natCast_mul {a k : ℕ} :
    coeff ((a : SkewPolynomial R) * p) k = a * coeff p k := by
  rw [← C_eq_natCast, coeff_C_mul]

@[simp] lemma coeff_mul_ofNat {a k : ℕ} [Nat.AtLeastTwo a] :
    coeff (p * (ofNat(a) : SkewPolynomial R)) k = coeff p k * (⇑φ)^[k] ofNat(a) := by
  convert coeff_mul_C _
  exact Eq.symm (map_ofNat' C rfl a)

@[simp] lemma coeff_ofNat_mul {a k : ℕ} [Nat.AtLeastTwo a] :
    coeff ((ofNat(a) : SkewPolynomial R) * p) k = ofNat(a) * coeff p k := by
  convert coeff_C_mul _
  exact Eq.symm (map_ofNat' C rfl a)

@[simp] lemma coeff_mul_intCast [Ring S] [MulSemiringAction (Multiplicative ℕ) S]
    {p : SkewPolynomial S} {a : ℤ} {k : ℕ} :
    coeff (p * (a : SkewPolynomial S)) k = coeff p k * ((⇑φ)^[k] a : S) := by
  rw [← C_eq_intCast, coeff_mul_C]

@[simp] lemma coeff_intCast_mul [Ring S] [MulSemiringAction (Multiplicative ℕ) S]
    {p : SkewPolynomial S} {a : ℤ} {k : ℕ} :
    coeff ((a : SkewPolynomial S) * p) k = a * coeff p k := by
  rw [← C_eq_intCast, coeff_C_mul]

section Fewnomials

open Finset

theorem support_binomial {k m : ℕ} (hkm : k ≠ m) {x y : R} (hx : x ≠ 0) (hy : y ≠ 0) :
    support (C x * X ^ k + C y * X ^ m) = {k, m} := by
  apply subset_antisymm (support_binomial' k m x y)
  simp_rw [insert_subset_iff, singleton_subset_iff, mem_support_iff, coeff_add, coeff_C_mul,
     coeff_X_pow_self, mul_one, coeff_X_pow, if_neg hkm, if_neg hkm.symm, mul_zero, zero_add,
     add_zero, Ne, hx, hy, not_false_eq_true, and_true]

theorem support_trinomial {k m n : ℕ} (hkm : k < m) (hmn : m < n) {x y z : R} (hx : x ≠ 0)
    (hy : y ≠ 0) (hz : z ≠ 0) :
    support (C x * X ^ k + C y * X ^ m + C z * X ^ n) = {k, m, n} := by
  apply subset_antisymm (support_trinomial' k m n x y z)
  simp_rw [insert_subset_iff, singleton_subset_iff, mem_support_iff, coeff_add, coeff_C_mul,
    coeff_X_pow_self, mul_one, coeff_X_pow, if_neg hkm.ne, if_neg hkm.ne', if_neg hmn.ne,
    if_neg hmn.ne', if_neg (hkm.trans hmn).ne, if_neg (hkm.trans hmn).ne', mul_zero, add_zero,
    zero_add, Ne, hx, hy, hz, not_false_eq_true, and_true]

theorem card_support_binomial {k m : ℕ} (h : k ≠ m) {x y : R} (hx : x ≠ 0) (hy : y ≠ 0) :
    #(support (C x * X ^ k + C y * X ^ m)) = 2 := by
  rw [support_binomial h hx hy, card_insert_of_notMem (mt mem_singleton.mp h), card_singleton]

theorem card_support_trinomial {k m n : ℕ} (hkm : k < m) (hmn : m < n) {x y z : R} (hx : x ≠ 0)
    (hy : y ≠ 0) (hz : z ≠ 0) : #(support (C x * X ^ k + C y * X ^ m + C z * X ^ n)) = 3 := by
  rw [support_trinomial hkm hmn hx hy hz,
    card_insert_of_notMem
      (mt mem_insert.mp (not_or_intro hkm.ne (mt mem_singleton.mp (hkm.trans hmn).ne))),
    card_insert_of_notMem (mt mem_singleton.mp hmn.ne), card_singleton]

end Fewnomials

@[simp]
theorem coeff_mul_X_pow (p : SkewPolynomial R) (n d : ℕ) :
    coeff (p * SkewPolynomial.X ^ n) (d + n) = coeff p d := by
  rw [coeff_mul, Finset.sum_eq_single (d, n), coeff_X_pow, if_pos rfl] <;> aesop

theorem coeff_mul_X_pow' (p : SkewPolynomial R) (n d : ℕ) :
    (p * X ^ n).coeff d = if n ≤ d then (p.coeff (d - n)) else 0 := by
  split_ifs with h
  · rw [← tsub_add_cancel_of_le h, coeff_mul_X_pow, add_tsub_cancel_right]
  · refine (coeff_mul _).trans (Finset.sum_eq_zero fun x hx => ?_)
    rw [coeff_X_pow, if_neg, iterate_map_zero, mul_zero]
    exact ((le_of_add_le_right (mem_antidiagonal.mp hx).le).trans_lt <| not_le.mp h).ne

@[simp]
theorem coeff_X_pow_mul (p : SkewPolynomial R) (n d : ℕ) :
    coeff (X ^ n * p) (d + n) = φ^[n] (coeff p d) := by
  induction p using SkewPolynomial.induction_on generalizing n with
  | C a =>
    simp [← C_mul_X_pow, coeff_C]
    split_ifs with hd
    · rfl
    · simp
  | add p q hp hq =>  simp [mul_add, hp, hq]
  | monomial k r h =>
    simp only [← mul_assoc, ← C_mul_X_pow, coeff_C_mul, coeff_X_pow, mul_ite, mul_one,
        mul_zero]
    simp only [mul_assoc, ← pow_add, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
    by_cases hdk : d = k + 1
    · rw [if_pos hdk, if_pos (by omega)]
    · rw [if_neg hdk, if_neg (by omega), iterate_map_zero]

theorem coeff_X_pow_mul' (p : SkewPolynomial R) (n d : ℕ) :
     (X ^ n * p).coeff d = if n ≤ d then (φ^[n] (p.coeff (d - n))) else 0 := by
  split_ifs with h
  · nth_rw 1 [← tsub_add_cancel_of_le h, coeff_X_pow_mul]
  · refine (coeff_mul _).trans (Finset.sum_eq_zero fun x hx => ?_)
    rw [coeff_X_pow, if_neg, zero_mul]
    exact ((le_of_add_le_left (mem_antidiagonal.mp hx).le).trans_lt <| not_le.mp h).ne

@[simp]
theorem coeff_mul_X (p : SkewPolynomial R) (n : ℕ) : coeff (p * X) (n + 1) = coeff p n := by
  simpa only [pow_one] using coeff_mul_X_pow p 1 n

@[simp]
theorem coeff_X_mul (p : SkewPolynomial R) (n : ℕ) : coeff (X * p) (n + 1) = φ (coeff p n) := by
  simpa only [pow_one] using coeff_X_pow_mul p 1 n

@[simp]
theorem coeff_X_mul' (p : SkewPolynomial R) (n : ℕ) :
    coeff (X * p) n = if n = 0 then 0 else φ (coeff p (n - 1)) := by
  split_ifs with hn
  . simp [hn]
  · have hn' : n = (n - 1) + 1 := by omega
    nth_rw 1 [hn', coeff_X_mul]

lemma mem_support_X_mul_of_injective (hinj : Function.Injective (φ : R →+* R))
    (p : SkewPolynomial R) (d : ℕ) : (d + 1) ∈ support (X * p) ↔ d ∈ support p := by
  simp only [mem_support_iff, coeff_X_mul, ne_eq]
  nth_rw 1 [← map_zero φ, hinj.eq_iff]

lemma support_X_mul_of_injective (hinj : Function.Injective (φ : R →+* R)) (p : SkewPolynomial R) :
    support (X * p) = (support p).map ⟨fun n ↦ n + 1, add_left_injective 1⟩ := by
  ext n
  simp only [mem_support_iff, ne_eq, mem_map, Function.Embedding.coeFn_mk,
    coeff_X_mul']
  simp only [ite_eq_left_iff, Classical.not_imp]
  refine ⟨fun h ↦ ⟨n - 1, by rw [← hinj.eq_iff, map_zero]; exact h.2, by omega⟩,  fun ⟨a, ha⟩ ↦ ?_⟩
  simp only [← ha.2, Nat.add_eq_zero, one_ne_zero, and_false, not_false_eq_true,
    add_tsub_cancel_right, true_and]
  rw [← map_zero φ, hinj.eq_iff]
  exact ha.1

theorem coeff_mul_monomial (p : SkewPolynomial R) (n d : ℕ) (r : R) :
    coeff (p * monomial n r) (d + n) = coeff p d * (⇑φ)^[d] r := by
  rw [← C_mul_X_pow_eq_monomial, ← mul_assoc, coeff_mul_X_pow, coeff_mul_C]

theorem coeff_monomial_mul (p : SkewPolynomial R) (n d : ℕ) (r : R) :
    coeff (monomial n r * p) (d + n) = r * (⇑φ)^[n] (coeff p d) := by
  rw [← C_mul_X_pow_eq_monomial, mul_assoc, coeff_C_mul, coeff_X_pow_mul]

-- This can already be proved by `simp`.
theorem coeff_mul_monomial_zero (p : SkewPolynomial R) (d : ℕ) (r : R) :
     coeff (p * monomial 0 r) d = coeff p d * (⇑φ)^[d] r := by
  simp

-- This can already be proved by `simp`.
theorem coeff_monomial_zero_mul (p : SkewPolynomial R) (d : ℕ) (r : R) :
    coeff (monomial 0 r * p) d = r * coeff p d := by simp

theorem mul_X_pow_eq_zero {p : SkewPolynomial R} {n : ℕ} (H : p * X ^ n = 0) : p = 0 :=
  ext fun k => (coeff_mul_X_pow p n k).symm.trans <| ext_iff.1 H (k + n)

theorem isRightRegular_X_pow (n : ℕ) : IsRightRegular (X ^ n : SkewPolynomial R) := by
  intro P Q (hPQ : P * X ^ n = Q * X ^ n)
  ext i
  rw [← coeff_mul_X_pow P n i, hPQ, ← coeff_mul_X_pow Q n i]

theorem isRegular_X_pow_of_injective (hinj : Function.Injective (φ : R →+* R)) (n : ℕ) :
    IsRegular (X ^ n : SkewPolynomial R) := by
  refine ⟨?_, ?_⟩
  · have hinj' : Function.Injective (φ^[n] : R → R) := Function.Injective.iterate hinj n
    intro P Q (hPQ : X ^ n * P = X ^ n * Q)
    ext i
    rw [← hinj'.eq_iff, ← coeff_X_pow_mul P n i, hPQ, ← coeff_mul_X_pow Q n i, coeff_X_pow_mul,
      coeff_mul_X_pow]
  · exact isRightRegular_X_pow n

@[simp] theorem isRightRegular_X : IsRightRegular (X : SkewPolynomial R) :=
  pow_one (X : SkewPolynomial R) ▸ isRightRegular_X_pow 1

@[simp] theorem isRegular_X_of_injective (hinj : Function.Injective (φ : R →+* R)) :
    IsRegular (X : SkewPolynomial R) :=
  pow_one (X : SkewPolynomial R) ▸ isRegular_X_pow_of_injective hinj 1

theorem coeff_X_add_one_pow (n k : ℕ) :
    ((X + 1 : SkewPolynomial R) ^ n).coeff k = (n.choose k : R) := by
  rw [Commute.add_pow (by simp)]
  simp only [one_pow, mul_one, finset_sum_coeff, coeff_mul_natCast, coeff_X_pow, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq, mem_range]
  split_ifs with h
  · exact Function.iterate_fixed (map_natCast φ _) k
  · suffices n.choose k = 0 by simp [this]
    rw [Nat.choose_eq_zero_iff]; omega

theorem coeff_one_add_X_pow (n k : ℕ) :
    ((1 + X : SkewPolynomial R) ^ n).coeff k = (n.choose k : R) := by
  rw [add_comm, coeff_X_add_one_pow ]

theorem C_dvd_iff_dvd_coeff (r : R) (φ : SkewPolynomial R) : C r ∣ φ ↔ ∀ i, r ∣ φ.coeff i := by
  constructor
  · rintro ⟨φ, rfl⟩ c
    rw [coeff_C_mul]
    apply dvd_mul_right
  · intro h
    choose c hc using h
    classical
      let c' : ℕ → R := fun i => if i ∈ φ.support then c i else 0
      let ψ : SkewPolynomial R := ∑ i ∈ φ.support, monomial i (c' i)
      use ψ
      ext i
      simp only [c', ψ, coeff_C_mul, mem_support_iff, coeff_monomial, finset_sum_coeff,
        Finset.sum_ite_eq']
      split_ifs with hi
      · rw [hc]
      · rw [Classical.not_not] at hi
        rwa [mul_zero]

theorem smul_eq_C_mul (a : R) : a • p = C a * p := by simp [ext_iff]

theorem update_eq_add_sub_coeff {R : Type*} [Ring R] [MulSemiringAction (Multiplicative ℕ) R]
    (p : SkewPolynomial R) (n : ℕ) (a : R) :
    p.update n a = p + SkewPolynomial.C (a - p.coeff n) * SkewPolynomial.X ^ n := by
  ext
  rw [coeff_update_apply, coeff_add, coeff_C_mul_X_pow]
  split_ifs with h <;> simp [h]

end Coeff

section cast

theorem natCast_coeff_zero {n : ℕ} {R : Type*} [Semiring R]
    [MulSemiringAction (Multiplicative ℕ) R] : (n : SkewPolynomial R).coeff 0 = n := by
  simp

@[norm_cast]
theorem natCast_inj {m n : ℕ} {R : Type*} [Semiring R] [CharZero R]
    [MulSemiringAction (Multiplicative ℕ) R] :
    (↑m : SkewPolynomial R) = ↑n ↔ m = n := by
  constructor
  · intro h
    apply_fun fun p => p.coeff 0 at h
    simpa using h
  · rintro rfl
    rfl

@[simp]
theorem intCast_coeff_zero {i : ℤ} {R : Type*} [Ring R] [MulSemiringAction (Multiplicative ℕ) R] :
    (i : SkewPolynomial R).coeff 0 = i := by
  cases i <;> simp

@[norm_cast]
theorem intCast_inj {m n : ℤ} {R : Type*} [Ring R] [CharZero R]
    [MulSemiringAction (Multiplicative ℕ) R] : (↑m : SkewPolynomial R) = ↑n ↔ m = n := by
  constructor
  · intro h
    apply_fun fun p => p.coeff 0 at h
    simpa using h
  · rintro rfl
    rfl

end cast

instance charZero [CharZero R] [MulSemiringAction (Multiplicative ℕ) R] :
    CharZero (SkewPolynomial R) where cast_injective _x _y := natCast_inj.mp

instance charP {p : ℕ} [MulSemiringAction (Multiplicative ℕ) R] [CharP R p] :
    CharP (SkewPolynomial R) p where
  cast_eq_zero_iff n := by
    rw [← CharP.cast_eq_zero_iff R, ← C_inj (R := R), ← CRingHom_eq_C, map_natCast, C_0]

end SkewPolynomial

--#lint
