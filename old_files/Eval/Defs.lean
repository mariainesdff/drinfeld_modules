/-
Copyright (c) 2025 María Inés de Frutos-Fernández, Xavier Généreux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: María Inés de Frutos-Fernández, Xavier Généreux
-/
import DrinfeldModules.ForMathlib.Algebra.SkewPolynomial.Coeff
import Mathlib.Algebra.Group.Nat.Hom
import Mathlib.Algebra.GroupWithZero.Associated

set_option autoImplicit false -- DO NOT DELETE BEFORE PRing


/-!
# Evaluating a polynomial

TODO: update docstring

## Main definitions
* `SkewPolynomial.eval₂`: evaluate `p : SkewPolynomial R` in `S` given a ring hom `f : R →+* S`
  and `x : S`.
* `SkewPolynomial.eval`: evaluate `p : SkewPolynomial R` given `x : R`.
* `SkewPolynomial.IsRoot`: `x : R` is a root of `p : SkewPolynomial R`.
* `SkewPolynomial.comp`: compose two skew polynomials `p q : SkewPolynomial R` by evaluating `p`
  at `q`.
* `SkewPolynomial.map`: apply `f : R →+* S` to the coefficients of `p : SkewPolynomial R`.

We also provide the following bundled versions:
* `SkewPolynomial.eval₂AddMonoidHom`, `SkewPolynomial.eval₂RingHom`
* `SkewPolynomial.evalRingHom`
* `SkewPolynomial.compRingHom`
* `SkewPolynomial.mapRingHom`

We include results on applying the definitions to `C`, `X` and ring operations.

-/

noncomputable section

open Finset SkewMonoidAlgebra

namespace SkewPolynomial

universe u v w y

variable {R : Type u} {S : Type v} {T : Type w} {ι : Type y} {a b : R} {m n : ℕ}

section Semiring

variable [Semiring R] {p q r : SkewPolynomial R}

section

variable [Semiring S] [MulSemiringAction (Multiplicative ℕ) S]
variable (f : R →+* S) (x : S)

/-- Evaluate a polynomial `p` given a ring hom `f` from the scalar ring
  to the target and a value `x` for the variable in the target -/
irreducible_def eval₂ (p : SkewPolynomial R) : S :=
  p.sum fun e a => f a * φ^[e] x

theorem eval₂_eq_sum {f : R →+* S} {x : S} : p.eval₂ f x = p.sum fun e a => f a * φ^[e] x := by
  rw [eval₂_def]

theorem eval₂_congr {f g : R →+* S} {s t : S}
    {φ ψ : SkewPolynomial R} : f = g → s = t → φ = ψ → eval₂ f s φ = eval₂ g t ψ := by
  rintro rfl rfl rfl; rfl

@[simp]
theorem eval₂_zero : (0 : SkewPolynomial R).eval₂ f x = 0 := by simp [eval₂_eq_sum]

@[simp]
theorem eval₂_C : (C a).eval₂ f x = f a * x := by
  simp [eval₂_eq_sum]

@[simp]
theorem eval₂_X : X.eval₂ f x = φ x := by simp [eval₂_eq_sum]

@[simp]
theorem eval₂_monomial {n : ℕ} {r : R} : (monomial n r).eval₂ f x = f r * (φ x) ^ n := by
  simp [eval₂_eq_sum]

@[simp]
theorem eval₂_X_pow [MulSemiringAction (Multiplicative ℕ) R] {n : ℕ} :
    (X ^ n).eval₂ f x = (φ x) ^ n := by
  rw [X_pow_eq_monomial]
  convert eval₂_monomial f x (n := n) (r := 1)
  simp

@[simp]
theorem eval₂_add : (p + q).eval₂ f x = p.eval₂ f x + q.eval₂ f x := by
  simp only [eval₂_eq_sum]
  apply sum_add_index <;> simp [add_mul]

@[simp]
theorem eval₂_one [MulSemiringAction (Multiplicative ℕ) R] :
    (1 : SkewPolynomial R).eval₂ f x = 1 := by rw [← C_1, eval₂_C, f.map_one]

/-- `eval₂AddMonoidHom (f : R →+* S) (x : S)` is the `AddMonoidHom` from
`SkewPolynomial R` to `S` obtained by evaluating the pushforward of `p` along `f` at `x`. -/
@[simps]
def eval₂AddMonoidHom : SkewPolynomial R →+ S where
  toFun := eval₂ f x
  map_zero' := eval₂_zero _ _
  map_add' _ _ := eval₂_add _ _

@[simp]
theorem eval₂_natCast [MulSemiringAction (Multiplicative ℕ) R] (n : ℕ) :
    (n : SkewPolynomial R).eval₂ f x = n := by
  induction n with
  | zero => simp only [eval₂_zero, Nat.cast_zero]
  | succ n ih => rw [n.cast_succ, eval₂_add, ih, eval₂_one, n.cast_succ]

@[simp]
lemma eval₂_ofNat [MulSemiringAction (Multiplicative ℕ) R] (n : ℕ)
    [n.AtLeastTwo] (f : R →+* S) (a : S) :
    (ofNat(n) : SkewPolynomial R).eval₂ f a = ofNat(n) := by
  simp [OfNat.ofNat]

variable [Semiring T]

theorem eval₂_sum (p : SkewPolynomial T) (g : ℕ → T → SkewPolynomial R) (x : S) :
    (p.sum g).eval₂ f x = p.sum fun n a => (g n a).eval₂ f x := by
  let T : SkewPolynomial R →+ S :=
    { toFun := eval₂ f x
      map_zero' := eval₂_zero _ _
      map_add' := fun p q => eval₂_add _ _ }
  have A : ∀ y, eval₂ f x y = T y := fun y => rfl
  simp only [A]
  rw [sum_def', SkewMonoidAlgebra.map_sum, sum]

theorem eval₂_list_sum (l : List (SkewPolynomial R)) (x : S) :
    eval₂ f x l.sum = (l.map (eval₂ f x)).sum :=
  map_list_sum (eval₂AddMonoidHom f x) l

theorem eval₂_multiset_sum (s : Multiset (SkewPolynomial R)) (x : S) :
    eval₂ f x s.sum = (s.map (eval₂ f x)).sum :=
  map_multiset_sum (eval₂AddMonoidHom f x) s

theorem eval₂_finset_sum (s : Finset ι) (g : ι → SkewPolynomial R) (x : S) :
    (∑ i ∈ s, g i).eval₂ f x = ∑ i ∈ s, (g i).eval₂ f x :=
  map_sum (eval₂AddMonoidHom f x) _ _

/-
-- TODO (maybe): fix statement. I don't see a simple closed formula to express this.
theorem eval₂_mul_noncomm [MulSemiringAction (Multiplicative ℕ) R]
    (hf : ∀ k, Commute (f <| q.coeff k) x) :
    eval₂ f x (p * q) = eval₂ f x p * eval₂ f x (q.map φ) := by
  --simp only [eval₂_def, sum_def, coeff_mul, _root_.map_sum, map_mul]
  simp only [eval₂_def, map, RingHom.coe_comp,Function.comp_apply]

  simp only [sum_def,  CRingHom_eq_C, finset_sum_coeff, coeff_C_mul, coeff_X_pow,
    mul_ite, mul_one, mul_zero, sum_ite_eq, mem_support_iff, ne_eq]

  --simp? [coeff_mul]

  calc
    ∑ n ∈ (p * q).support, f ((p * q).coeff n) * x ^ n
    _ = ∑ n ∈ p.support ∪ q.support, f ((p * q).coeff n) * x ^ n := by
      simp only [coeff_mul, _root_.map_sum, map_mul]
      sorry
    _ = ∑ x_1 ∈ p.support ∪ q.support, (∑ x ∈ antidiagonal x_1, f (p.coeff x.1) *
        f ((⇑φ)^[x.1] (q.coeff x.2))) * x ^ x_1 := sorry
    _ = (∑ n ∈ p.support, f (p.coeff n) * x ^ n) *
          ∑ x_1 ∈ (∑ n ∈ q.support, C (Multiplicative.ofAdd 1 • q.coeff n) * X ^ n).support,
            f (if x_1 ∈ q.support then Multiplicative.ofAdd 1 • q.coeff x_1 else 0) * x ^ x_1 :=
      by sorry
  sorry
-/

--TODO: golf
@[simp]
theorem eval₂_mul_X_pow [MulSemiringAction (Multiplicative ℕ) R] (n : ℕ) :
    eval₂ f x (p * X ^ n) = eval₂ f x p * (φ x) ^ n := by
  simp only [eval₂_def, sum_def]
  simp_rw [coeff_mul_X_pow']
  calc
    ∑ k ∈ (p * X ^ n).support, f (if n ≤ k then p.coeff (k- n) else 0) * (φ x) ^ k
    _ = ∑ k ∈ (p * X ^ n).support, f (if n ≤ k then p.coeff (k - n) else 0) * (φ x) ^ (k - n) *
        (φ x) ^ n := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [mul_assoc]
      congr
      by_cases hkn : n ≤ k
      · rw [← pow_add]
        congr
        omega
      · aesop (add norm coeff_mul_X_pow')
    _ = (∑ k ∈ (p * X ^ n).support, f (if n ≤ k then p.coeff (k - n) else 0) * (φ x) ^ (k - n)) *
        (φ x) ^ n := by rw [Finset.sum_mul]
    _ = (∑ k ∈ p.support, f (p.coeff k) * (φ x) ^ k) * (φ x) ^ n := by
      congr 1
      rw [eq_comm]
      refine sum_of_injOn (fun k ↦ k + n) (fun _ _ _ _ h ↦ Nat.add_right_cancel h) ?_ ?_ (by aesop)
      · intro k hk
        simp only [SetLike.mem_coe, mem_support_iff, ne_eq] at hk ⊢
        rw [coeff_mul_X_pow]
        exact hk
      · intro k hk hk'
        simp only [mem_support_iff, ne_eq, Set.mem_image, SetLike.mem_coe, not_exists,
          not_and] at hk hk'
        split_ifs with hkn
        · specialize hk' (k - n)
          simp only [hkn, Nat.sub_add_cancel, not_true_eq_false, imp_false, not_not] at hk'
          simp [hk']
        · simp

@[simp]
theorem eval₂_mul_X [MulSemiringAction (Multiplicative ℕ) R] :
    eval₂ f x (p * X) = eval₂ f x p * (φ x) := by
  rw [← pow_one X, eval₂_mul_X_pow, pow_one]

/- -- This statement is worng; there does not seem to be a simple statement.
theorem eval₂_mul_C' [MulSemiringAction (Multiplicative ℕ) R] (h : Commute (f a) x) :
    eval₂ f x (p * C a) = eval₂ f x p * f a := by
  simp only [eval₂_def, sum_def, coeff_mul_C, map_mul]
  by_cases ha : a = 0
  · simp [ha]
  · rw [Finset.sum_mul]
    apply Finset.sum_congr
    · sorry
    · intro n hn
      sorry -/

/- theorem eval₂_list_prod_noncomm [MulSemiringAction (Multiplicative ℕ) R]
    (ps : List (SkewPolynomial R)) (hf : ∀ p ∈ ps, ∀ (k), Commute (f <| coeff p k) x) :
    eval₂ f x ps.prod = (ps.map (SkewPolynomial.eval₂ f x)).prod := by
  induction ps using List.reverseRecOn with
  | nil => simp
  | append_singleton ps p ihp =>
    simp only [List.forall_mem_append, List.forall_mem_singleton] at hf
    simp [eval₂_mul_noncomm _ _ hf.2, ihp hf.1]

/-- `eval₂` as a `RingHom` for noncommutative rings -/
@[simps]
def eval₂RingHom' [MulSemiringAction (Multiplicative ℕ) R] (f : R →+* S) (x : S)
    (hf : ∀ a, Commute (f a) x) : SkewPolynomial R →+* S where
  toFun := eval₂ f x
  map_add' _ _ := eval₂_add _ _
  map_zero' := eval₂_zero _ _
  map_mul' _p q := eval₂_mul_noncomm f x fun k => hf <| coeff q k
  map_one' := eval₂_one _ _ -/

end

/-!
We next prove that eval₂ is multiplicative
as long as target ring is commutative
(even if the source ring is not).
-/


/- section Eval₂

section

variable [MulSemiringAction (Multiplicative ℕ) R] [CommSemiring S] (f : R →+* S) (x : S)

/- @[simp]
theorem eval₂_mul  :
    (p * q).eval₂ f x = p.eval₂ f x * q.eval₂ f x :=
  eval₂_mul_noncomm _ _ fun _k => Commute.all _ _ -/

theorem eval₂_mul_eq_zero_of_left (q : SkewPolynomial R) (hp : p.eval₂ f x = 0) :
    (p * q).eval₂ f x = 0 := by
  rw [eval₂_mul f x]
  exact mul_eq_zero_of_left hp (q.eval₂ f x)

theorem eval₂_mul_eq_zero_of_right (p : SkewPolynomial R) (hq : q.eval₂ f x = 0) :
    (p * q).eval₂ f x = 0 := by
  rw [eval₂_mul f x]
  exact mul_eq_zero_of_right (p.eval₂ f x) hq

/-- `eval₂` as a `RingHom` -/
def eval₂RingHom (f : R →+* S) (x : S) : SkewPolynomial R →+* S :=
  { eval₂AddMonoidHom f x with
    map_one' := eval₂_one _ _
    map_mul' := fun _ _ => eval₂_mul _ _ }

@[simp]
theorem coe_eval₂RingHom (f : R →+* S) (x) :
    ⇑(eval₂RingHom f x) = eval₂ f x := rfl

theorem eval₂_pow (n : ℕ) : (p ^ n).eval₂ f x = p.eval₂ f x ^ n :=
  (eval₂RingHom _ _).map_pow _ _

@[gcongr]
theorem eval₂_dvd : p ∣ q → eval₂ f x p ∣ eval₂ f x q := map_dvd (eval₂RingHom f x)

theorem eval₂_eq_zero_of_dvd_of_eval₂_eq_zero (h : p ∣ q) (h0 : eval₂ f x p = 0) :
    eval₂ f x q = 0 :=
  zero_dvd_iff.mp (h0 ▸ eval₂_dvd f x h)

theorem eval₂_list_prod (l : List (SkewPolynomial R)) (x : S) :
    eval₂ f x l.prod = (l.map (eval₂ f x)).prod := map_list_prod (eval₂RingHom f x) l

end

end Eval₂ -/

section Eval

variable [MulSemiringAction (Multiplicative ℕ) R] {x : R}

/-- `eval x p` is the evaluation of the polynomial `p` at `x` -/
def eval (x : R) (p : SkewPolynomial R) : R :=
  eval₂ (RingHom.id _) x p

@[simp]
theorem eval₂_id : eval₂ (RingHom.id _) x p = p.eval x := rfl

theorem eval_eq_sum : p.eval x = p.sum fun e a => a * (φ x) ^ e := by
  rw [eval, eval₂_eq_sum]
  rfl

@[simp]
theorem eval₂_at_apply {S : Type*} [Semiring S] [MulSemiringAction (Multiplicative ℕ) S]
    [MulActionHomClass (R →+* S) (Multiplicative ℕ) R S]
    (f : R →+* S) (r : R) : p.eval₂ f (f r) = f (p.eval r) := by
  rw [eval₂_eq_sum, eval_eq_sum, sum_def', sum_def', SkewMonoidAlgebra.map_sum f]
  simp [f.map_mul, f.map_pow]

@[simp]
theorem eval₂_at_one {S : Type*} [Semiring S] [MulSemiringAction (Multiplicative ℕ) S]
    [MulActionHomClass (R →+* S) (Multiplicative ℕ) R S] (f : R →+* S) :
    p.eval₂ f 1 = f (p.eval 1) := by
  convert eval₂_at_apply (p := p) f 1
  simp

@[simp]
theorem eval₂_at_natCast {S : Type*} [Semiring S] [MulSemiringAction (Multiplicative ℕ) S]
    [MulActionHomClass (R →+* S) (Multiplicative ℕ) R S] (f : R →+* S) (n : ℕ) :
    p.eval₂ f n = f (p.eval n) := by
  convert eval₂_at_apply (p := p) f n
  simp

@[simp]
theorem eval₂_at_ofNat {S : Type*} [Semiring S] [MulSemiringAction (Multiplicative ℕ) S]
    [MulActionHomClass (R →+* S) (Multiplicative ℕ) R S] (f : R →+* S) (n : ℕ) [n.AtLeastTwo] :
    p.eval₂ f ofNat(n) = f (p.eval (ofNat(n))) := by
  simp [OfNat.ofNat]

@[simp]
theorem eval_C : (C a).eval x = a := eval₂_C _ _

@[simp]
theorem eval_natCast {n : ℕ} :
    (n : SkewPolynomial R).eval x = n := by simp only [← C_eq_natCast, eval_C]

@[simp]
lemma eval_ofNat (n : ℕ) [n.AtLeastTwo] (a : R) :
    (ofNat(n) : SkewPolynomial R).eval a = ofNat(n) := by
  simp only [OfNat.ofNat, eval_natCast]

@[simp]
theorem eval_X : X.eval x = φ x :=
  eval₂_X _ _

@[simp]
theorem eval_monomial {n a} : (monomial n a).eval x = a * (φ x) ^ n :=
  eval₂_monomial _ _

@[simp]
theorem eval_zero : (0 : SkewPolynomial R).eval x = 0 :=
  eval₂_zero _ _

@[simp]
theorem eval_add : (p + q).eval x = p.eval x + q.eval x :=
  eval₂_add _ _

@[simp]
theorem eval_one : (1 : SkewPolynomial R).eval x = 1 := eval₂_one _ _

@[simp]
theorem eval_C_mul : (C a * p).eval x = a * p.eval x := by
  induction p using SkewPolynomial.induction_on' with
  | add p q ph qh => simp only [mul_add, eval_add, ph, qh]
  | monomial n b => simp only [mul_assoc, C_mul_monomial, eval_monomial]

@[simp]
theorem eval_natCast_mul {n : ℕ} : ((n : SkewPolynomial R) * p).eval x = n * p.eval x := by
  rw [← C_eq_natCast, eval_C_mul]

@[simp]
theorem eval_mul_X : (p * X).eval x = p.eval x * φ x := eval₂_mul_X ..

@[simp]
theorem eval_mul_X_pow {k : ℕ} : (p * X ^ k).eval x = p.eval x * φ x ^ k := by
  induction k with
  | zero => simp
  | succ k ih => simp [pow_succ, ← mul_assoc, ih]

/-- Polynomial evaluation commutes with `List.sum`. -/
theorem eval_listSum (l : List (SkewPolynomial R)) (x : R) : eval x l.sum = (l.map (eval x)).sum :=
  eval₂_list_sum ..

/-- Polynomial evaluation commutes with `Multiset.sum`. -/
theorem eval_multisetSum (s : Multiset (SkewPolynomial R)) (x : R) :
    eval x s.sum = (s.map (eval x)).sum :=
  eval₂_multiset_sum ..

theorem eval_sum (p : SkewPolynomial R) (f : ℕ → R → SkewPolynomial R) (x : R) :
    (p.sum f).eval x = p.sum fun n a => (f n a).eval x :=
  eval₂_sum _ _ _ _

theorem eval_finset_sum (s : Finset ι) (g : ι → SkewPolynomial R) (x : R) :
    (∑ i ∈ s, g i).eval x = ∑ i ∈ s, (g i).eval x :=
  eval₂_finset_sum _ _ _ _

/-- `IsRoot p x` implies `x` is a root of `p`. The evaluation of `p` at `x` is zero -/
def IsRoot (p : SkewPolynomial R) (a : R) : Prop :=
  p.eval a = 0

instance IsRoot.decidable [DecidableEq R] : Decidable (IsRoot p a) := by
  unfold IsRoot; infer_instance

@[simp]
theorem IsRoot.def : IsRoot p a ↔ p.eval a = 0 :=
  Iff.rfl

theorem IsRoot.eq_zero (h : IsRoot p x) : eval x p = 0 :=
  h

/- theorem IsRoot.dvd {R : Type*} [CommSemiring R] [MulSemiringAction (Multiplicative ℕ) R]
    {p q : SkewPolynomial R} {x : R} (h : p.IsRoot x) (hpq : p ∣ q) : q.IsRoot x := by
  rwa [IsRoot, eval, eval₂_eq_zero_of_dvd_of_eval₂_eq_zero _ _ hpq] -/

theorem not_isRoot_C (r a : R) (hr : r ≠ 0) : ¬IsRoot (C r) a := by simpa using hr

theorem eval_surjective (x : R) : Function.Surjective <| eval x := fun y => ⟨C y, eval_C⟩

end Eval

section Basic

variable [MulSemiringAction (Multiplicative ℕ) R]

-- TODO: move to Basic file
lemma smul_def (n : Multiplicative ℕ) (p : SkewPolynomial R) :
    n • p = (p.sum fun (k : ℕ) (a : R) => (monomial k) (n • a)) := by
  ext d
  simp only [coeff_smul, coeff_sum]
  simp only [coeff_monomial, sum_def]
  rw [eq_comm, sum_ite_eq' p.support d (fun x => n • p.coeff x)]
  split_ifs with h
  · rfl
  · simp only [mem_support_iff, ne_eq, not_not] at h
    simp only [h, smul_zero]
/-
instance : MulActionHomClass (R →+* SkewPolynomial R) (Multiplicative ℕ) R (SkewPolynomial R) where
  map_smulₛₗ f n r := by
    rw [id_eq, smul_def, ← sum_monomial_eq (f (n • r))]
    simp? [sum_def]
    sorry -/


-- TODO: move
@[simp]
lemma smul_X (n : Multiplicative ℕ) : n • (X : SkewPolynomial R) = X := by
  simp [smul_def, monomial_one_one_eq_X]

-- TODO: move
@[simp]
lemma smul_C (n : Multiplicative ℕ) (a : R) : n • (C a) = C (n • a) := by
  simp [smul_def]

end Basic

end Semiring

section CommSemiring

section Eval

section

variable [CommSemiring R] [MulSemiringAction (Multiplicative ℕ) R] {p q : SkewPolynomial R}
  {x : R} [CommSemiring S] (f : R →+* S)

/-- `eval r`, regarded as an additive monoid homomorphism from `SkewPolynomial R` to `R`. -/
def evalAddMonoidHom : R → SkewPolynomial R →+ R :=
  eval₂AddMonoidHom (RingHom.id _)

@[simp]
theorem coe_evalAddMonoidHom (r : R) :
    (evalAddMonoidHom r : SkewPolynomial R → R) = eval r := rfl

/- @[simp]
theorem eval_mul : (p * q).eval x = p.eval x * q.eval x :=
  eval₂_mul _ _

@[simp]
theorem eval_pow (n : ℕ) : (p ^ n).eval x = p.eval x ^ n :=
  eval₂_pow _ _ _
 -/

theorem eval_X_pow (n : ℕ) : (X ^ n : SkewPolynomial R).eval x = φ x ^ n := by
  simp only [eval, eval₂_X_pow]

@[simp]
theorem eval_geom_sum {n : ℕ} {x : R} :
    eval x (∑ i ∈ range n, X ^ i) = ∑ i ∈ range n, φ x ^ i := by
  simp [eval_finset_sum, eval_X_pow]

variable [NoZeroDivisors R]

/- lemma root_mul : IsRoot (p * q) a ↔ IsRoot p a ∨ IsRoot q a := by
  sorry --simp_rw [IsRoot, eval_mul, mul_eq_zero] -/

/- lemma root_or_root_of_root_mul (h : IsRoot (p * q) a) : IsRoot p a ∨ IsRoot q a :=
  root_mul.1 h -/

end

end Eval

-- Only work in comm case
/- section Map

variable [CommSemiring R] [CommSemiring S] (f : R →+* S)

protected theorem map_multiset_prod (m : Multiset SkewPolynomial R) :
    m.prod.map f = (m.map <| map f).prod :=
  Eq.symm <| Multiset.prod_hom _ (mapRingHom f).toMonoidHom

protected theorem map_prod {ι : Type*} (g : ι → SkewPolynomial R) (s : Finset ι) :
    (∏ i ∈ s, g i).map f = ∏ i ∈ s, (g i).map f :=
  map_prod (mapRingHom f) _ _

end Map -/

end CommSemiring

section Ring

variable [Ring R] [MulSemiringAction (Multiplicative ℕ) R] {p q r : SkewPolynomial R} [Ring S]
  [MulSemiringAction (Multiplicative ℕ) S]

@[simp]
theorem eval₂_at_intCast [MulActionHomClass (R →+* S) (Multiplicative ℕ) R S] (f : R →+* S)
    (n : ℤ) : p.eval₂ f n = f (p.eval n) := by
  convert eval₂_at_apply (p := p) f n
  simp

@[simp]
theorem eval₂_neg (f : R →+* S) {x : S} : (-p).eval₂ f x = -p.eval₂ f x := by
  rw [eq_neg_iff_add_eq_zero, ← eval₂_add, neg_add_cancel, eval₂_zero]

@[simp]
theorem eval₂_intCast (f : R →+* S) (x : S) (n : ℤ) :
    (n : SkewPolynomial R).eval₂ f x = n := by
  obtain ⟨k, hk⟩ := n.eq_nat_or_neg
  rcases hk with hk | hk
  · simp [hk]
  · simp [hk, eval₂_neg]

@[simp]
theorem eval_intCast {n : ℤ} {x : R} : (n : SkewPolynomial R).eval x = n := by
  simp only [← C_eq_intCast, eval_C]

@[simp]
theorem eval₂_sub (f : R →+* S) {x : S} :
    (p - q).eval₂ f x = p.eval₂ f x - q.eval₂ f x := by
  rw [sub_eq_add_neg, eval₂_add, eval₂_neg, sub_eq_add_neg]

@[simp]
theorem eval_neg (p : SkewPolynomial R) (x : R) : (-p).eval x = -p.eval x :=
  eval₂_neg _

@[simp]
theorem eval_sub (p q : SkewPolynomial R) (x : R) : (p - q).eval x = p.eval x - q.eval x :=
  eval₂_sub _

theorem root_X_sub_C : IsRoot (X - C a) b ↔ a = φ b := by
  rw [IsRoot.def, eval_sub, eval_X, eval_C, sub_eq_zero, eq_comm]

end Ring

section Semiring

variable [Semiring R]

section MulSemiringAction

variable [Nontrivial R] [MulSemiringAction (Multiplicative ℕ) R]

-- Acts on coefficients (TODO: golf, move to correct file)
instance: MulSemiringAction (Multiplicative ℕ) (SkewPolynomial R) where
  one_smul r := by simp [smul_def]
  mul_smul n m p := by
    induction p using SkewPolynomial.induction_on with
    | C r =>
      simp only [smul_def, smul_zero, monomial_zero_left, map_zero, sum_C_index, C_inj]
      exact mul_smul n m r
    | add p q hp hq =>
      ext d
      simp only [ext_iff, coeff_smul] at hp hq
      simp [coeff_smul, hp, hq]
    | monomial k r h =>
      by_cases hr : r = 0
      · simp [hr]
      · simp only [smul_def, sum_def, coeff_C_mul, coeff_X_pow, mul_ite, mul_one,
          mul_zero, smul_ite, smul_zero, finset_sum_coeff]
        simp only [support_C_mul_X_pow _ hr, sum_singleton, ↓reduceIte]
        by_cases hmr : m • r = 0
        · simp [mul_smul n m r, hmr]
        · simp [support_monomial _ hmr, sum_singleton,mul_smul n m r, coeff_monomial]
  smul_zero r := by simp
  smul_add n p q := by
    ext d
    simp only [coeff_smul, coeff_add, smul_add]
  smul_one n := by simp [smul_def, sum_def, ← C_1,  support_C one_ne_zero]
  smul_mul n p q := by
    ext d
    simp only [coeff_smul, coeff_mul]
    simp only [Finset.smul_sum, smul_mul']
    apply Finset.sum_congr rfl
    intro k hk
    congr 1
    induction k.1 with
    | zero => simp
    | succ k hk =>
      simp [-Function.iterate_succ, Function.iterate_succ', ← hk, ← mul_smul, mul_comm]

-- TODO: rename, move
lemma phi_X : φ (X : SkewPolynomial R) = X := by
  simp [MulSemiringAction.toRingHom_apply, smul_X]
section Comp

/-- The composition of polynomials as a polynomial. -/
def comp (p q : SkewPolynomial R) : SkewPolynomial R :=
  p.eval₂ CRingHom q

variable {p q r : SkewPolynomial R}

theorem comp_eq_sum_left : p.comp q = p.sum fun e a => C a * φ q ^ e := by
  simp_rw [comp, ← CRingHom_eq_C, eval₂_eq_sum]

@[simp]
theorem comp_X : p.comp X = p := by
  simp [comp, eval₂_def, CRingHom_eq_C, sum_C_mul_X_pow_eq]

@[simp]
theorem X_comp : X.comp p = φ p :=
  eval₂_X _ _

-- TODO: add missing map_sum lemma
@[simp]
theorem comp_C : p.comp (C a) = C (p.eval a) := by
  simp only [comp, ← CRingHom_eq_C]
  simp only [eval₂_def, eval, sum_def, _root_.map_sum]
  apply Finset.sum_congr rfl
  intro d hd
  simp [map_mul, map_pow, CRingHom_eq_C, smul_C]

@[simp]
theorem C_comp : (C a).comp p = C a :=
  eval₂_C _ _

@[simp]
theorem natCast_comp {n : ℕ} : (n : SkewPolynomial R).comp p = n := by rw [← C_eq_natCast, C_comp]

@[simp]
theorem ofNat_comp (n : ℕ) [n.AtLeastTwo] : (ofNat(n) : SkewPolynomial R).comp p = n :=
  natCast_comp

@[simp]
theorem comp_zero : p.comp (0 : SkewPolynomial R) = C (p.eval 0) := by rw [← C_0, comp_C]

@[simp]
theorem zero_comp : comp (0 : SkewPolynomial R) p = 0 := by rw [← C_0, C_comp]

@[simp]
theorem comp_one : p.comp 1 = C (p.eval 1) := by rw [← C_1, comp_C]

@[simp]
theorem one_comp : comp (1 : SkewPolynomial R) p = 1 := by rw [← C_1, C_comp]

@[simp]
theorem add_comp : (p + q).comp r = p.comp r + q.comp r :=
  eval₂_add _ _

@[simp]
theorem monomial_comp (n : ℕ) : (monomial n a).comp p = C a * φ p ^ n :=
  eval₂_monomial _ _

@[simp]
theorem mul_X_comp : (p * X).comp r = p.comp r * φ r := by
  induction p using SkewPolynomial.induction_on' with
  | add p q hp hq => simp only [hp, hq, add_mul, add_comp]
  | monomial n b => simp only [pow_succ, mul_assoc, monomial_mul_X, monomial_comp]

@[simp]
theorem X_pow_comp {k : ℕ} : (X ^ k).comp p = φ p ^ k := by
  induction k with
  | zero => simp
  | succ k ih => simp [pow_succ, mul_X_comp, ih]

@[simp]
theorem mul_X_pow_comp {k : ℕ} : (p * X ^ k).comp r = p.comp r * φ r ^ k := by
  induction k with
  | zero => simp
  | succ k ih => simp [ih, pow_succ, ← mul_assoc, mul_X_comp]

@[simp]
theorem C_mul_comp : (C a * p).comp r = C a * p.comp r := by
  induction p using SkewPolynomial.induction_on' with
  | add p q hp hq => simp [hp, hq, mul_add]
  | monomial n b =>
    simp only [C_mul_monomial, monomial_comp]
    simp [← CRingHom_eq_C, mul_assoc]

@[simp]
theorem natCast_mul_comp {n : ℕ} : ((n : SkewPolynomial R) * p).comp r = n * p.comp r := by
  rw [← C_eq_natCast, C_mul_comp]

theorem mul_X_add_natCast_comp {n : ℕ} :
    (p * (X + (n : SkewPolynomial R))).comp q = p.comp q * (φ q + n) := by
  rw [mul_add, add_comp, mul_X_comp, ← Nat.cast_comm, natCast_mul_comp, Nat.cast_comm, mul_add]

/- -- Fix statement
@[simp]
theorem mul_comp {R : Type*} [CommSemiring R] [MulSemiringAction (Multiplicative ℕ) R]
    (p q r : SkewPolynomial R) : (p * q).comp r = p.comp r * q.comp r := by
  simp only [comp]
  simp [eval₂_def]
  sorry --eval₂_mul _ _

-- Fix statement
@[simp]
theorem mul_comp_neg_X {R : Type*} [Ring R] [MulSemiringAction (Multiplicative ℕ) R]
    (p q : SkewPolynomial R) : (p * q).comp (-X) = p.comp (-X) * q.comp (-X) :=
  sorry --eval₂_mul_noncomm C (-X) fun _ ↦ Commute.symm (commute_X _).neg_left -/

/- @[simp]
theorem pow_comp {R : Type*} [CommSemiring R] [MulSemiringAction (Multiplicative ℕ) R]
    (p q : SkewPolynomial R) (n : ℕ) : (p ^ n).comp q = p.comp q ^ n :=
  (MonoidHom.mk (OneHom.mk (fun r : SkewPolynomial R => r.comp q) one_comp)
    fun r s => mul_comp r s q).map_pow p n

theorem comp_assoc {R : Type*} [CommSemiring R] [MulSemiringAction (Multiplicative ℕ) R]
    (φ ψ χ : SkewPolynomial R) : (φ.comp ψ).comp χ = φ.comp (ψ.comp χ) := by
  refine SkewPolynomial.induction_on φ ?_ ?_ ?_ <;>
    · intros
      simp_all only [add_comp, mul_comp, C_comp, X_comp, pow_succ, ← mul_assoc] -/

@[simp] lemma sum_comp (s : Finset ι) (p : ι → SkewPolynomial R) (q : SkewPolynomial R) :
    (∑ i ∈ s, p i).comp q = ∑ i ∈ s, (p i).comp q := SkewPolynomial.eval₂_finset_sum _ _ _ _

end Comp

end MulSemiringAction

section Map

variable {p q : SkewPolynomial R} [Semiring S] (f : R →+* S)

/-- `map f p` maps a polynomial `p` across a ring hom `f` -/
def map [Nontrivial S] [MulSemiringAction (Multiplicative ℕ) S] :
    SkewPolynomial R → SkewPolynomial S := eval₂ (CRingHom.comp f) X

@[simp]
theorem eval₂_X_mul [Nontrivial R] [MulSemiringAction (Multiplicative ℕ) R]
    [MulSemiringAction (Multiplicative ℕ) S] (x : S) :
    eval₂ f x (X * p) = eval₂ f x (p.map φ) * φ x := by
  rw [X_mul, eval₂_mul_X]
  simp only [MulSemiringAction.toRingHom_apply, eval₂, map, RingHom.coe_comp, Function.comp_apply]
  simp [C_mul_X_pow_eq_monomial, CRingHom_eq_C]

variable [Nontrivial S]

@[simp]
theorem map_C [MulSemiringAction (Multiplicative ℕ) S] :
    (C a).map f = C (f a) := eval₂_C _ _

@[simp]
theorem map_X [MulSemiringAction (Multiplicative ℕ) S] : X.map f = X := by
  convert eval₂_X _ _; rw [phi_X]

@[simp]
theorem map_monomial [MulSemiringAction (Multiplicative ℕ) S] {n a} :
    (monomial n a).map f = monomial n (f a) := by
  dsimp only [map]
  rw [eval₂_monomial, ← C_mul_X_pow_eq_monomial, phi_X]; rfl

@[simp]
protected theorem map_zero [MulSemiringAction (Multiplicative ℕ) S] :
    (0 : SkewPolynomial R).map f = 0 := eval₂_zero _ _

@[simp]
protected theorem map_add [MulSemiringAction (Multiplicative ℕ) S] :
    (p + q).map f = p.map f + q.map f := eval₂_add _ _

@[simp]
protected theorem map_one [MulSemiringAction (Multiplicative ℕ) R]
    [MulSemiringAction (Multiplicative ℕ) S] : (1 : SkewPolynomial R).map f = 1 :=
  eval₂_one _ _

/-- `Polynomial.map` as a `AddHom`. -/
def mapAddMonoidHom [MulSemiringAction (Multiplicative ℕ) R]
    [MulSemiringAction (Multiplicative ℕ) S] (f : R →+* S) :
    SkewPolynomial R →+ SkewPolynomial S where
  toFun := SkewPolynomial.map f
  map_add' _ _ := SkewPolynomial.map_add f
  map_zero' := SkewPolynomial.map_zero f

/- -- TODO: Wrong statement - delete?
@[simp]
protected theorem map_mul [MulSemiringAction (Multiplicative ℕ) R]
    [MulSemiringAction (Multiplicative ℕ) S] : (p * q).map f = p.map f * q.map f := by
  --rw [map, eval₂_mul_noncomm]
  sorry --exact fun k => (commute_X _).symm

-- `map` is a ring-hom unconditionally, and theoretically the definition could be replaced,
-- but this turns out not to be easy because `p.map f` does not resolve to `Polynomial.map`
-- if `map` is a `RingHom` instead of a plain function; the elaborator does not try to coerce
-- to a function before trying field (dot) notation (this may be technically infeasible);
-- the relevant code is (both lines): https://github.com/leanprover-community/
-- lean/blob/487ac5d7e9b34800502e1ddf3c7c806c01cf9d51/src/frontends/lean/elaborator.cpp#L1876-L1913
/-- `Polynomial.map` as a `RingHom`. -/
def mapRingHom [MulSemiringAction (Multiplicative ℕ) R] [MulSemiringAction (Multiplicative ℕ) S]
    (f : R →+* S) : SkewPolynomial R →+* SkewPolynomial S where
  toFun := SkewPolynomial.map f
  map_add' _ _ := SkewPolynomial.map_add f
  map_zero' := SkewPolynomial.map_zero f
  map_mul' _ _ := SkewPolynomial.map_mul f
  map_one' := SkewPolynomial.map_one f -/

@[simp]
theorem coe_mapAddMonoidHom [MulSemiringAction (Multiplicative ℕ) R]
    [MulSemiringAction (Multiplicative ℕ) S] (f : R →+* S) : ⇑(mapAddMonoidHom f) = map f := rfl

-- This is protected to not clash with the global `map_natCast`.
@[simp]
protected theorem map_natCast [MulSemiringAction (Multiplicative ℕ) R]
    [MulSemiringAction (Multiplicative ℕ) S] (f : R →+* S)  (n : ℕ) :
    (n : SkewPolynomial R).map f = n := by
  simp [map]

@[simp]
protected theorem map_ofNat [MulSemiringAction (Multiplicative ℕ) R]
    [MulSemiringAction (Multiplicative ℕ) S] (n : ℕ) [n.AtLeastTwo] :
    (ofNat(n) : SkewPolynomial R).map f = ofNat(n) :=
  show (n : SkewPolynomial R).map f = n by rw [SkewPolynomial.map_natCast]

/- --TODO rename to `map_dvd_map`
theorem map_dvd [MulSemiringAction (Multiplicative ℕ) R]
    [MulSemiringAction (Multiplicative ℕ) S] (f : R →+* S) {x y : SkewPolynomial R} :
    x ∣ y → x.map f ∣ y.map f :=
  _root_.map_dvd (mapAddMonoidHom f) -/

/- lemma associated_map_map [MulSemiringAction (Multiplicative ℕ) R]
    [MulSemiringAction (Multiplicative ℕ) S] (f : R →+* S) {x y : SkewPolynomial R} :
    Associated x y → Associated (x.map f) (y.map f) := .map (mapAddMonoidHom f) -/

lemma mapRingHom_comp_CRingHom {R S : Type*} [Semiring R] [Semiring S] [Nontrivial S]
    [MulSemiringAction (Multiplicative ℕ) R] [MulSemiringAction (Multiplicative ℕ) S]
    (f : R →+* S) :
    (mapAddMonoidHom f).comp CRingHom.toAddMonoidHom = (CRingHom.comp f).toAddHom := by
    ext r n
    simp [map, CRingHom_eq_C]

theorem eval₂_eq_eval_map [MulSemiringAction (Multiplicative ℕ) R]
    [MulSemiringAction (Multiplicative ℕ) S] {x : S} :
    p.eval₂ f x = (p.map f).eval x := by
  induction p using SkewPolynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n r => simp

/- protected theorem map_list_prod [MulSemiringAction (Multiplicative ℕ) R]
    [MulSemiringAction (Multiplicative ℕ) S] (L : List (SkewPolynomial R)) :
    L.prod.map f = (L.map <| map f).prod :=
  Eq.symm <| List.prod_hom _ (mapRingHom f).toMonoidHom -/

/- @[simp]
protected theorem map_pow [MulSemiringAction (Multiplicative ℕ) R]
    [MulSemiringAction (Multiplicative ℕ) S] (n : ℕ) : (p ^ n).map f = p.map f ^ n :=
  (mapRingHom f).map_pow _ _ -/

theorem eval_map (x : S) [MulSemiringAction (Multiplicative ℕ) R]
    [MulSemiringAction (Multiplicative ℕ) S] : (p.map f).eval x = p.eval₂ f x :=
  (eval₂_eq_eval_map f).symm

@[simp] lemma eval_map_apply [MulSemiringAction (Multiplicative ℕ) R]
    [MulSemiringAction (Multiplicative ℕ) S] [MulActionHomClass (R →+* S) (Multiplicative ℕ) R S]
    (x : R) : (p.map f).eval (f x) = f (p.eval x) :=
  eval_map f _ ▸ eval₂_at_apply ..

protected theorem map_sum [MulSemiringAction (Multiplicative ℕ) R]
    [MulSemiringAction (Multiplicative ℕ) S] {ι : Type*} (g : ι → SkewPolynomial R) (s : Finset ι) :
    (∑ i ∈ s, g i).map f = ∑ i ∈ s, (g i).map f :=
  map_sum (mapAddMonoidHom f) _ _

/- theorem map_comp [MulSemiringAction (Multiplicative ℕ) R]
    [MulSemiringAction (Multiplicative ℕ) S] (p q : SkewPolynomial R) :
    map f (p.comp q) = (map f p).comp (map f q) :=
  SkewPolynomial.induction_on p (by simp only [map_C, forall_const, C_comp])
    (by simp +contextual only [SkewPolynomial.map_add, add_comp, forall_const, imp_true_iff])
    (by simp +contextual only [pow_succ, ← mul_assoc, comp, forall_const,
        eval₂_mul_X, imp_true_iff, map_X, SkewPolynomial.map_mul])-/

end Map

/- @[simp]
theorem eval_comp : (p.comp q).eval x = p.eval (q.eval x) := by
  induction p using SkewPolynomial.induction_on' with
  | add r s hr hs => simp [add_comp, hr, hs]
  | monomial n a => simp; sorry -/

/- lemma isRoot_comp {p q : SkewPolynomial R} {r : R} :
    (p.comp q).IsRoot r ↔ p.IsRoot (q.eval r) := by simp_rw [IsRoot, eval_comp] -/

/-- `comp p`, regarded as an additive homomorphism from `SkewPolynomial R` to itself. -/
def compAddHom [Nontrivial R] [MulSemiringAction (Multiplicative ℕ) R] :
    SkewPolynomial R → SkewPolynomial R →+ SkewPolynomial R :=
  eval₂AddMonoidHom CRingHom

/-
@[simp]
theorem coe_compRingHom (q : SkewPolynomial R) :
    (compRingHom q : SkewPolynomial R → SkewPolynomial R) = fun p => comp p q :=
  rfl

theorem coe_compRingHom_apply (p q : SkewPolynomial R) :
    (compRingHom q : SkewPolynomial R → SkewPolynomial R) p = comp p q :=
  rfl
 -/
/- theorem root_mul_left_of_isRoot (p : SkewPolynomial R) {q : SkewPolynomial R} :
    IsRoot q a → IsRoot (p * q) a := fun H => by
  sorry --rw [IsRoot, eval_mul, IsRoot.def.1 H, mul_zero]

theorem root_mul_right_of_isRoot {p : SkewPolynomial R} (q : SkewPolynomial R) :
    IsRoot p a → IsRoot (p * q) a := fun H =>
  sorry --by rw [IsRoot, eval_mul, IsRoot.def.1 H, zero_mul]
 -/
-- It's probably not worth it to keep these, they would only work on the trivial comm case

/- theorem eval₂_multiset_prod (s : Multiset (SkewPolynomial R)) (x : S) :
    eval₂ f x s.prod = (s.map (eval₂ f x)).prod :=
  map_multiset_prod (eval₂RingHom f x) s

theorem eval₂_finset_prod (s : Finset ι) (g : ι → SkewPolynomial R) (x : S) :
    (∏ i ∈ s, g i).eval₂ f x = ∏ i ∈ s, (g i).eval₂ f x :=
  map_prod (eval₂RingHom f x) _ _

/-- Polynomial evaluation commutes with `List.prod`
-/
theorem eval_list_prod (l : List SkewPolynomial R) (x : R) :
    eval x l.prod = (l.map (eval x)).prod :=
  map_list_prod (evalRingHom x) l

/-- Polynomial evaluation commutes with `Multiset.prod`
-/
theorem eval_multiset_prod (s : Multiset SkewPolynomial R) (x : R) :
    eval x s.prod = (s.map (eval x)).prod :=
  (evalRingHom x).map_multiset_prod s

/-- Polynomial evaluation commutes with `Finset.prod`
-/
theorem eval_prod {ι : Type*} (s : Finset ι) (p : ι → SkewPolynomial R) (x : R) :
    eval x (∏ j ∈ s, p j) = ∏ j ∈ s, eval x (p j) :=
  map_prod (evalRingHom x) _ _

theorem list_prod_comp (l : List SkewPolynomial R) (q : SkewPolynomial R) :
    l.prod.comp q = (l.map fun p : SkewPolynomial R => p.comp q).prod :=
  map_list_prod (compRingHom q) _

theorem multiset_prod_comp (s : Multiset SkewPolynomial R) (q : SkewPolynomial R) :
    s.prod.comp q = (s.map fun p : SkewPolynomial R => p.comp q).prod :=
  map_multiset_prod (compRingHom q) _

theorem prod_comp {ι : Type*} (s : Finset ι) (p : ι → SkewPolynomial R) (q : SkewPolynomial R) :
    (∏ j ∈ s, p j).comp q = ∏ j ∈ s, (p j).comp q :=
  map_prod (compRingHom q) _ _

theorem isRoot_prod {R} [CommSemiring R] [IsDomain R] {ι : Type*} (s : Finset ι)
    (p : ι → SkewPolynomial R) (x : R) : IsRoot (∏ j ∈ s, p j) x ↔ ∃ i ∈ s, IsRoot (p i) x := by
  simp only [IsRoot, eval_prod, Finset.prod_eq_zero_iff] -/

/- @[gcongr]
theorem eval_dvd : p ∣ q → eval x p ∣ eval x q :=
  eval₂_dvd _ _

theorem eval_eq_zero_of_dvd_of_eval_eq_zero : p ∣ q → eval x p = 0 → eval x q = 0 :=
  eval₂_eq_zero_of_dvd_of_eval₂_eq_zero _ _ -/

end Semiring

section Ring

variable [Ring R] [MulSemiringAction (Multiplicative ℕ) R] {p q r : SkewPolynomial R}
  [Ring S] [MulSemiringAction (Multiplicative ℕ) S]

variable [Nontrivial S]

@[simp]
protected theorem map_sub (f : R →+* S) : (p - q).map f = p.map f - q.map f :=
  (mapAddMonoidHom f).map_sub p q

@[simp]
protected theorem map_neg (f : R →+* S) : (-p).map f = -p.map f :=
  (mapAddMonoidHom f).map_neg p

variable [Nontrivial R]

@[simp]
theorem neg_comp : (-p).comp q = -p.comp q :=
  eval₂_neg _

@[simp]
theorem sub_comp : (p - q).comp r = p.comp r - q.comp r :=
  eval₂_sub _

@[simp]
theorem intCast_comp (i : ℤ) : comp (i : SkewPolynomial R) p = i := by cases i <;> simp

theorem mul_X_sub_intCast_comp {n : ℕ} :
    (p * (X - (n : SkewPolynomial R))).comp q = p.comp q * (φ q - n) := by
  rw [mul_sub, sub_comp, mul_X_comp, ← Nat.cast_comm, natCast_mul_comp, Nat.cast_comm, mul_sub]


end Ring

end SkewPolynomial
