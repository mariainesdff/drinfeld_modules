-- /-
-- Copyright (c) 2025 Xavier Généreux. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: Xavier Généreux, María Inés de Frutos Fernández
-- -/
-- import Mathlib.Algebra.Algebra.Defs
-- import Mathlib.Algebra.SkewMonoidAlgebra.Basic
-- import DrinfeldModules.ForMathlib.Algebra.SkewMonoidAlgebra.Lift
-- import DrinfeldModules.ForMathlib.Algebra.SkewMonoidAlgebra.Support
-- /-!
-- # Univariate skew polynomials

-- Given a ring `R` and an action of `Multiplicative ℕ` on `R` the skew polynomials over `R`
-- are $$\sum_{i= 0}^n a_iX^n, n\geq 0, a_i\in R$$.

-- The addition is the usual addition of polynomials
-- $$\sum_{i= 0}^n a_iX^n + \sum_{i= 0}^n b_iX^n= \sum_{i= 0}^n (a_i + b_i)X^n.$$

-- Finally, given $1 \in \mathbb{Nat}$, we introduce special notation so that
-- $(\text{ofAdd} 1) \cdot a = \varphi(a)$. The multiplication is determined by
-- $$Xa = \varphi (a)X$$
-- by extending it to all polynomials in the obvious way.


-- Skew polynomials are represented as `SkewMonoidAlgebra R (Multiplicative ℕ)`,
-- where `R` is usually at least a Semiring.
-- In this file, we define `SkewPolynomial`, provide basic instances, and prove an `ext` lemma.

-- ## Notation

-- We introduce the notation `φ` to denote the action of `1` on `R`. With this notation
-- `φ^[n](a) = (ofAdd n) • a`, see `φ_iterate_apply`.

-- ## Implementation notes

-- The implementation uses `Muliplicative ℕ` instead of `ℕ` and some notion of `AddSkewMonoidAlgebra`
-- like the current implementation of `Polynomials` in Mathlib.
-- This decision was made for two reasons:
--   (1) To not have to create two essentially equivalent notions of skew monoid algebras -
--   one additive and one multiplicative
--   (2) Because we use the type class `MulSemiringAction` to specify the properties the action
--   needs to respects for associativity. There are no version of this that uses an acting
--   `AddMonoid M` and so we need to use `Multiplicative ℕ` for the action anyways.

-- For associativity to hold, there should be an instance of `MulSemiringAction (Multiplicative ℕ) R`
-- present in the context. For example, in the context of $\mathbb{F}_q$-linear polynomials,
-- this can be the $q$-th Frobenius endomorphism - so $\varphi(a) = a^q$.


-- ## Reference

-- The definition is inspired of [Add Papikian ref in `docs/references.bib`].
-- -/

-- set_option autoImplicit false -- DO NOT DELETE BEFORE PRing

-- noncomputable section

-- /- WIP:
-- These following lemmas are missing from SkewMonoidAlgebra :
-- - Finsupp.support_single_ne_zero
-- - Finsupp.support_single_subset
-- - Finsupp.single_left_inj
-- - Finsupp.support_neg
-- -/
-- open Multiplicative SkewMonoidAlgebra

-- set_option linter.unusedVariables false in
-- /-- `SkewPolynomial R φ` is the type of univariate skew polynomials over `R`.

-- Polynomials should be seen as (semi-)rings with the additional constructor `X`.
-- The embedding from `R` is called `C`. -/
-- @[nolint unusedArguments]
-- def SkewPolynomial (R : Type*) [Semiring R] (φ : R → R) :=
--   SkewMonoidAlgebra R (Multiplicative ℕ)

-- namespace SkewPolynomial
-- universe u
-- variable {R : Type u} {a b : R} {m n : ℕ}

-- section Semiring
-- variable [Semiring R] (φ : R →+* R) {p q : SkewPolynomial R φ}

-- instance instInhabited : Inhabited (SkewPolynomial R φ) := SkewMonoidAlgebra.instInhabited

-- instance instAddCommMonoid : AddCommMonoid (SkewPolynomial R φ) := SkewMonoidAlgebra.instAddCommMonoid

-- -- abbrev φ [MulSemiringAction (Multiplicative ℕ) R] := MulSemiringAction.toRingHom (Multiplicative ℕ) R (ofAdd 1)

-- instance instSemiring : Semiring (SkewPolynomial R φ) := by
--   letI : MulSemiringAction (Multiplicative ℕ) R :=
--     MulSemiringAction.compHom _ (powersHom _ φ)
--   apply SkewMonoidAlgebra.instSemiring

-- -- MI: I think it is better not to use implicit types (like {S})
-- instance instModule {S : Type*} [Semiring S] [Module S R] : Module S (SkewPolynomial R φ) :=
--   SkewMonoidAlgebra.instModule

-- instance instSMulCommClass {S₁ S₂ : Type*} [Semiring S₁] [Semiring S₂] [Module S₁ R] [Module S₂ R]
--     [SMulCommClass S₁ S₂ R] : SMulCommClass S₁ S₂ (SkewPolynomial R φ) :=
--   SkewMonoidAlgebra.instSMulCommClass

-- -- MI: added
-- instance instSMulZeroClass {S : Type*} [SMulZeroClass S R] :
--     SMulZeroClass S (SkewPolynomial R φ) :=
--   SkewMonoidAlgebra.instSMulZeroClass

-- -- MI: added
-- instance instIsScalarTower {S₁ S₂ : Type*} [SMul S₁ S₂] [SMulZeroClass S₁ R] [SMulZeroClass S₂ R]
--   [IsScalarTower S₁ S₂ R] : IsScalarTower S₁ S₂ (SkewPolynomial R φ) :=
--   SkewMonoidAlgebra.instIsScalarTower

-- instance instUniqueOfSubsingleton [Subsingleton R] : Unique (SkewPolynomial R φ) :=
--   SkewMonoidAlgebra.instUniqueOfSubsingleton

-- instance algebra {F : Type*} [CommSemiring F]--[MulSemiringAction (Multiplicative ℕ) R]
--     [Algebra F R] /- [SMulCommClass (Multiplicative ℕ) F R] -/
--     (hφ : ∀ (x : F) (r : R), φ (x • r) = x • φ r) :
--     Algebra F (SkewPolynomial R φ) := by
--   letI : MulSemiringAction (Multiplicative ℕ) R :=
--     MulSemiringAction.compHom _ (powersHom _ φ)
--   have : SMulCommClass (Multiplicative ℕ) F R := {
--     smul_comm n x r := by
--       have hr : n • r = φ^[toAdd n] r := rfl
--       have hxr : n • (x • r) = φ^[toAdd n] (x • r) := rfl
--       simp only [hxr, hr]
--       set m := toAdd n
--       induction m with
--       | zero => simp
--       | succ m ih => simp only [Function.iterate_succ', Function.comp_apply, ih, hφ]
--   }
--   apply SkewMonoidAlgebra.algebra

-- variable {φ}
-- /--
-- The set of all `n` such that `X^n` has a non-zero coefficient.
-- -/
-- def support (p : SkewPolynomial R φ) : Finset ℕ := SkewMonoidAlgebra.support p

-- /-X : Should this be our definition of support? -/
-- def support2 (p : SkewPolynomial R φ) : Finset ℕ :=
--   (SkewMonoidAlgebra.support p).map (Multiplicative.toAdd).toEmbedding

-- theorem support_eq_support2 : support p = support2 p := by simp [support, support2]; aesop

-- @[simp] lemma support_zero : (0 : SkewPolynomial R φ).support = ∅ := rfl

-- @[simp] lemma support_eq_empty : p.support = ∅ ↔ p = 0 :=
-- by simp [support]

-- lemma card_support_eq_zero : p.support.card = 0 ↔ p = 0 :=
-- by simp

-- /- Ring homomorphism associated to the twist of The Skew Polynomial Ring.
-- The multiplication in a Skew Polynomial Ring is given by `xr = φ(r)x`.-/
-- --abbrev φ [MulSemiringAction (Multiplicative ℕ) R] := MulSemiringAction.toRingHom (Multiplicative ℕ) R (ofAdd 1)

-- /- --MI: added.
-- lemma φ_iterate_apply  : (φ^[n] b) = ((ofAdd n) • b) := by
--   --simp only [φ]
--   rw [← MulSemiringAction.toRingHom_apply]
--   induction n with
--   | zero =>  simp only [Function.iterate_zero, id_eq, ofAdd_zero, MulSemiringAction.toRingHom_apply,
--     one_smul]
--   | succ n hn =>
--       rw [MulSemiringAction.toRingHom_apply] at hn
--       simp only [Function.iterate_succ', Function.comp_apply, MulSemiringAction.toRingHom_apply]
--       rw [ofAdd_add, mul_comm, mul_smul, hn] -/

-- variable (φ)
-- /-- `monomial s a` is the monomial `a * X^s` -/
-- def monomial (n : ℕ) : R →ₗ[R] SkewPolynomial R φ := lsingle (ofAdd n)

-- lemma monomial_zero_right (n : ℕ) : monomial φ n (0 : R) = 0 := single_zero _

-- lemma monomial_zero_one : monomial φ (0 : ℕ) (1 : R) = 1 := by rfl

-- lemma monomial_def (n : ℕ) (a : R) : monomial φ n a = single (ofAdd n) a := rfl

-- variable {φ}

-- lemma monomial_add (n : ℕ) (r s : R) :
--     monomial φ n (r + s) = monomial φ n r + monomial φ n s :=
--   single_add _ _ _

-- lemma smul_monomial {S} [Semiring S] [Module S R] (a : S) (n : ℕ) (b : R) :
--   a • monomial φ n b = monomial φ n (a • b) :=
-- smul_single _ _ _

-- lemma support_add : (p + q).support ⊆ p.support ∪ q.support := by
--   simp [support, ← support_toFinsupp]
--   simp [toFinsupp_add p q, Finsupp.support_add]

-- lemma monomial_mul_monomial (n m : ℕ) (r s : R) :
--     monomial φ n r * monomial φ m s = monomial φ (n + m) (r * (φ^[n] s)) := by
--   letI : MulSemiringAction (Multiplicative ℕ) R :=
--     MulSemiringAction.compHom _ (powersHom _ φ)
--   exact @SkewMonoidAlgebra.single_mul_single _ _ _ monoid _ _ _ _ _

-- /- This section presents adapted lemmas from `SkewMonoidAlgebra`. In particular,
-- these lemmas quantify/take argument over `ℕ` as oposed to `Multiplicative ℕ`.
-- This make them more easily usable for the user.-/
-- section SkewPolynomial

-- open SkewPolynomial Multiplicative

-- -- MI: we might need to come back to this version
-- /- theorem mul_def {f g : SkewPolynomial R φ} :
--     f * g = f.sum fun (a₁ : ℕ) b₁ => g.sum fun (a₂ : ℕ) b₂ =>
--     monomial (a₁ + a₂) (b₁ * ((ofAdd a₁) • b₂)) :=
--   rfl -/

-- theorem mul_def {f g : SkewPolynomial R φ} /- [MulSemiringAction (Multiplicative ℕ) R] -/ : f * g =
--     f.sum fun (a₁ : ℕ) b₁ => g.sum fun (a₂ : ℕ) b₂ => monomial φ (a₁ + a₂) (b₁ * (φ^[a₁] b₂)) := by
--   rfl

-- -- MI: We probably will not use this version
-- /- Keeping also this version for now. -/
-- /- theorem mul_def' {f g : SkewPolynomial R φ} :
--     f * g = f.sum fun a₁ b₁ => g.sum fun a₂ b₂ =>
--     monomial ((toAdd a₁) + (toAdd a₂)) (b₁ * (a₁ • b₂)) :=
--   rfl -/

-- @[simp]
-- theorem sum_monomial_index {N} [AddCommMonoid N] {n : ℕ} {b : R} {h : ℕ → R → N}
--     (h_zero : h n 0 = 0) : (monomial φ n b).sum h = h n b :=
--   letI : MulSemiringAction (Multiplicative ℕ) R := MulSemiringAction.compHom _ (powersHom _ φ)
--   SkewMonoidAlgebra.sum_single_index h_zero

-- /- Note: the proof "rw [sum_sum_index] <;> aesop" complains about termination.-/
-- theorem sum_sum_index {R' P : Type*} [AddCommMonoid P] [Semiring R']
--     {f : SkewPolynomial R φ} {φ' : R' → R'} {g : ℕ → R → SkewPolynomial R' φ'} {h : ℕ → R' → P}
--     (h_zero : ∀ (a : ℕ), h a 0 = 0)
--     (h_add : ∀ (a : ℕ) (b₁ b₂ : R'), h a (b₁ + b₂) = h a b₁ + h a b₂) :
--     sum (sum f g) h = sum f fun (a : ℕ) (b : R) => sum (g a b) h := by
--   rw [sum_def, toFinsupp_sum' f g, Finsupp.sum_sum_index h_zero h_add]; rfl

-- @[simp]
-- theorem sum_zero {N : Type*} [AddCommMonoid N] {f : SkewPolynomial R φ} :
--     (f.sum fun (_ : ℕ) _ => (0 : N)) = 0 :=
--   SkewMonoidAlgebra.sum_zero

-- theorem sum_monomial (f : SkewPolynomial R φ) :
--     f.sum (fun (a : ℕ) ↦ monomial φ a) = f := SkewMonoidAlgebra.sum_single _

-- end SkewPolynomial

-- section Constant

-- --variable [MulSemiringAction (Multiplicative ℕ) R]

-- variable (φ)

-- /-- `C a` is the constant SkewPolynomial `a`. `C` is provided as a ring homomorphism. -/
-- def C : R →+* SkewPolynomial R φ :=
--   letI : MulSemiringAction (Multiplicative ℕ) R := MulSemiringAction.compHom _ (powersHom _ φ)
--   SkewMonoidAlgebra.singleOneRingHom

-- @[simp] lemma monomial_zero_left (a : R) : monomial φ 0 a = C φ a := rfl

-- lemma C_0 : C φ (0 : R) = 0 := single_zero _

-- lemma C_1 : C φ (1 : R) = 1 := rfl

-- variable {φ}

-- lemma C_mul : C φ (a * b) = C φ a * C φ b := (C _).map_mul a b

-- lemma C_add : C φ (a + b) = C φ a + C φ b := (C _).map_add a b

-- lemma C_pow : C φ (a ^ n) = C φ a ^ n := (C _).map_pow a n

-- lemma C_eq_natCast (n : ℕ) : C φ (n : R) = (n : SkewPolynomial R φ) := map_natCast (C φ) n

-- @[simp]
-- lemma sum_C_index {a} {β} [AddCommMonoid β] {f : ℕ → R → β} (h : f 0 0 = 0) :
--   (C φ a).sum f = f 0 a := sum_single_index h

-- end Constant

-- section Variable

-- variable (φ) in
-- /-- `X` is the SkewPolynomial variable (aka indeterminate). -/
-- def X : SkewPolynomial R φ := monomial φ 1 1

-- lemma monomial_one_one_eq_X : monomial φ 1 (1 : R) = X φ := rfl

-- --variable [MulSemiringAction (Multiplicative ℕ) R]

-- lemma monomial_one_right_eq_X_pow (n : ℕ) : monomial φ n (1 : R) = X φ ^n := by
--   induction' n with n ih
--   · simp only [monomial_zero_left, map_one, pow_zero]
--   · rw [pow_succ', ←ih, ←monomial_one_one_eq_X, monomial_mul_monomial]
--     simp only [iterate_map_one, mul_one, add_comm]

-- lemma X_mul : X φ * p = sum p (fun a b ↦ monomial φ a (φ b)) * X φ := by
--   simp only [X, mul_def]
--   rw [sum_monomial_index]
--   simp only [one_mul]
--   rw [sum_sum_index]
--   all_goals congr
--   · simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq,
--       iterate_map_zero, mul_zero, map_zero, sum_monomial_index, iterate_map_one, mul_one]
--     funext; rw [add_comm]
--   · simp only [zero_mul, map_zero, sum_zero, forall_const]
--   · simp only [iterate_map_zero, mul_zero, map_zero, sum_monomial_index, iterate_map_one, mul_one,
--       map_add, forall_const]
--   simp only [zero_mul, map_zero, sum_zero]

-- lemma X_pow_mul {n : ℕ} : X φ ^n * p = sum p (fun (a : ℕ) b ↦ monomial φ a (φ^[n] b)) * X φ^n := by
--   induction' n with n ih generalizing p
--   · simp only [pow_zero, one_mul, Function.iterate_zero, id_eq, sum_monomial, mul_one]
--   · conv_lhs => { rw [pow_succ] }
--     rw [mul_assoc, X_mul, ← mul_assoc, ih, mul_assoc, ←pow_succ, sum_sum_index]
--     · congr! with a b
--       simp only [iterate_map_zero, map_zero, sum_monomial_index,
--         Function.iterate_succ, Function.comp_apply]
--     · simp only [iterate_map_zero, map_zero, forall_const]
--     · simp only [iterate_map_add, map_add, forall_const]

-- @[simp]
-- lemma monomial_mul_X (n : ℕ) (r : R) : monomial φ n r * X φ = monomial φ (n+1) r := by
--   erw [monomial_mul_monomial, iterate_map_one, mul_one]

-- @[simp]
-- lemma monomial_mul_X_pow (n : ℕ) (r : R) (k : ℕ) : monomial φ n r * X φ ^k = monomial φ (n+k) r := by
--   induction' k with k ih
--   · simp only [pow_zero, mul_one, add_zero]
--   · simp only [pow_succ, ← mul_assoc, ih, monomial_mul_X, add_assoc]

-- @[simp]
-- lemma X_mul_monomial (n : ℕ) (r : R) : X φ * monomial φ n r = monomial φ (n+1) (φ r) := by
--   rw [X_mul]
--   simp only [map_zero, sum_monomial_index, monomial_mul_X]

-- @[simp]
-- lemma X_pow_mul_monomial (k n : ℕ) (r : R) :
--     X φ ^k * monomial φ n r = monomial φ (n+k) (φ^[k] r) := by
--   rw [X_pow_mul]
--   simp only [iterate_map_zero, map_zero, sum_monomial_index, monomial_mul_X_pow]

-- end Variable

-- section Coefficient

-- /-- coeff p n is the coefficient of X^n in p -/
-- def coeff (p : SkewPolynomial R φ) : ℕ → R := fun n ↦ (SkewMonoidAlgebra.coeff p (ofAdd n))

-- lemma coeff_monomial : coeff (monomial φ n a) m = if n = m then a else 0 :=
--   SkewMonoidAlgebra.coeff_single_apply

-- @[simp] lemma coeff_zero (n : ℕ) : coeff (0 : SkewPolynomial R φ) n = 0 := rfl

-- @[simp] lemma coeff_one_zero [MulSemiringAction (Multiplicative ℕ) R] :
--     coeff (1 : SkewPolynomial R φ) 0 = 1 := coeff_monomial

-- @[simp] lemma coeff_X_one : coeff (X φ : SkewPolynomial R φ) 1 = 1 := coeff_monomial

-- @[simp] lemma coeff_X_zero : coeff (X φ : SkewPolynomial R φ) 0 = 0 := coeff_monomial

-- @[simp] lemma coeff_monomial_succ : coeff (monomial φ (n+1) a) 0 = 0 :=
-- by simp [coeff_monomial]

-- lemma coeff_X : coeff (X φ : SkewPolynomial R φ) n = if 1 = n then 1 else 0 := coeff_monomial

-- lemma coeff_X_of_ne_one {n : ℕ} (hn : n ≠ 1) : coeff (X φ : SkewPolynomial R φ) n = 0 :=
-- by rw [coeff_X, if_neg hn.symm]

-- @[simp]
-- theorem mem_support_iff : n ∈ p.support ↔ p.coeff n ≠ 0 := SkewMonoidAlgebra.mem_support_iff

-- --variable [MulSemiringAction (Multiplicative ℕ) R]

-- lemma coeff_C : coeff (C φ a) n = ite (n = 0) a 0 := by
-- convert coeff_monomial using 2; simp [eq_comm]

-- @[simp] lemma coeff_C_zero : coeff (C φ a) 0 = a := coeff_monomial

-- lemma coeff_C_ne_zero (h : n ≠ 0) : (C φ a).coeff n = 0 :=
-- by rw [coeff_C, if_neg h]

-- theorem Nontrivial.of_polynomial_ne (h : p ≠ q) : Nontrivial R :=
-- ⟨⟨0, 1, fun h01 : 0 = 1 ↦ h <|
--     by rw [← mul_one p, ← mul_one q, ← C_1, ← h01, C_0, mul_zero, mul_zero] ⟩⟩

-- lemma monomial_eq_C_mul_X_pow : ∀{n}, monomial φ n a = C φ a * X φ ^ n
-- | 0     => (mul_one _).symm
-- | (n+1) =>
--   calc monomial φ (n + 1) a = monomial φ n a * X φ := by rw [X, monomial_mul_monomial,
--         iterate_map_one, mul_one]
--     _ = (C φ a * X φ ^n) * X φ := by rw [monomial_eq_C_mul_X_pow]
--     _ = C φ a * X φ ^(n+1) := by simp only [pow_add, mul_assoc, pow_one]

-- theorem C_mul_X_pow_eq_monomial : ∀ {n : ℕ}, C φ a * X φ ^ n = monomial φ n a :=
--   monomial_eq_C_mul_X_pow.symm

-- @[simp] lemma C_inj : C φ a = C φ b ↔ a = b :=
--   ⟨fun h => coeff_C_zero.symm.trans (h.symm ▸ coeff_C_zero), congr_arg (C φ)⟩

-- @[simp] lemma C_eq_zero : C φ a = 0 ↔ a = 0 :=
--   calc C φ a = 0 ↔ C φ a = C φ 0 := by rw [C_0]
--     _ ↔ a = 0 := C_inj

-- end Coefficient

-- theorem ext_iff {p q : SkewPolynomial R φ} : p = q ↔ ∀ n, coeff p n = coeff q n :=
--   SkewMonoidAlgebra.ext_iff

-- @[ext] lemma ext {p q : SkewPolynomial R φ} : (∀ n, coeff p n = coeff q n) → p = q :=
--   SkewMonoidAlgebra.ext

-- @[ext] lemma addHom_ext' {M : Type*} [AddMonoid M] {f g : SkewPolynomial R φ →+ M}
--   (h : ∀ n, f.comp (monomial φ n).toAddMonoidHom = g.comp (monomial φ n).toAddMonoidHom) :
--   f = g := SkewMonoidAlgebra.addHom_ext' h

-- lemma add_hom_ext {M : Type*} [AddMonoid M] {f g : SkewPolynomial R φ →+ M}
--   (h : ∀ n a, f (monomial φ n a) = g (monomial φ n a)) :
--   f = g := SkewMonoidAlgebra.addHom_ext h

-- @[ext] lemma lhom_ext' {M : Type*} [AddCommMonoid M] [Module R M] {f g : SkewPolynomial R φ →ₗ[R] M}
--   (h : ∀ n, f.comp (monomial φ n) = g.comp (monomial φ n)) :
--   f = g := SkewMonoidAlgebra.lhom_ext' h

-- -- this has the same content as the subsingleton
-- lemma eq_zero_of_eq_zero (h : (0 : R) = (1 : R)) (p : SkewPolynomial R φ) : p = 0 := by
--   rw [←one_smul R p, ←h, zero_smul]

-- lemma support_monomial (n) (a : R) (H : a ≠ 0) : (monomial φ n a).support = singleton n :=
--   SkewMonoidAlgebra.support_single_ne_zero _ H

-- lemma support_monomial' (n) (a : R) : (monomial φ n a).support ⊆ singleton n :=
--   SkewMonoidAlgebra.support_single_subset

-- lemma X_pow_eq_monomial (n) /- [MulSemiringAction (Multiplicative ℕ) R]  -/:
--     X φ ^ n = monomial φ n (1:R) := by
--   induction' n with n hn
--   · simp only [pow_zero, monomial_zero_left, map_one]
--   · sorry/- rw [pow_succ', hn, X, monomial_mul_monomial]
--     simp only [add_comm, Function.iterate_one, MulSemiringAction.toRingHom_apply, smul_one, mul_one] -/

-- lemma monomial_eq_smul_X {n} /- [MulSemiringAction (Multiplicative ℕ) R]  -/:
--     monomial φ n (a : R) = a • X φ ^n :=
--   calc monomial φ n a = monomial φ n (a * 1) := by simp only [mul_one]
--     _ = monomial φ n (a • 1) := by simp_all only [mul_one, smul_eq_mul]
--     _ = a • monomial φ n 1 := (SkewMonoidAlgebra.smul_single _ _ _).symm
--     _ = a • X φ ^n  := by rw [X_pow_eq_monomial]

-- lemma support_X_pow (H : ¬ (1:R) = 0) (n : ℕ) /- [MulSemiringAction (Multiplicative ℕ) R]  -/:
--     (X φ ^n : SkewPolynomial R φ).support = singleton n := by
--   convert support_monomial n 1 H
--   exact X_pow_eq_monomial n

-- lemma support_X_empty (H : (1:R)=0) : (X φ : SkewPolynomial R φ).support = ∅ := by
--   rw [X, H, monomial_zero_right, support_zero]

-- lemma support_X (H : ¬ (1 : R) = 0) /- [MulSemiringAction (Multiplicative ℕ) R] -/ :
--     (X φ : SkewPolynomial R φ).support = singleton 1 := by
--   sorry --rw [← pow_one X, support_X_pow H 1]

-- lemma monomial_left_inj {a : R} (ha : a ≠ 0) {i j : ℕ} :
--     (monomial φ i a) = (monomial φ j a) ↔ i = j := by
--   sorry
--   --SkewMonoidAlgebra.single_left_inj ha

-- lemma nat_cast_mul  (n : ℕ) (p : SkewPolynomial R φ)
--     /- [MulSemiringAction (Multiplicative ℕ) R]  -/: (n : SkewPolynomial R φ) * p = n • p :=
--   (nsmul_eq_mul _ _).symm

-- end Semiring

-- #lint
-- #exit

-- section Ring

-- variable [Ring R] (φ : R →+* R) -- [MulSemiringAction (Multiplicative ℕ) R]

-- instance instRing : Ring (SkewPolynomial R φ) := SkewMonoidAlgebra.instRing

-- @[simp] lemma coeff_neg (p : SkewPolynomial R φ) (n : ℕ) : coeff (-p) n = -coeff p n := by
--   simp_rw [← add_eq_zero_iff_eq_neg, coeff, ← coeff_add, neg_add_cancel,
--     SkewMonoidAlgebra.coeff_zero]

-- @[simp]
-- lemma coeff_sub (p q : SkewPolynomial R φ) (n : ℕ) : coeff (p - q) n = coeff p n - coeff q n := by
--   simp_rw [sub_eq_add_neg, ← coeff_neg, coeff, coeff_add _]

-- @[simp] lemma monomial_neg (n : ℕ) (a : R) : monomial φ n (-a) = -(monomial φ n a) := by
--   rw [eq_neg_iff_add_eq_zero, ←monomial_add, neg_add_cancel, monomial_zero_right]

-- @[simp] lemma support_neg {p : SkewPolynomial R φ} : (-p).support = p.support :=
--   SkewMonoidAlgebra.support_neg p

-- theorem monomial_sub (n : ℕ) : monomial φ n (a - b) = monomial φ n a - monomial φ n b := by
--   rw [sub_eq_add_neg, monomial_add, monomial_neg, sub_eq_add_neg]

-- theorem C_eq_intCast (n : ℤ) : C φ (n : R) = n := by simp

-- @[deprecated (since := "2024-04-17")]
-- alias C_eq_int_cast := C_eq_intCast

-- theorem C_neg : C φ (-a) = -C a :=
--   RingHom.map_neg C φ a

-- theorem C_sub : C φ (a - b) = C φ a - C φ b :=
--   RingHom.map_sub C φ a b

-- end Ring

-- section NonzeroSemiring

-- variable [Semiring R] [Nontrivial R]

-- instance instNontrivial : Nontrivial (SkewPolynomial R φ) := SkewMonoidAlgebra.instNontrivialOfNonempty

-- lemma X_ne_zero : (X : SkewPolynomial R φ) ≠ 0 := mt (congr_arg (fun p ↦ coeff p 1)) (by simp)

-- end NonzeroSemiring

-- section erase

-- variable [Semiring R]

-- /-- `erase p n` is the polynomial `p` in which the `X^n` term has been erased. -/
-- def erase (n : ℕ) (p :  SkewPolynomial R φ) : SkewPolynomial R φ :=
--   SkewMonoidAlgebra.erase (ofAdd n) p

-- @[simp]
-- theorem support_erase (p : SkewPolynomial R φ) (n : ℕ) :
--     support (p.erase n) = (support p).erase (ofAdd n) := by
--   simp only [support, erase, SkewMonoidAlgebra.support_erase]

-- theorem monomial_add_erase (p : SkewPolynomial R φ) (n : ℕ) :
--     monomial φ n (coeff p n) + p.erase n = p := by
--   simp only [coeff, monomial_def, erase]
--   rw [SkewMonoidAlgebra.single_add_erase]

-- theorem coeff_erase (p : SkewPolynomial R φ) (n i : ℕ) :
--     (p.erase n).coeff i = if i = n then 0 else p.coeff i := by
--   exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)

-- @[simp]
-- theorem erase_zero (n : ℕ) : (0 : SkewPolynomial R φ).erase n = 0 := by
--   simp [erase]

-- @[simp]
-- theorem erase_monomial {n : ℕ} {a : R} : erase n (monomial φ n a) = 0 := by
--   simp [erase, monomial_def]

-- @[simp]
-- theorem erase_same (p : SkewPolynomial R φ) (n : ℕ) : coeff (p.erase n) n = 0 := by simp [coeff_erase]

-- @[simp]
-- theorem erase_ne (p : SkewPolynomial R φ) (n i : ℕ) (h : i ≠ n) : coeff (p.erase n) i = coeff p i := by
--   simp [coeff_erase, h]

-- end erase

-- section update

-- variable [Semiring R]

-- /-- Replace the coefficient of a `p : SkewPolynomial R φ` at a given degree `n : ℕ`
-- by a given value `a : R`. If `a = 0`, this is equal to `p.erase n`
-- If `p.natDegree < n` and `a ≠ 0`, this increases the degree to `n`. -/
-- def update (p : SkewPolynomial R φ) (n : ℕ) (a : R) : SkewPolynomial R φ :=
--   SkewMonoidAlgebra.update p (ofAdd n) a

-- theorem coeff_update (p : SkewPolynomial R φ) (n : ℕ) (a : R) :
--     (p.update n a).coeff = Function.update p.coeff (ofAdd n) a :=
--   SkewMonoidAlgebra.coeff_update _ _ _

-- theorem coeff_update_apply (p : SkewPolynomial R φ) (n : ℕ) (a : R) (i : ℕ) :
--     (p.update n a).coeff i = if i = n then a else p.coeff i :=
--   SkewMonoidAlgebra.coeff_update_apply _ _ _ _

-- @[simp]
-- theorem coeff_update_same (p : SkewPolynomial R φ) (n : ℕ) (a : R) : (p.update n a).coeff n = a := by
--   rw [p.coeff_update_apply, if_pos rfl]

-- theorem coeff_update_ne (p : SkewPolynomial R φ) {n : ℕ} (a : R) {i : ℕ} (h : i ≠ n) :
--     (p.update n a).coeff i = p.coeff i := by rw [p.coeff_update_apply, if_neg h]

-- @[simp]
-- theorem update_zero_eq_erase (p : SkewPolynomial R φ) (n : ℕ) : p.update n 0 = p.erase n := by
--   ext
--   rw [coeff_update_apply, coeff_erase]

-- theorem support_update (p : SkewPolynomial R φ) (n : ℕ) (a : R) [DecidableEq R] :
--     support (p.update n a) = if a = 0 then p.support.erase n else insert n p.support :=
--   SkewMonoidAlgebra.support_update _ _ _

-- theorem support_update_zero (p : SkewPolynomial R φ) (n : ℕ) :
--     support (p.update n 0) = p.support.erase (ofAdd n) := by
--   simp

-- theorem support_update_ne_zero (p : SkewPolynomial R φ) (n : ℕ) {a : R} (ha : a ≠ 0) :
--     support (p.update n a) = insert n p.support := by classical rw [support_update, if_neg ha]


-- end update
-- /-
-- X: I don't think we need this.
-- ------
-- section repr
-- variables [Semiring R]
-- variable [DecidableEq (SkewPolynomial R φ)]

-- instance [Repr R] : Repr (SkewPolynomial R φ) :=
-- ⟨λ p ↦ if p = 0 then "0"
--   else (p.support.sort (· ≤ · )).foldr
--     (λ n a ↦  a ++ (if a = "" then "" else " + ") ++
--       if n = 0
--         then "C (" ++ repr (coeff p n) ++ ")"
--         else if n = 1
--           then if (coeff p n) = 1 then "X" else "C (" ++ repr (coeff p n) ++ ") * X"
--           else if (coeff p n) = 1 then "X ^ " ++ repr n
--             else "C (" ++ repr (coeff p n) ++ ") * X ^ " ++ repr n) ""⟩

-- end repr
-- -/

-- end SkewPolynomial
