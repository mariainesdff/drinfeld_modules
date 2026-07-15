import Mathlib.Algebra.SkewPolynomial.Basic
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Order.Ring.WithTop
import Mathlib.Data.Finset.Fold
import Mathlib.Data.Nat.Cast.WithTop
import Mathlib.Data.Nat.SuccPred

/-
TODO : Organise sections.
TODO : Fix outdated lemmas
TODO : lint for unused variables and reorganize accordingly
-/
set_option linter.unusedSectionVars false

/-!
# Theory of univariate skew polynomials

The definitions include
`degree`, `Monic`, `leadingCoeff`

Results include
- `degree_mul` : The degree of the product is the sum of degrees.
- `leadingCoeff_add_of_degree_eq` and `leadingCoeff_add_of_degree_lt` :
    The leading_coefficient of a sum is determined by the leading coefficients and degrees
-/

/-!
# Degree of univariate skew polynomials

## Main definitions

* `SkewPolynomial.degree`: the degree of a polynomial, where `0` has degree `⊥`
* `SkewPolynomial.natDegree`: the degree of a polynomial, where `0` has degree `0`
* `SkewPolynomial.leadingCoeff`: the leading coefficient of a polynomial
* `SkewPolynomial.Monic`: a polynomial is monic if its leading coefficient is 0
* `SkewPolynomial.nextCoeff`: the next coefficient after the leading coefficient

## Main results

* `SkewPolynomial.degree_eq_natDegree`: the degree and natDegree coincide for nonzero polynomials
-/

noncomputable section

open Finsupp Finset

namespace SkewPolynomial

universe u v

variable {R : Type u} {S : Type v} {a b c d : R} {n m : ℕ}

section Semiring

variable [Semiring R] {p q r : SkewPolynomial R}

/-- `degree p` is the degree of the polynomial `p`, i.e. the largest `X`-exponent in `p`.
`degree p = some n` when `p ≠ 0` and `n` is the highest power of `X` that appears in `p`, otherwise
`degree 0 = ⊥`. -/
def degree (p : SkewPolynomial R) : WithBot ℕ :=
  p.support.max

/-- `natDegree p` forces `degree p` to ℕ, by defining `natDegree 0 = 0`. -/
def natDegree (p : SkewPolynomial R) : ℕ :=
  (degree p).unbotD 0

/-- `leadingCoeff p` gives the coefficient of the highest power of `X` in `p`. -/
def leadingCoeff (p : SkewPolynomial R) : R :=
  coeff p (natDegree p)

/-- a polynomial is `Monic` if its leading coefficient is 1 -/
def Monic (p : SkewPolynomial R) :=
  leadingCoeff p = (1 : R)

theorem Monic.def : Monic p ↔ leadingCoeff p = 1 :=
  Iff.rfl

instance Monic.decidable [DecidableEq R] : Decidable (Monic p) := by unfold Monic; infer_instance

@[simp]
theorem Monic.leadingCoeff {p : SkewPolynomial R} (hp : p.Monic) : leadingCoeff p = 1 := hp

theorem Monic.coeff_natDegree {p : SkewPolynomial R} (hp : p.Monic) : p.coeff p.natDegree = 1 := hp

@[simp]
theorem degree_zero : degree (0 : SkewPolynomial R) = ⊥ := rfl

@[simp]
theorem natDegree_zero : natDegree (0 : SkewPolynomial R) = 0 := rfl

@[simp]
theorem coeff_natDegree : coeff p (natDegree p) = leadingCoeff p := rfl

@[simp]
theorem degree_eq_bot : degree p = ⊥ ↔ p = 0 :=
  ⟨fun h => support_eq_empty.1 (Finset.max_eq_bot.1 h), fun h => h.symm ▸ rfl⟩

theorem degree_ne_bot : degree p ≠ ⊥ ↔ p ≠ 0 := degree_eq_bot.not

theorem degree_eq_natDegree (hp : p ≠ 0) : degree p = (natDegree p : WithBot ℕ) := by
  let ⟨n, hn⟩ := not_forall.1 (mt Option.eq_none_iff_forall_not_mem.2 (mt degree_eq_bot.1 hp))
  have hn : degree p = some n := Classical.not_not.1 hn
  rw [natDegree, hn]; rfl

theorem degree_eq_iff_natDegree_eq {p : SkewPolynomial R} {n : ℕ} (hp : p ≠ 0) :
    p.degree = n ↔ p.natDegree = n := by rw [degree_eq_natDegree hp]; exact WithBot.coe_eq_coe

theorem degree_eq_iff_natDegree_eq_of_pos {p : SkewPolynomial R} {n : ℕ} (hn : 0 < n) :
    p.degree = n ↔ p.natDegree = n := by
  obtain rfl | h := eq_or_ne p 0
  · simp [hn.ne]
  · exact degree_eq_iff_natDegree_eq h

theorem natDegree_eq_of_degree_eq_some {p : SkewPolynomial R} {n : ℕ} (h : degree p = n) :
    natDegree p = n := by
  rw [natDegree, h, Nat.cast_withBot, WithBot.unbotD_coe]

theorem degree_ne_of_natDegree_ne {n : ℕ} : p.natDegree ≠ n → degree p ≠ n :=
  mt natDegree_eq_of_degree_eq_some

@[simp]
theorem degree_le_natDegree : degree p ≤ natDegree p := WithBot.giUnbotDBot.gc.le_u_l _

theorem natDegree_eq_of_degree_eq [Semiring S] {q : SkewPolynomial S} (h : degree p = degree q) :
    natDegree p = natDegree q := by unfold natDegree; rw [h]

theorem le_degree_of_ne_zero (h : coeff p n ≠ 0) : (n : WithBot ℕ) ≤ degree p := by
  rw [Nat.cast_withBot]
  exact Finset.le_sup (mem_support_iff.2 h)

theorem degree_mono [Semiring S] {f : SkewPolynomial R} {g : SkewPolynomial S}
    (h : f.support ⊆ g.support) : f.degree ≤ g.degree :=
  Finset.sup_mono h

theorem degree_le_degree (h : coeff q (natDegree p) ≠ 0) : degree p ≤ degree q := by
  by_cases hp : p = 0
  · rw [hp, degree_zero]
    exact bot_le
  · rw [degree_eq_natDegree hp]
    exact le_degree_of_ne_zero h

theorem natDegree_le_iff_degree_le {n : ℕ} : natDegree p ≤ n ↔ degree p ≤ n :=
  WithBot.unbotD_le_iff (fun _ ↦ bot_le)

theorem natDegree_lt_iff_degree_lt (hp : p ≠ 0) : p.natDegree < n ↔ p.degree < ↑n :=
  WithBot.unbotD_lt_iff (absurd · (degree_eq_bot.not.mpr hp))

alias ⟨degree_le_of_natDegree_le, natDegree_le_of_degree_le⟩ := natDegree_le_iff_degree_le

theorem natDegree_le_natDegree [Semiring S] {q : SkewPolynomial S} (hpq : p.degree ≤ q.degree) :
    p.natDegree ≤ q.natDegree :=
  WithBot.giUnbotDBot.gc.monotone_l hpq

@[simp]
theorem degree_C (ha : a ≠ 0) : degree (C a) = (0 : WithBot ℕ) := by
  simp [degree, ← monomial_zero_left, support_monomial 0 ha]

theorem degree_C_le : degree (C a) ≤ 0 := by
  by_cases h : a = 0
  · rw [h, C_0]
    exact bot_le
  · rw [degree_C h]

theorem degree_C_lt : degree (C a) < 1 :=
  degree_C_le.trans_lt <| WithBot.coe_lt_coe.mpr zero_lt_one

@[simp]
theorem natDegree_C (a : R) : natDegree (C a) = 0 := by
  by_cases ha : a = 0
  · have : C a = 0 := by rw [ha, C_0]
    rw [natDegree, degree_eq_bot.2 this, WithBot.unbotD_bot]
  · rw [natDegree, degree_C ha, WithBot.unbotD_zero]

@[simp]
theorem degree_monomial (n : ℕ) (ha : a ≠ 0) : degree (monomial n a) = n := by
  rw [degree, support_monomial n ha, max_singleton, Nat.cast_withBot]

theorem degree_monomial_le (n : ℕ) (a : R) : degree (monomial n a) ≤ n := by
  classical
  by_cases h : a = 0
  · simp [h]
  · exact le_of_eq (degree_monomial n h)

section MulSemiringAction

variable [MulSemiringAction (Multiplicative ℕ) R]

theorem degree_one_le : degree (1 : SkewPolynomial R) ≤ (0 : WithBot ℕ) := by
  rw [← C_1]; exact degree_C_le

@[simp]
theorem natDegree_one : natDegree (1 : SkewPolynomial R) = 0 := natDegree_C 1

@[simp]
theorem natDegree_natCast (n : ℕ) : natDegree (n : SkewPolynomial R) = 0 := by
  simp [← C_eq_natCast, natDegree_C]

@[simp]
theorem natDegree_ofNat (n : ℕ) [Nat.AtLeastTwo n] :
    natDegree (ofNat(n) : SkewPolynomial R) = 0 :=
  natDegree_natCast _

theorem degree_natCast_le (n : ℕ) : degree (n : SkewPolynomial R) ≤ 0 :=
  degree_le_of_natDegree_le (by simp)

@[simp]
theorem degree_C_mul_X_pow (n : ℕ) (ha : a ≠ 0) : degree (C a * X ^ n) = n := by
  rw [C_mul_X_pow_eq_monomial, degree_monomial n ha]

theorem degree_C_mul_X (ha : a ≠ 0) : degree (C a * X) = 1 := by
  simpa using degree_C_mul_X_pow 1 ha

theorem degree_C_mul_X_pow_le (n : ℕ) (a : R) : degree (C a * X ^ n) ≤ n := by
  rw [C_mul_X_pow_eq_monomial]
  apply degree_monomial_le

theorem degree_C_mul_X_le (a : R) : degree (C a * X) ≤ 1 := by
  simpa using degree_C_mul_X_pow_le 1 a

@[simp]
theorem natDegree_C_mul_X_pow (n : ℕ) (a : R) (ha : a ≠ 0) : natDegree (C a * X ^ n) = n :=
  natDegree_eq_of_degree_eq_some (degree_C_mul_X_pow n ha)

@[simp]
theorem natDegree_C_mul_X (a : R) (ha : a ≠ 0) : natDegree (C a * X) = 1 := by
  simpa only [pow_one] using natDegree_C_mul_X_pow 1 a ha

@[simp]
theorem natDegree_monomial [DecidableEq R] (i : ℕ) (r : R) :
    natDegree (monomial i r) = if r = 0 then 0 else i := by
  split_ifs with hr
  · simp [hr]
  · rw [← C_mul_X_pow_eq_monomial, natDegree_C_mul_X_pow i r hr]

theorem natDegree_monomial_le (a : R) {m : ℕ} : (monomial m a).natDegree ≤ m := by
  classical
  rw [SkewPolynomial.natDegree_monomial]
  split_ifs
  exacts [Nat.zero_le _, le_rfl]

theorem natDegree_monomial_eq (i : ℕ) {r : R} (r0 : r ≠ 0) : (monomial i r).natDegree = i :=
  letI := Classical.decEq R
  Eq.trans (natDegree_monomial _ _) (if_neg r0)

theorem degree_X_pow_le (n : ℕ) : degree (X ^ n : SkewPolynomial R) ≤ n := by
  simpa only [C_1, one_mul] using degree_C_mul_X_pow_le n (1 : R)

end MulSemiringAction

theorem coeff_ne_zero_of_eq_degree (hn : degree p = n) : coeff p n ≠ 0 := fun h =>
  mem_support_iff.mp (mem_of_max hn) h

theorem degree_X_le : degree (X : SkewPolynomial R) ≤ 1 :=
  degree_monomial_le _ _

theorem natDegree_X_le : (X : SkewPolynomial R).natDegree ≤ 1 :=
  natDegree_le_of_degree_le degree_X_le

theorem withBotSucc_degree_eq_natDegree_add_one (h : p ≠ 0) : p.degree.succ = p.natDegree + 1 := by
  rw [degree_eq_natDegree h]
  exact WithBot.succ_coe p.natDegree

end Semiring

section NonzeroSemiring

variable [Semiring R] [Nontrivial R] {p q : SkewPolynomial R}

@[simp]
theorem degree_one [MulSemiringAction (Multiplicative ℕ) R] :
    degree (1 : SkewPolynomial R) = (0 : WithBot ℕ) := degree_C one_ne_zero

@[simp]
theorem degree_X : degree (X : SkewPolynomial R) = 1 :=
  degree_monomial _ one_ne_zero

@[simp]
theorem natDegree_X : (X : SkewPolynomial R).natDegree = 1 :=
  natDegree_eq_of_degree_eq_some degree_X

end NonzeroSemiring

section Ring

variable [Ring R] [MulSemiringAction (Multiplicative ℕ) R]

@[simp]
theorem degree_neg (p : SkewPolynomial R) : degree (-p) = degree p := by
  simp [degree, support_neg]

theorem degree_neg_le_of_le {a : WithBot ℕ} {p : SkewPolynomial R} (hp : degree p ≤ a) :
    degree (-p) ≤ a :=
  p.degree_neg.le.trans hp

@[simp]
theorem natDegree_neg (p : SkewPolynomial R) : natDegree (-p) = natDegree p := by simp [natDegree]

theorem natDegree_neg_le_of_le {p : SkewPolynomial R} (hp : natDegree p ≤ m) : natDegree (-p) ≤ m :=
  (natDegree_neg p).le.trans hp

@[simp]
theorem natDegree_intCast (n : ℤ) : natDegree (n : SkewPolynomial R) = 0 := by
  rw [← C_eq_intCast, natDegree_C]

theorem degree_intCast_le (n : ℤ) : degree (n : SkewPolynomial R) ≤ 0 :=
  degree_le_of_natDegree_le (by simp)

@[simp]
theorem leadingCoeff_neg (p : SkewPolynomial R) : (-p).leadingCoeff = -p.leadingCoeff := by
  rw [leadingCoeff, leadingCoeff, natDegree_neg, coeff_neg]

end Ring

section Semiring

variable [Semiring R] {p : SkewPolynomial R}

/-- The second-highest coefficient, or 0 for constants -/
def nextCoeff (p : SkewPolynomial R) : R :=
  if p.natDegree = 0 then 0 else p.coeff (p.natDegree - 1)

lemma nextCoeff_eq_zero :
    p.nextCoeff = 0 ↔ p.natDegree = 0 ∨ 0 < p.natDegree ∧ p.coeff (p.natDegree - 1) = 0 := by
  simp [nextCoeff, or_iff_not_imp_left, pos_iff_ne_zero]; simp_all

lemma nextCoeff_ne_zero : p.nextCoeff ≠ 0 ↔ p.natDegree ≠ 0 ∧ p.coeff (p.natDegree - 1) ≠ 0 := by
  simp [nextCoeff]

@[simp]
theorem nextCoeff_C_eq_zero (c : R) : nextCoeff (C c) = 0 := by
  rw [nextCoeff]
  simp

theorem nextCoeff_of_natDegree_pos (hp : 0 < p.natDegree) :
    nextCoeff p = p.coeff (p.natDegree - 1) := by
  rw [nextCoeff, if_neg]
  contrapose! hp
  simpa

variable {p q : SkewPolynomial R} {ι : Type*}

set_option backward.isDefEq.respectTransparency false in
theorem degree_add_le (p q : SkewPolynomial R) : degree (p + q) ≤ max (degree p) (degree q) := by
  simp only [degree, support_eq_skewMonoidAlgebra_support,
    ← SkewMonoidAlgebra.support_toFinsupp (p + q), SkewMonoidAlgebra.toFinsupp_add p q,
     ← SkewMonoidAlgebra.support_toFinsupp p, ← SkewMonoidAlgebra.support_toFinsupp q]
  apply le_trans (Finset.max_mono (map_subset_map.mpr Finsupp.support_add))
  simp [Finset.map_union, Finset.max_union, SkewMonoidAlgebra.support_toFinsupp]

theorem degree_add_le_of_degree_le {p q : SkewPolynomial R} {n : ℕ} (hp : degree p ≤ n)
    (hq : degree q ≤ n) : degree (p + q) ≤ n :=
  (degree_add_le p q).trans <| max_le hp hq

theorem degree_add_le_of_le {a b : WithBot ℕ} (hp : degree p ≤ a) (hq : degree q ≤ b) :
    degree (p + q) ≤ max a b :=
  (p.degree_add_le q).trans <| max_le_max ‹_› ‹_›

theorem natDegree_add_le (p q : SkewPolynomial R) :
    natDegree (p + q) ≤ max (natDegree p) (natDegree q) := by
  rcases le_max_iff.1 (degree_add_le p q) with h | h <;> simp [natDegree_le_natDegree h]

theorem natDegree_add_le_of_degree_le {p q : SkewPolynomial R} {n : ℕ} (hp : natDegree p ≤ n)
    (hq : natDegree q ≤ n) : natDegree (p + q) ≤ n :=
  (natDegree_add_le p q).trans <| max_le hp hq

theorem natDegree_add_le_of_le (hp : natDegree p ≤ m) (hq : natDegree q ≤ n) :
    natDegree (p + q) ≤ max m n :=
  (p.natDegree_add_le q).trans <| max_le_max ‹_› ‹_›

theorem natDegree_add_le_or (p q : SkewPolynomial R) :
    natDegree (p + q) ≤ (natDegree p) ∨ natDegree (p + q) ≤ (natDegree q) := by
  rcases le_max_iff.1 (degree_add_le p q) with h | h <;> simp [natDegree_le_natDegree h]

@[simp]
theorem leadingCoeff_zero : leadingCoeff (0 : SkewPolynomial R) = 0 := rfl

@[simp]
theorem leadingCoeff_eq_zero : leadingCoeff p = 0 ↔ p = 0 :=
  ⟨fun h =>
    Classical.by_contradiction fun hp =>
      mt mem_support_iff.1 (Classical.not_not.2 h) (mem_of_max (degree_eq_natDegree hp)),
    fun h => h.symm ▸ leadingCoeff_zero⟩

theorem leadingCoeff_ne_zero : leadingCoeff p ≠ 0 ↔ p ≠ 0 := by rw [Ne, leadingCoeff_eq_zero]

theorem leadingCoeff_eq_zero_iff_deg_eq_bot : leadingCoeff p = 0 ↔ degree p = ⊥ := by
  rw [leadingCoeff_eq_zero, degree_eq_bot]

theorem natDegree_C_mul_X_pow_le [MulSemiringAction (Multiplicative ℕ) R] (a : R) (n : ℕ) :
    natDegree (C a * X ^ n) ≤ n :=
  natDegree_le_iff_degree_le.2 <| degree_C_mul_X_pow_le _ _

theorem degree_erase_le (p : SkewPolynomial R) (n : ℕ) : degree (p.erase n) ≤ degree p := by
  simp only [erase, degree]
  apply sup_mono
  simp_rw [support_eq_skewMonoidAlgebra_support]
  rw [SkewMonoidAlgebra.support_erase (Multiplicative.ofAdd n), Finset.map_subset_map]
  apply Finset.erase_subset

theorem degree_erase_lt (hp : p ≠ 0) : degree (p.erase (natDegree p)) < degree p := by
  apply lt_of_le_of_ne (degree_erase_le _ _)
  rw [degree_eq_natDegree hp, degree, support_erase]
  exact fun h => notMem_erase _ _ (mem_of_max h)

theorem degree_update_le (p : SkewPolynomial R) (n : ℕ) (a : R) :
    degree (p.update n a) ≤ max (degree p) n := by
  classical
  rw [degree, support_update]
  split_ifs
  · exact (Finset.max_mono (erase_subset _ _)).trans (le_max_left _ _)
  · rw [max_insert, max_comm]
    exact le_rfl

theorem degree_sum_le (s : Finset ι) (f : ι → SkewPolynomial R) :
    degree (∑ i ∈ s, f i) ≤ s.sup fun b => degree (f b) :=
  Finset.cons_induction_on s (by simp only [sum_empty, sup_empty, degree_zero, le_refl])
    fun a s has ih =>
    calc
      degree (∑ i ∈ cons a s has, f i) ≤ max (degree (f a)) (degree (∑ i ∈ s, f i)) := by
        rw [Finset.sum_cons]; exact degree_add_le _ _
      _ ≤ _ := by rw [sup_cons]; exact max_le_max le_rfl ih

theorem natDegree_sum_le (s : Finset ι) (f : ι → SkewPolynomial R) :
    natDegree (∑ i ∈ s, f i) ≤ s.fold max 0 (natDegree ∘ f) :=
  Finset.cons_induction_on s (by simp only [sum_empty, fold_empty, natDegree_zero, le_refl])
    fun a s has ih =>
    calc
      _ ≤ max (natDegree (f a)) (natDegree (∑ i ∈ s, f i)) := by
        rw [Finset.sum_cons]; exact natDegree_add_le _ _
      _ ≤ _ := by rw [fold_cons]; exact max_le_max le_rfl ih

theorem natDegree_sum_le_of_forall_le {n : ℕ} (s : Finset ι) (f : ι → SkewPolynomial R)
    (h : ∀ i ∈ s, natDegree (f i) ≤ n) :
    natDegree (∑ i ∈ s, f i) ≤ n :=
  le_trans (natDegree_sum_le s f) <| (Finset.fold_max_le n).mpr <| by simpa

theorem Monic.ne_zero [Nontrivial R] {p : SkewPolynomial R} (hp : p.Monic) :
    p ≠ 0 := by
  rintro rfl
  simp [Monic] at hp

theorem Monic.ne_zero_of_ne (h : (0 : R) ≠ 1) {p : SkewPolynomial R} (hp : p.Monic) : p ≠ 0 := by
  nontriviality R
  exact hp.ne_zero

lemma Monic.ne_zero_of_C [Nontrivial R] {c : R} (hc : Monic (C c)) : c ≠ 0 := by
  rintro rfl
  simp [Monic] at hc

section MulSemiringAction

variable [MulSemiringAction (Multiplicative ℕ) R]

theorem degree_mul_le (p q : SkewPolynomial R) : degree (p * q) ≤ degree p + degree q := by
  rw [degree, support_eq_skewMonoidAlgebra_support]
  apply le_trans (Finset.max_mono (map_subset_map.mpr (SkewMonoidAlgebra.support_mul p q)))
  simp only [Finset.mul_def, Finset.max_le_iff, mem_map_equiv, Multiplicative.toAdd_symm_eq,
    mem_image, mem_product, SkewMonoidAlgebra.mem_support_iff, ne_eq, Prod.exists,
    Multiplicative.exists, forall_exists_index, and_imp]
  intro n a b ha hb hn
  have ha' : a ∈ map Multiplicative.toAdd.toEmbedding (SkewMonoidAlgebra.support p) := by
    simp [ha]
  have hb' : b ∈ map Multiplicative.toAdd.toEmbedding (SkewMonoidAlgebra.support q) := by
    simp [hb]
  have hn' : n = a + b := by aesop
  simp_rw [degree, support_eq_skewMonoidAlgebra_support, hn', WithBot.coe_add]
  exact add_le_add (le_max ha') (le_max hb')

theorem degree_mul_le_of_le {a b : WithBot ℕ} (hp : degree p ≤ a) (hq : degree q ≤ b) :
    degree (p * q) ≤ a + b := by grw [degree_mul_le, hp, hq]

theorem degree_pow_le (p : SkewPolynomial R) : ∀ n : ℕ, degree (p ^ n) ≤ n • degree p
  | 0 => by rw [pow_zero, zero_nsmul]; exact degree_one_le
  | n + 1 => by grw [pow_succ, succ_nsmul, degree_mul_le, degree_pow_le]

theorem degree_pow_le_of_le {a : WithBot ℕ} (b : ℕ) (hp : degree p ≤ a) :
    degree (p ^ b) ≤ b * a := by
  induction b with
  | zero => simp [degree_one_le]
  | succ n hn =>
      rw [Nat.cast_succ, add_mul, one_mul, pow_succ]
      exact degree_mul_le_of_le hn hp
@[simp]
theorem leadingCoeff_monomial (a : R) (n : ℕ) : leadingCoeff (monomial n a) = a := by
  classical
  by_cases ha : a = 0
  · simp only [ha, (monomial n).map_zero, leadingCoeff_zero]
  · rw [leadingCoeff, natDegree_monomial, if_neg ha, coeff_monomial]
    simp

theorem leadingCoeff_C_mul_X_pow (a : R) (n : ℕ) : leadingCoeff (C a * X ^ n) = a := by
  rw [C_mul_X_pow_eq_monomial, leadingCoeff_monomial]

theorem leadingCoeff_C_mul_X (a : R) : leadingCoeff (C a * X) = a := by
  simpa using leadingCoeff_C_mul_X_pow a 1

@[simp]
theorem leadingCoeff_C (a : R) : leadingCoeff (C a) = a :=
  leadingCoeff_monomial a 0

theorem leadingCoeff_X_pow (n : ℕ) : leadingCoeff ((X : SkewPolynomial R) ^ n) = 1 := by
  simpa [C_1] using leadingCoeff_C_mul_X_pow (1 : R) n

theorem leadingCoeff_X : leadingCoeff (X : SkewPolynomial R) = 1 := by
  simpa using @leadingCoeff_X_pow R _ _ 1

@[simp]
theorem monic_X_pow (n : ℕ) : Monic (X ^ n : SkewPolynomial R) := leadingCoeff_X_pow n

@[simp]
theorem monic_X : Monic (X : SkewPolynomial R) := leadingCoeff_X

theorem leadingCoeff_one : leadingCoeff (1 : SkewPolynomial R) = 1 := leadingCoeff_C 1

@[simp]
theorem monic_one : Monic (1 : SkewPolynomial R) := leadingCoeff_C _

theorem Monic.ne_zero_of_polynomial_ne {r} (hp : Monic p) (hne : q ≠ r) : p ≠ 0 :=
  haveI := Nontrivial.of_polynomial_ne hne
  hp.ne_zero

theorem natDegree_mul_le {p q : SkewPolynomial R} :
    natDegree (p * q) ≤ natDegree p + natDegree q := by
  apply natDegree_le_of_degree_le
  apply le_trans (degree_mul_le p q)
  rw [Nat.cast_add]
  apply add_le_add <;> apply degree_le_natDegree

theorem natDegree_mul_le_of_le (hp : natDegree p ≤ m) (hg : natDegree q ≤ n) :
    natDegree (p * q) ≤ m + n :=
natDegree_mul_le.trans <| add_le_add ‹_› ‹_›

theorem natDegree_pow_le {p : SkewPolynomial R} {n : ℕ} : (p ^ n).natDegree ≤ n * p.natDegree := by
  induction n with
  | zero => simp
  | succ n ih => grw [pow_succ, Nat.succ_mul, natDegree_mul_le, ih]

theorem natDegree_pow_le_of_le (n : ℕ) (hp : natDegree p ≤ m) :
    natDegree (p ^ n) ≤ n * m :=
  natDegree_pow_le.trans (Nat.mul_le_mul le_rfl ‹_›)

end MulSemiringAction


theorem natDegree_eq_zero_iff_degree_le_zero : p.natDegree = 0 ↔ p.degree ≤ 0 := by
  rw [← nonpos_iff_eq_zero, natDegree_le_iff_degree_le, Nat.cast_zero]

theorem degree_zero_le : degree (0 : SkewPolynomial R) ≤ 0 :=
  natDegree_eq_zero_iff_degree_le_zero.mp rfl

theorem degree_le_iff_coeff_zero (f : SkewPolynomial R) (n : WithBot ℕ) :
    degree f ≤ n ↔ ∀ m : ℕ, n < m → coeff f m = 0 := by
  simp [degree, ← not_le, not_imp_comm, Nat.cast_withBot]

theorem degree_lt_iff_coeff_zero (f : SkewPolynomial R) (n : ℕ) :
    degree f < n ↔ ∀ m : ℕ, n ≤ m → coeff f m = 0 := by
  simp only [degree, Finset.sup_lt_iff (WithBot.bot_lt_coe n), mem_support_iff,
    WithBot.coe_lt_coe, ← @not_le ℕ, max_eq_sup_coe, Nat.cast_withBot, Ne, not_imp_not]

theorem natDegree_pos_iff_degree_pos : 0 < natDegree p ↔ 0 < degree p :=
  lt_iff_lt_of_le_iff_le natDegree_le_iff_degree_le

end Semiring

section NontrivialSemiring

variable [Semiring R] [Nontrivial R] {p q : SkewPolynomial R} (n : ℕ)
variable [MulSemiringAction (Multiplicative ℕ) R]

@[simp]
theorem degree_X_pow : degree ((X : SkewPolynomial R) ^ n) = n := by
  rw [X_pow_eq_monomial, degree_monomial _ (one_ne_zero' R)]

@[simp]
theorem natDegree_X_pow : natDegree ((X : SkewPolynomial R) ^ n) = n :=
  natDegree_eq_of_degree_eq_some (degree_X_pow n)

end NontrivialSemiring

section Ring

variable [Ring R] {p q : SkewPolynomial R}
variable [MulSemiringAction (Multiplicative ℕ) R]

theorem degree_sub_le (p q : SkewPolynomial R) : degree (p - q) ≤ max (degree p) (degree q) := by
  rw [sub_eq_add_neg]
  simpa only [degree_neg q] using degree_add_le p (-q)

theorem degree_sub_le_of_le {a b : WithBot ℕ} (hp : degree p ≤ a) (hq : degree q ≤ b) :
    degree (p - q) ≤ max a b :=
  (p.degree_sub_le q).trans <| max_le_max ‹_› ‹_›

theorem natDegree_sub_le (p q : SkewPolynomial R) :
    natDegree (p - q) ≤ max (natDegree p) (natDegree q) := by
  rw [sub_eq_add_neg]
  simpa only [natDegree_neg q] using natDegree_add_le p (-q)

theorem natDegree_sub_le_of_le (hp : natDegree p ≤ m) (hq : natDegree q ≤ n) :
    natDegree (p - q) ≤ max m n :=
  (p.natDegree_sub_le q).trans <| max_le_max ‹_› ‹_›

theorem degree_sub_lt (hd : degree p = degree q) (hp0 : p ≠ 0)
    (hlc : leadingCoeff p = leadingCoeff q) : degree (p - q) < degree p :=
  have hp : monomial (natDegree p) (leadingCoeff p) + p.erase (natDegree p) = p :=
    monomial_add_erase _ _
  have hq : monomial (natDegree q) (leadingCoeff q) + q.erase (natDegree q) = q :=
    monomial_add_erase _ _
  have hd' : natDegree p = natDegree q := by unfold natDegree; rw [hd]
  have hq0 : q ≠ 0 := mt degree_eq_bot.2 (hd ▸ mt degree_eq_bot.1 hp0)
  calc
    degree (p - q) = degree (erase (natDegree q) p + -erase (natDegree q) q) := by
      conv =>
        lhs
        rw [← hp, ← hq, hlc, hd', add_sub_add_left_eq_sub, sub_eq_add_neg]
    _ ≤ max (degree (erase (natDegree q) p)) (degree (erase (natDegree q) q)) :=
      (degree_neg (erase (natDegree q) q) ▸ degree_add_le _ _)
    _ < degree p := max_lt_iff.2 ⟨hd' ▸ degree_erase_lt hp0, hd.symm ▸ degree_erase_lt hq0⟩

theorem degree_X_sub_C_le (r : R) : (X - C r).degree ≤ 1 :=
  (degree_sub_le _ _).trans (max_le degree_X_le (degree_C_le.trans zero_le_one))

theorem natDegree_X_sub_C_le (r : R) : (X - C r).natDegree ≤ 1 :=
  natDegree_le_iff_degree_le.2 <| degree_X_sub_C_le r

end Ring

end SkewPolynomial
