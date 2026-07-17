/-
Copyright (c) 2026 María Inés de Frutos-Fernández, Xavier Généreux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: María Inés de Frutos-Fernández, Xavier Généreux
-/
import DrinfeldModules.ForMathlib.Algebra.SkewPolynomial.Eval.Defs
import DrinfeldModules.ForMathlib.Algebra.SkewPolynomial.Degree.Support
import Mathlib.Algebra.Prime.Lemmas
import Mathlib.Data.Nat.WithBot

/-!
# Theory of degrees of skew polynomials

Some of the main results include
- `natDegree_comp_le` : The degree of the composition is at most the product of degrees

-/

noncomputable section

open SkewPolynomial

open Finsupp Finset

namespace SkewPolynomial

universe u v w

variable {R : Type u} {S : Type v} {ι : Type w} {a b : R} {m n : ℕ}

section Semiring

variable [Semiring R] {p q r : SkewPolynomial R}

section Degree

theorem degree_pos_of_root [MulSemiringAction (Multiplicative ℕ) R] [NoZeroDivisors R]
    {p : SkewPolynomial R} (hp : p ≠ 0) (ha : a ≠ 0) (h : IsRoot p a) : 0 < degree p :=
  lt_of_not_ge fun hlt => by
    have := eq_C_of_degree_le_zero hlt
    rw [IsRoot, this, eval_C] at h
    rw [(mul_eq_zero.mp h).resolve_right ha, C_0] at this
    contradiction

theorem natDegree_le_iff_coeff_eq_zero : p.natDegree ≤ n ↔ ∀ N : ℕ, n < N → p.coeff N = 0 := by
  simp_rw [natDegree_le_iff_degree_le, degree_le_iff_coeff_zero, Nat.cast_lt]

theorem natDegree_add_le_iff_left {n : ℕ} (p q : SkewPolynomial R) (qn : q.natDegree ≤ n) :
    (p + q).natDegree ≤ n ↔ p.natDegree ≤ n := by
  refine ⟨fun h => ?_, fun h => natDegree_add_le_of_degree_le h qn⟩
  refine natDegree_le_iff_coeff_eq_zero.mpr fun m hm => ?_
  convert natDegree_le_iff_coeff_eq_zero.mp h m hm using 1
  rw [coeff_add, natDegree_le_iff_coeff_eq_zero.mp qn _ hm, add_zero]

theorem natDegree_add_le_iff_right {n : ℕ} (p q : SkewPolynomial R) (pn : p.natDegree ≤ n) :
    (p + q).natDegree ≤ n ↔ q.natDegree ≤ n := by
  rw [add_comm]
  exact natDegree_add_le_iff_left _ _ pn

-- TODO: Do we really want the following two lemmas? They are straightforward consequences of a
-- more atomic lemma
theorem natDegree_C_mul_le [MulSemiringAction (Multiplicative ℕ) R] (a : R)
    (f : SkewPolynomial R) : (C a * f).natDegree ≤ f.natDegree := by
  simpa using natDegree_mul_le (p := C a)

theorem natDegree_mul_C_le [MulSemiringAction (Multiplicative ℕ) R] (f : SkewPolynomial R)
    (a : R) : (f * C a).natDegree ≤ f.natDegree := by
  simpa using natDegree_mul_le (q := C a)

theorem eq_natDegree_of_le_mem_support (pn : p.natDegree ≤ n) (ns : n ∈ p.support) :
    p.natDegree = n :=
  le_antisymm pn (le_natDegree_of_mem_supp _ ns)

theorem natDegree_C_mul_eq_of_mul_eq_one [MulSemiringAction (Multiplicative ℕ) R] {ai : R}
    (au : ai * a = 1) : (C a * p).natDegree = p.natDegree :=
  le_antisymm (natDegree_C_mul_le a p)
    (calc
      p.natDegree = (1 * p).natDegree := by nth_rw 1 [← one_mul p]
      _ = (C ai * (C a * p)).natDegree := by simp [← C_1, ← au, ← CRingHom_eq_C, map_mul, mul_assoc]
      _ ≤ (C a * p).natDegree := natDegree_C_mul_le ai (C a * p))

theorem natDegree_mul_C_eq_of_mul_eq_one [MulSemiringAction (Multiplicative ℕ) R] {ai : R}
    (au : a * ai = 1) : (p * C a).natDegree = p.natDegree :=
  le_antisymm (natDegree_mul_C_le p a)
    (calc
      p.natDegree = (p * 1).natDegree := by nth_rw 1 [← mul_one p]
      _ = (p * C a * C ai).natDegree := by simp [← C_1, ← au, ← CRingHom_eq_C, map_mul, mul_assoc]
      _ ≤ (p * C a).natDegree := natDegree_mul_C_le (p * C a) ai)

/-- Although not explicitly stated, the assumptions of lemma `natDegree_mul_C_eq_of_mul_ne_zero`
force the polynomial `p` to be non-zero, via `p.leadingCoeff ≠ 0`.
-/
theorem natDegree_mul_C_eq_of_mul_ne_zero [MulSemiringAction (Multiplicative ℕ) R]
    (h : p.leadingCoeff * (⇑φ)^[p.natDegree] a ≠ 0) :
    (p * C a).natDegree = p.natDegree := by
  refine eq_natDegree_of_le_mem_support (natDegree_mul_C_le p a) ?_
  refine mem_support_iff.mpr ?_
  rwa [coeff_mul_C]

/-- Although not explicitly stated, the assumptions of lemma `natDegree_C_mul_of_mul_ne_zero`
force the polynomial `p` to be non-zero, via `p.leadingCoeff ≠ 0`.
-/
theorem natDegree_C_mul_of_mul_ne_zero [MulSemiringAction (Multiplicative ℕ) R]
    (h : a * p.leadingCoeff ≠ 0) : (C a * p).natDegree = p.natDegree := by
  refine eq_natDegree_of_le_mem_support (natDegree_C_mul_le a p) ?_
  refine mem_support_iff.mpr ?_
  rwa [coeff_C_mul]

lemma degree_C_mul_of_mul_ne_zero [MulSemiringAction (Multiplicative ℕ) R]
    (h : a * p.leadingCoeff ≠ 0) : (C a * p).degree = p.degree := by
  rw [degree_mul' (by simpa)]; simp [left_ne_zero_of_mul h]

theorem natDegree_add_coeff_mul [MulSemiringAction (Multiplicative ℕ) R] (f g : SkewPolynomial R) :
    (f * g).coeff (f.natDegree + g.natDegree) =
      f.coeff f.natDegree * (⇑φ)^[f.natDegree] (g.coeff g.natDegree) := by
  simp only [coeff_natDegree, coeff_mul_degree_add_degree]

theorem natDegree_lt_coeff_mul [MulSemiringAction (Multiplicative ℕ) R]
    (h : p.natDegree + q.natDegree < m + n) : (p * q).coeff (m + n) = 0 :=
  coeff_eq_zero_of_natDegree_lt (natDegree_mul_le.trans_lt h)

theorem coeff_add_eq_left_of_lt (qn : q.natDegree < n) : (p + q).coeff n = p.coeff n :=
  (coeff_add _ _ _).trans <|
    (congr_arg _ <| coeff_eq_zero_of_natDegree_lt <| qn).trans <| add_zero _

theorem coeff_add_eq_right_of_lt (pn : p.natDegree < n) : (p + q).coeff n = q.coeff n := by
  rw [add_comm]
  exact coeff_add_eq_left_of_lt pn

open scoped Function -- required for scoped `on` notation

theorem degree_sum_eq_of_disjoint (f : S → SkewPolynomial R) (s : Finset S)
    (h : Set.Pairwise { i | i ∈ s ∧ f i ≠ 0 } (Ne on degree ∘ f)) :
    degree (s.sum f) = s.sup fun i => degree (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx IH =>
    simp only [hx, Finset.sum_insert, not_false_iff, Finset.sup_insert]
    specialize IH (h.mono fun _ => by simp +contextual)
    rcases lt_trichotomy (degree (f x)) (degree (s.sum f)) with (H | H | H)
    · rw [← IH, sup_eq_right.mpr H.le, degree_add_eq_right_of_degree_lt H]
    · rcases s.eq_empty_or_nonempty with (rfl | hs)
      · simp
      obtain ⟨y, hy, hy'⟩ := Finset.exists_mem_eq_sup s hs fun i => degree (f i)
      rw [IH, hy'] at H
      by_cases hx0 : f x = 0
      · simp [hx0, IH]
      have hy0 : f y ≠ 0 := by
        contrapose! H
        simpa [H, degree_eq_bot] using hx0
      refine absurd H (h ?_ ?_ fun H => hx ?_)
      · simp [hx0]
      · simp [hy, hy0]
      · exact H.symm ▸ hy
    · rw [← IH, sup_eq_left.mpr H.le, degree_add_eq_left_of_degree_lt H]

theorem natDegree_sum_eq_of_disjoint (f : S → SkewPolynomial R) (s : Finset S)
    (h : Set.Pairwise { i | i ∈ s ∧ f i ≠ 0 } (Ne on natDegree ∘ f)) :
    natDegree (s.sum f) = s.sup fun i => natDegree (f i) := by
  by_cases! H : ∃ x ∈ s, f x ≠ 0
  · obtain ⟨x, hx, hx'⟩ := H
    have hs : s.Nonempty := ⟨x, hx⟩
    refine natDegree_eq_of_degree_eq_some ?_
    rw [degree_sum_eq_of_disjoint]
    · rw [← Finset.sup'_eq_sup hs, ← Finset.sup'_eq_sup hs,
        Nat.cast_withBot, Finset.coe_sup' hs, ←
        Finset.sup'_eq_sup hs]
      refine le_antisymm ?_ ?_
      · rw [Finset.sup'_le_iff]
        intro b hb
        by_cases hb' : f b = 0
        · simp [hb']
          aesop
        rw [degree_eq_natDegree hb', Nat.cast_withBot]
        exact Finset.le_sup' (fun i : S => (natDegree (f i) : WithBot ℕ)) hb
      · rw [Finset.sup'_le_iff]
        intro b hb
        simp only [Finset.le_sup'_iff, Function.comp_apply]
        by_cases hb' : f b = 0
        · refine ⟨x, hx, ?_⟩
          contrapose! hx'
          simpa [hb', Nat.WithBot.lt_zero_iff, degree_eq_bot] using hx'
        exact ⟨b, hb, (degree_eq_natDegree hb').ge⟩
    · exact h.imp fun x y hxy hxy' => hxy (natDegree_eq_of_degree_eq hxy')
  · rw [Finset.sum_eq_zero H, natDegree_zero, eq_comm, show 0 = ⊥ from rfl, Finset.sup_eq_bot_iff]
    intro x hx
    simp [H x hx]

variable [Semiring S]

theorem natDegree_pos_of_eval₂_root [MulSemiringAction (Multiplicative ℕ) S] [NoZeroDivisors S]
    {p : SkewPolynomial R} (hp : p ≠ 0) (f : R →+* S) {z : S} (hz : eval₂ f z p = 0) (hz0 : z ≠ 0)
    (inj : ∀ x : R, f x = 0 → x = 0) : 0 < natDegree p :=
  lt_of_not_ge fun hlt => by
    have A : p = C (p.coeff 0) := eq_C_of_natDegree_le_zero hlt
    rw [A, eval₂_C] at hz
    rw [inj (p.coeff 0) ((mul_eq_zero.mp hz).resolve_right hz0), C_0] at A
    exact hp A

theorem degree_pos_of_eval₂_root [MulSemiringAction (Multiplicative ℕ) S] [NoZeroDivisors S]
    {p : SkewPolynomial R} (hp : p ≠ 0) (f : R →+* S) {z : S} (hz : eval₂ f z p = 0) (hz0 : z ≠ 0)
    (inj : ∀ x : R, f x = 0 → x = 0) : 0 < degree p :=
  natDegree_pos_iff_degree_pos.mp (natDegree_pos_of_eval₂_root hp f hz hz0 inj)

@[simp]
theorem coe_lt_degree {p : SkewPolynomial R} {n : ℕ} :
    (n : WithBot ℕ) < degree p ↔ n < natDegree p := by
  by_cases h : p = 0
  · simp [h]
  simp [degree_eq_natDegree h, Nat.cast_lt]

theorem natDegree_pos_of_nextCoeff_ne_zero (h : p.nextCoeff ≠ 0) : 0 < p.natDegree := by
  grind [nextCoeff]

end Degree

end Semiring

section Ring

variable [Ring R] {p q : SkewPolynomial R}

theorem coeff_sub_eq_neg_right_of_lt (df : p.natDegree < n) : (p - q).coeff n = -q.coeff n := by
  rwa [sub_eq_add_neg, coeff_add_eq_right_of_lt, coeff_neg]

variable [MulSemiringAction (Multiplicative ℕ) R]

theorem natDegree_sub : (p - q).natDegree = (q - p).natDegree := by rw [← natDegree_neg, neg_sub]

theorem natDegree_sub_le_iff_left (qn : q.natDegree ≤ n) :
    (p - q).natDegree ≤ n ↔ p.natDegree ≤ n := by
  rw [← natDegree_neg] at qn
  rw [sub_eq_add_neg, natDegree_add_le_iff_left _ _ qn]

theorem natDegree_sub_le_iff_right (pn : p.natDegree ≤ n) :
    (p - q).natDegree ≤ n ↔ q.natDegree ≤ n := by rwa [natDegree_sub, natDegree_sub_le_iff_left]

theorem coeff_sub_eq_left_of_lt (dg : q.natDegree < n) : (p - q).coeff n = p.coeff n := by
  rw [← natDegree_neg] at dg
  rw [sub_eq_add_neg, coeff_add_eq_left_of_lt dg]

end Ring

section NoZeroDivisors

section Semiring

variable [Semiring R] [MulSemiringAction (Multiplicative ℕ) R] {p q : SkewPolynomial R} {a : R}

@[simp]
lemma nextCoeff_C_mul_X_add_C (ha : a ≠ 0) (c : R) : nextCoeff (C a * X + C c) = c := by
  rw [nextCoeff_of_natDegree_pos] <;> simp [ha]

lemma natDegree_eq_one : p.natDegree = 1 ↔ ∃ a ≠ 0, ∃ b, C a * X + C b = p := by
  refine ⟨fun hp ↦ ⟨p.coeff 1, fun h ↦ ?_, p.coeff 0, ?_⟩, ?_⟩
  · rw [← hp, coeff_natDegree, leadingCoeff_eq_zero] at h
    simp_all
  · ext n
    obtain _ | _ | n := n
    · simp
    · simp
    · simp only [coeff_add, coeff_mul_X, coeff_C_succ, add_zero]
      rw [coeff_eq_zero_of_natDegree_lt]
      simp [hp]
  · rintro ⟨a, ha, b, rfl⟩
    simp [ha]

end Semiring

section Ring

variable [Ring R] [MulSemiringAction (Multiplicative ℕ) R] {p q : SkewPolynomial R} {a : R}

variable [NoZeroDivisors R]

theorem degree_mul_C [InjectiveSMul (Multiplicative ℕ) R] (a0 : a ≠ 0) :
    (p * C a).degree = p.degree := by
  rw [degree_mul, degree_C a0, add_zero]

theorem degree_C_mul [InjectiveSMul (Multiplicative ℕ) R] (a0 : a ≠ 0) :
    (C a * p).degree = p.degree := by
  rw [degree_mul, degree_C a0, zero_add]

theorem natDegree_mul_C [InjectiveSMul (Multiplicative ℕ) R] (a0 : a ≠ 0) :
    (p * C a).natDegree = p.natDegree := by
  simp only [natDegree, degree_mul_C a0]

theorem natDegree_C_mul [InjectiveSMul (Multiplicative ℕ) R] (a0 : a ≠ 0) :
    (C a * p).natDegree = p.natDegree := by
  simp only [natDegree, degree_C_mul a0]

@[simp]
theorem nextCoeff_C_mul [InjectiveSMul (Multiplicative ℕ) R] :
    (C a * p).nextCoeff = a * p.nextCoeff := by
  by_cases h₀ : a = 0 <;> simp [h₀, nextCoeff, natDegree_C_mul]

@[simp]
theorem nextCoeff_mul_C [InjectiveSMul (Multiplicative ℕ) R] :
    (p * C a).nextCoeff = p.nextCoeff * (⇑φ)^[p.natDegree - 1] a := by
  by_cases h₀ : a = 0 <;> simp [h₀, nextCoeff, natDegree_mul_C]

end Ring

end NoZeroDivisors

section DivisionRing

variable {K : Type*} [DivisionRing K]

-- `simp` normal form of `degree_mul_leadingCoeff_inv`
lemma degree_leadingCoeff_inv {p : SkewPolynomial K} (hp0 : p ≠ 0) :
    degree (C (leadingCoeff p)⁻¹) = 0 := by
  simp [hp0]

variable [MulSemiringAction (Multiplicative ℕ) K]

instance : InjectiveSMul (Multiplicative ℕ) K where
  eq_zero_of_smul_eq_zero {c x} h :=
    (map_eq_zero (a := x) (MulSemiringAction.toRingHom (Multiplicative ℕ) K c)).mp h

/-! Useful lemmas for the "monicization" of a nonzero polynomial `p`. -/
@[simp]
theorem irreducible_mul_leadingCoeff_inv {p : SkewPolynomial K} :
    Irreducible (p * C (leadingCoeff p)⁻¹) ↔ Irreducible p := by
  by_cases hp0 : p = 0
  · simp [hp0]
  exact irreducible_mul_isUnit
    (isUnit_C.mpr (IsUnit.mk0 _ (inv_ne_zero (leadingCoeff_ne_zero.mpr hp0))))

lemma dvd_mul_leadingCoeff_inv {p q : SkewPolynomial K} (hp0 : p ≠ 0) :
    q ∣ p * C (leadingCoeff p)⁻¹ ↔ q ∣ p :=
  (isUnit_C.mpr (IsUnit.mk0 _ (inv_ne_zero (leadingCoeff_ne_zero.mpr hp0)))).dvd_mul_right

theorem monic_C_leadingCoeff_inv_mul {p : SkewPolynomial K} (h : p ≠ 0) :
    Monic (C (leadingCoeff p)⁻¹ * p) := by
  rw [Monic, leadingCoeff_mul, leadingCoeff_C, natDegree_C, Function.iterate_zero, id_eq,
    inv_mul_cancel₀ (show leadingCoeff p ≠ 0 from mt leadingCoeff_eq_zero.1 h)]

theorem degree_mul_leadingCoeff_inv (p : SkewPolynomial K) {q : SkewPolynomial K} (h : q ≠ 0) :
    degree (p * C (leadingCoeff q)⁻¹) = degree p := by
  have h₁ : (leadingCoeff q)⁻¹ ≠ 0 := inv_ne_zero (mt leadingCoeff_eq_zero.1 h)
  rw [degree_mul_C h₁]

theorem natDegree_mul_leadingCoeff_inv (p : SkewPolynomial K) {q : SkewPolynomial K} (h : q ≠ 0) :
    natDegree (p * C (leadingCoeff q)⁻¹) = natDegree p :=
  natDegree_eq_of_degree_eq (degree_mul_leadingCoeff_inv _ h)

theorem degree_mul_leadingCoeff_self_inv (p : SkewPolynomial K) :
    degree (p * C (leadingCoeff p)⁻¹) = degree p := by
  by_cases hp : p = 0
  · simp [hp]
  exact degree_mul_leadingCoeff_inv _ hp

theorem natDegree_mul_leadingCoeff_self_inv (p : SkewPolynomial K) :
    natDegree (p * C (leadingCoeff p)⁻¹) = natDegree p :=
  natDegree_eq_of_degree_eq (degree_mul_leadingCoeff_self_inv _)

-- `simp` normal form of `degree_mul_leadingCoeff_self_inv`
@[simp] lemma degree_add_degree_leadingCoeff_inv [InjectiveSMul (Multiplicative ℕ) K]
    (p : SkewPolynomial K) : degree p + degree (C (leadingCoeff p)⁻¹) = degree p := by
  rw [← degree_mul, degree_mul_leadingCoeff_self_inv]

end DivisionRing

end SkewPolynomial
