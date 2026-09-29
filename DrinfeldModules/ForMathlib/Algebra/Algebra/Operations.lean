/-
Copyright (c) 2026 María Inés de Frutos-Fernández, Xavier Généreux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: María Inés de Frutos-Fernández, Xavier Généreux
-/
import Mathlib.Algebra.Algebra.Operations

/-! # Identity as an `AlgEquiv` and related results -/

namespace AlgEquiv

/-- The identity map on `A` as an `R`-algebra map. -/
@[simps]
def id (R A : Type*) [CommSemiring R] [Semiring A] [Algebra R A] :
    A ≃ₐ[R] A where
  __ := AlgHom.id R A
  invFun := AlgHom.id R A

lemma id_symm {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A] :
    ((id R A).symm) = id R A := by
  ext a
  simp

theorem coe_zpow {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A] (e : A ≃ₐ[R] A) (n : ℤ) :
    ⇑(e ^ n) = if 0 ≤ n then e^[n.natAbs] else e.symm^[n.natAbs] := by
  ext a
  split_ifs with hn
  · simp [← AlgEquiv.coe_pow, ← zpow_natCast, abs_of_nonneg hn]
  · nth_rw 1 [Int.eq_neg_natAbs_of_nonpos (not_le.mp hn).le]
    rw [← inv_zpow', zpow_natCast, AlgEquiv.coe_pow]
    simp

@[simp]
lemma iterate_id (R A : Type*) [CommSemiring R] [Semiring A] [Algebra R A] (n : ℕ) :
    ((AlgEquiv.id R A) ^[n]) = AlgEquiv.id R A := by
  ext a
  induction n with
  | zero => simp
  | succ n hn => simp [hn]

lemma zpow_id (R A : Type*) [CommSemiring R] [Semiring A] [Algebra R A] (n : ℤ) :
    (AlgEquiv.id R A ^ n) = AlgEquiv.id R A := by
  ext a
  rw [AlgEquiv.coe_zpow]
  split_ifs with hn
  · simp
  · simp [id_symm]

end AlgEquiv
