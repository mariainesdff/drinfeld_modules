/-
Copyright (c) 2026 María Inés de Frutos-Fernández, Xavier Généreux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: María Inés de Frutos-Fernández, Xavier Généreux
-/
import Mathlib.RingTheory.ClassGroup.Basic

/-!
### Powers of ideals by the class number are principal.
-/

open ClassGroup in
theorem ClassGroup.pow_card_isPrincipal {R : Type*} [CommRing R] [IsDedekindDomain R]
    (I : Ideal R) : (I ^ Nat.card (ClassGroup R)).IsPrincipal := by
  by_cases hI : I = 0
  · rw [hI, zero_pow_eq]
    split_ifs
    · simp [Ideal.one_eq_top, top_isPrincipal]
    · simp [bot_isPrincipal]
  · by_cases h : Nat.card (ClassGroup R) = 0
    · simp [h, top_isPrincipal]
    · have hI_pow : I ^ Nat.card (ClassGroup R) ∈ nonZeroDivisors (Ideal R) :=
        mem_nonZeroDivisors_iff_ne_zero.mpr ((pow_ne_zero_iff h).mpr hI)
      rw [← ClassGroup.mk0_eq_one_iff hI_pow]
      have : mk0 ⟨I ^ Nat.card (ClassGroup R), hI_pow⟩ =
        (mk0 ⟨I, mem_nonZeroDivisors_iff_ne_zero.mpr hI⟩) ^ Nat.card (ClassGroup R) := by
        rw [← map_pow]
        congr
      rw [this, pow_card_eq_one']
