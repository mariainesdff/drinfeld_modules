/-
Copyright (c) 2026 María Inés de Frutos-Fernández, Xavier Généreux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: María Inés de Frutos-Fernández, Xavier Généreux
-/
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Algebra.Order.Antidiag.Prod

/-! # To be deleted (superseded by #38623)-/

namespace Finset

/-- The class of additive monoids with an antidiagonal -/
class HasMulAntidiagonal (A : Type*) [Monoid A] where
  /-- The antidiagonal of an element `n` is the finset of pairs `(i, j)` such that `i * j = n`. -/
  antidiagonal : A → Finset (A × A)
  /-- A pair belongs to `antidiagonal n` iff the product of its components is equal to `n`. -/
  mem_antidiagonal {n} {a} : a ∈ antidiagonal n ↔ a.fst * a.snd = n

export HasMulAntidiagonal (antidiagonal mem_antidiagonal)

attribute [simp] HasMulAntidiagonal.mem_antidiagonal

open Multiplicative

instance {A : Type*} [AddMonoid A] [HasAntidiagonal A] :
    HasMulAntidiagonal (Multiplicative A) where
  antidiagonal a := Finset.map ⟨fun p ↦ (ofAdd p.1 , ofAdd p.2), fun _ _ a ↦ a⟩
    (antidiagonal a : Finset (A × A))
  mem_antidiagonal {a p} := by
    rw [mem_map, ← ofAdd_toAdd (p.1 * p.2)]
    refine ⟨fun h ↦ ?_, fun h ↦ ⟨(toAdd p.1, toAdd p.2), ⟨by simpa using h, by simp⟩⟩⟩
    obtain ⟨a, ha, h⟩ := h
    simpa [← h] using ha

lemma mem_antidiagonal_ofAdd_iff_toAdd_mem_antidiagonal {A : Type*} [AddMonoid A] [HasAntidiagonal A]
   {a : A} {p : Multiplicative A × Multiplicative A} :
    p ∈ antidiagonal (ofAdd a) ↔ (toAdd p.1, toAdd p.2) ∈ antidiagonal a := by
  simp only [HasMulAntidiagonal.mem_antidiagonal, HasAntidiagonal.mem_antidiagonal]
  rw [Multiplicative.ext_iff, toAdd_mul, toAdd_ofAdd]

end Finset
