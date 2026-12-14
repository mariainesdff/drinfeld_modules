/-
Copyright (c) 2026 María Inés de Frutos-Fernández, Xavier Généreux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: María Inés de Frutos-Fernández, Xavier Généreux
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # Big operators -/

@[to_additive (attr := simp)]
lemma iterate_map_prod {M F ι : Type*} [CommMonoid M] [FunLike F M M] [MonoidHomClass F M M]
    (f : F) (n : ℕ) (s : Finset ι) (g : ι → M) :
    f^[n] (∏ k ∈ s, g k) = ∏ k ∈ s, f^[n] (g k) := by
  induction n with
  | zero => simp
  | succ n hn =>
    simp only [Function.iterate_succ', Function.comp_apply]
    rw [hn, map_prod]
