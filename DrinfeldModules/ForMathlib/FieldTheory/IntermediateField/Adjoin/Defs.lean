/-
Copyright (c) 2026 María Inés de Frutos-Fernández, Xavier Généreux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: María Inés de Frutos-Fernández, Xavier Généreux
-/
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs

/-! # adjoin_eq_adjoin_inv -/
open IntermediateField Set

variable {F K : Type*} [Field F] [Field K] [Algebra F K]

theorem adjoin_eq_adjoin_inv (x : K) : F⟮x⟯ = F⟮x⁻¹⟯ := by
  refine le_antisymm ?_ ?_ <;> rw [adjoin_le_iff] <;>
  rintro x rfl
  · rw [SetLike.mem_coe, ← inv_mem_iff]
    exact mem_adjoin_simple_self F x⁻¹
  · exact inv_mem (subset_adjoin F {x} (mem_singleton x))
