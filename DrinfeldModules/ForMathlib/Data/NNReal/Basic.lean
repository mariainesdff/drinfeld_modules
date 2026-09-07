/-
Copyright (c) 2026 María Inés de Frutos-Fernández, Xavier Généreux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: María Inés de Frutos-Fernández, Xavier Généreux
-/
import Mathlib.Basic.NNReal.Basic

/-! # Nonnegative real numbers -/

open NNReal

lemma NNReal.coe_finprod {α : Type*} (f : α → ℝ≥0) : ∏ᶠ a, (f a : ℝ) = ∏ᶠ a, f a := by
  classical
  rw [finprod_def, finprod_def]
  have hsupp : f.mulSupport = (fun a ↦ (f a : ℝ)).mulSupport := by ext; simp
  have : Function.HasFiniteMulSupport f ↔ Function.HasFiniteMulSupport (fun a ↦ (f a : ℝ)) := by
    simp [Function.HasFiniteMulSupport, hsupp]
  simp_rw [this]
  split_ifs with h'
  · simp only [NNReal.coe_prod]
    congr 1; ext a;
    -- TODO: why does `simp` fail?
    rw [Set.Finite.mem_toFinset h',
      Set.Finite.mem_toFinset (Eq.mpr_prop (propext this) h'), hsupp]
  · simp
