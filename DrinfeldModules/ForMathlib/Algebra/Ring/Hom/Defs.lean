/-
Copyright (c) 2026 María Inés de Frutos-Fernández, Xavier Généreux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: María Inés de Frutos-Fernández, Xavier Généreux
-/
import Mathlib.Algebra.Ring.Hom.Defs

/-! # Right cancellability -/

open Function

-- TODO: PR to Mathlib.Logic.Function.Defs
theorem Function.Injective.right_cancellable {α β γ : Sort*} {f : β → γ} (hf : Injective f)
    {g₁ g₂ : α → β} :
    f ∘ g₁ = f ∘ g₂ ↔ g₁ = g₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  ext x
  by_contra hx
  have h' : f ∘ g₁ ≠ f ∘ g₂ := by
    simp only [ne_eq, funext_iff, comp_apply, not_forall]
    exact ⟨x, fun a => hx (hf a)⟩
  exact h' h

-- TODO: PR to Mathlib.Algebra.Ring.Hom.Defs
theorem RingHom.Injective.right_cancellable {α β γ : Type*} [Ring α] [Ring β] [Ring γ]
    {f : β →+* γ} (hf : Injective f) {g₁ g₂ : α →+* β} :
    f.comp g₁ = f.comp g₂ ↔ g₁ = g₂ := by
  simp only [comp, mk.injEq, MonoidHom.mk.injEq, OneHom.mk.injEq]
  change f ∘ g₁ = f ∘ g₂ ↔ g₁ = g₂
  rw [Function.Injective.right_cancellable hf]
  simp only [DFunLike.coe_fn_eq]
