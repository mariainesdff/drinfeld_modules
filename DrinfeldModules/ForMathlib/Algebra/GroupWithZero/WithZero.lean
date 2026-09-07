/-
Copyright (c) 2026 María Inés de Frutos-Fernández, Xavier Généreux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: María Inés de Frutos-Fernández, Xavier Généreux
-/
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.GroupWithZero.WithZero

/-! # expMonoidHom -/
section

-- PR to Mathlib.Algebra.FiniteSupport.Basic
theorem Function.HasFiniteSupport.hasFiniteMulSupport {α M N : Type*} [Zero M] [One N]
    {g : M → N} {f : α → M} (hf : HasFiniteSupport f) (hg : g 0 = 1) :
    HasFiniteMulSupport fun (a : α) => g (f a) :=
  hf.subset (by aesop)

theorem Function.HasFiniteMulSupport.hasFiniteSupport {α M N : Type*} [One M] [Zero N]
    {g : M → N} {f : α → M} (hf : HasFiniteMulSupport f) (hg : g 1 = 0) :
    HasFiniteSupport fun (a : α) => g (f a) :=
  hf.subset (by aesop)

end

namespace WithZero

open Function

variable {α M : Type*} [AddCommMonoid M]

/-- The exponential function as a monoid hom from `Multiplicative M` to
  `WithZero (Multiplicative M)` -/
@[simps]
noncomputable def expMonoidHom : MonoidHom (Multiplicative M) (WithZero (Multiplicative M)) :=
  { toFun := fun z => exp z.toAdd,
    map_one' := by simp,
    map_mul' := by simp [exp_add] }

theorem exp_sum (f : α → M) (s : Finset α) :
    exp (∑ x ∈ s, f x) = ∏ x ∈ s, exp (f x) :=
  map_prod (M := Multiplicative M) expMonoidHom f s

theorem exp_finsum (f : α → M) :
    exp (∑ᶠ (i : α), f i) = ∏ᶠ (i : α), exp (f i) := by
  classical
  by_cases hf : Function.HasFiniteSupport f
  · rw [finsum_def, dite_eq_left hf, exp_sum, finprod_def,
      dite_eq_left (hf.hasFiniteMulSupport exp_zero)]
    congr
    aesop
  · rw [finsum_def, dite_eq_right hf, exp_zero, finprod_def, dite_eq_right]
    by_contra h
    have := h.hasFiniteSupport log_one
    aesop

end WithZero
