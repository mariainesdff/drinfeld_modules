import Mathlib.Algebra.BigOperators.NatAntidiagonal

namespace Multiplicative

open Finset Multiplicative

variable {A : Type*} [AddMonoid A] [HasAntidiagonal A] (a : A)

-- Mathlib.Algebra.BigOperators.NatAntidiagonal
abbrev ofAdd_antidiagonal : Finset (Multiplicative A × Multiplicative A) :=
  Finset.map ⟨fun p ↦ (ofAdd p.1 , ofAdd p.2), fun _ _ a ↦ a⟩ (antidiagonal a : Finset (A × A))

lemma mem_ofAdd_antidiagonal_iff_prod_eq {p : Multiplicative A × Multiplicative A} :
    p ∈ ofAdd_antidiagonal a ↔ p.1 * p.2 = ofAdd a := by
  rw [mem_map, ← ofAdd_toAdd (p.1 * p.2), Equiv.apply_eq_iff_eq ofAdd]
  refine ⟨fun h ↦ ?_, fun h ↦ ⟨(toAdd p.1, toAdd p.2), ⟨by simpa using h, by simp⟩⟩⟩
  obtain ⟨a, ha, h⟩ := h
  simpa [← h] using ha

set_option backward.isDefEq.respectTransparency false in
lemma mem_ofAdd_antidiagonal_iff_toAdd_mem_antidiagonal {p : Multiplicative A × Multiplicative A} :
    p ∈ ofAdd_antidiagonal a ↔ toAdd p ∈ antidiagonal a := by
  rw [mem_ofAdd_antidiagonal_iff_prod_eq, mem_antidiagonal]
  rfl

end Multiplicative
