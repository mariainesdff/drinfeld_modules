import Mathlib.RingTheory.Algebraic.Basic

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A] {r : A} [Nontrivial R]

@[grind →]
theorem Transcendental.ne_zero (ht : Transcendental R r) : r ≠ 0 := by
  rintro ⟨rfl⟩
  apply ht isAlgebraic_zero
