import Mathlib.Algebra.Group.Submonoid.Basic

-- In #37434

variable {R : Type*} [Monoid R] (S : Submonoid R)

theorem IsUnit.of_submonoid (a : S) (h : IsUnit a) : IsUnit (a : R) := by
  rw [isUnit_iff_exists] at *
  obtain ⟨b, left, right⟩ := h
  exact ⟨b, by simpa [Subtype.ext_iff] using left, by simpa [Subtype.ext_iff] using right⟩
