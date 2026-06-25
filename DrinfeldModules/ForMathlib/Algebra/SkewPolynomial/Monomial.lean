/-
Copyright (c) 2025 María Inés de Frutos-Fernández, Xavier Généreux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: María Inés de Frutos-Fernández, Xavier Généreux
-/
import Mathlib.Algebra.Group.Nat.Hom
import DrinfeldModules.ForMathlib.Algebra.SkewPolynomial.Coeff

/-!
# Univariate monomials
-/

noncomputable section

namespace SkewPolynomial

universe u

variable {R : Type u} [Semiring R] {a b : R} {m n : ℕ}
    {p q r : SkewPolynomial R}

theorem monomial_one_eq_iff [Nontrivial R] {i j : ℕ} :
    (monomial i 1 : SkewPolynomial R) = monomial j 1 ↔ i = j :=
  ⟨fun h ↦ by simp only [ext_iff, coeff_monomial] at h; simpa using h j, fun h ↦ by rw [h]⟩

instance infinite [Nontrivial R] : Infinite (SkewPolynomial R ):=
  Infinite.of_injective (fun i => monomial i 1) fun m n h => by simpa [monomial_one_eq_iff] using h

theorem card_support_le_one_iff_monomial {f : SkewPolynomial R} :
    Finset.card f.support ≤ 1 ↔ ∃ n a, f = monomial n a := by
  constructor
  · intro H
    rw [Finset.card_le_one_iff_subset_singleton] at H
    rcases H with ⟨n, hn⟩
    refine ⟨n, f.coeff n, ?_⟩
    ext i
    by_cases hi : i = n
    · simp [hi, coeff_monomial]
    · have : f.coeff i = 0 := by
        rw [← notMem_support_iff]
        exact fun hi' => hi (Finset.mem_singleton.1 (hn hi'))
      simp [this, Ne.symm hi, coeff_monomial]
  · rintro ⟨n, a, rfl⟩
    rw [← Finset.card_singleton n]
    apply Finset.card_le_card
    sorry
    -- exact support_monomial' _

theorem ringHom_ext [MulSemiringAction (Multiplicative ℕ) R] {S} [Semiring S]
    {f g : SkewPolynomial R →+* S} (h₁ : ∀ a, f (C a) = g (C a))
    (h₂ : f X = g X) : f = g := by
  ext p
  rw [← p.sum_C_mul_X_pow_eq]
  simp only [sum_def, map_sum, map_mul, map_pow]
  exact Finset.sum_congr rfl (by simp [h₁, h₂])

@[ext high]
theorem ringHom_ext' [MulSemiringAction (Multiplicative ℕ) R] {S} [Semiring S]
    {f g : SkewPolynomial R →+* S} (h₁ : f.comp CRingHom = g.comp CRingHom) (h₂ : f X = g X) :
    f = g :=
  ringHom_ext (RingHom.congr_fun h₁) h₂

end SkewPolynomial
