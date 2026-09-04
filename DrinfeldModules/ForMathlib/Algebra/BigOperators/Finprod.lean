/-
Copyright (c) 2026 María Inés de Frutos-Fernández, Xavier Généreux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: María Inés de Frutos-Fernández, Xavier Généreux
-/
import Mathlib.Algebra.BigOperators.Finprod

/-! # Finite products and sums over types and sets -/

noncomputable section

section ProductFormula

-- Mathlib.Algebra.BigOperators.Group.Finset.Basic
theorem Finset.prod_zpow_eq_zpow_sum {ι G : Type*} [CommGroup G] (s : Finset ι) (f : ι → ℤ)
    (g : G) : ∏ i ∈ s, g ^ f i = g ^ ∑ i ∈ s, f i := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi h =>
    simp [h, zpow_add]

-- Mathlib.Algebra.BigOperators.GroupWithZero.Finset
theorem Finset.prod_zpow_eq_zpow_sum₀ {ι G : Type*} [CommGroupWithZero G] (s : Finset ι) (f : ι → ℤ)
    {g : G} (hg : g ≠ 0) : ∏ i ∈ s, g ^ f i = g ^ ∑ i ∈ s, f i := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi h =>
    simp [h, zpow_add₀ hg]

-- Mathlib.Algebra.BigOperators.Finprod
theorem finprod_zpow_eq_zpow_finsum₀ {ι G₀ : Type*} (f : ι → ℤ) [CommGroupWithZero G₀]
    [LinearOrder G₀] [PosMulStrictMono G₀] [ZeroLEOneClass G₀] {g : G₀} (hg : 0 < g) :
    ∏ᶠ (i : ι), g ^ (f i) = g ^ ∑ᶠ (i : ι), f i := by
  classical
  by_cases hg1 : g = 1
  · simp [hg1]
  rw [finprod_def, finsum_def]
  have hsupp : f.support = (fun a ↦ g ^ (f a)).mulSupport := by
    ext x
    simp  [zpow_eq_one_iff_right₀ hg.le hg1]
  have : Function.HasFiniteSupport f ↔ Function.HasFiniteMulSupport (fun i ↦ g ^ (f i)) := by
    simp [Function.HasFiniteMulSupport, Function.HasFiniteSupport, hsupp]
  simp_rw [this]
  split_ifs with h
  · rw [Finset.prod_zpow_eq_zpow_sum₀ _ _ hg.ne']
    congr; ext; simp [hsupp]
  · simp
