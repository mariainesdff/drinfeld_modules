/-
Copyright (c) 2026 María Inés de Frutos-Fernández, Xavier Généreux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: María Inés de Frutos-Fernández, Xavier Généreux
-/
import DrinfeldModules.CoeffRing.Basic
import Mathlib.NumberTheory.FunctionField

import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
import Mathlib.Algebra.Polynomial.SpecificDegree

/-! # Examples of poles -/

noncomputable section

open RatFunc Polynomial
section Polynomial

variable {k Γ : Type*} [Field k] [DecidableEq k⟮X⟯]

instance inftyValuation_pole : (inftyValuation k).ExistsPole k[X] where
  pole := X
  one_lt_valuation_pole := by
    simp only [algebraMap_X, inftyValuation.X]
    decide

instance coeffRing_inftyValuation_existsPole :
    (inftyValuation k).ExistsPole (coeffRing k (inftyValuation k)) :=
  have := polynomial_isCoeffRing k
  IsCoeffRing.existsPole_coeffRing k (inftyValuation k) k[X]

end Polynomial

section EllipticCurve

open NNReal

variable {Γ : Type*}

abbrev k := ZMod 2

abbrev x := Polynomial.X (R := k)
abbrev y := Polynomial.X (R := k[X])

abbrev α := AdjoinRoot.root (y ^ 2 + y + Polynomial.C (x ^ 3 + x + 1))
abbrev A := AdjoinRoot (y ^ 2 + y + Polynomial.C (x ^ 3 + x + 1))
abbrev f := y ^ 2 + y + Polynomial.C (x ^ 3 + x + 1)

lemma degree_f_eq_two : f.degree = 2 := by
  simp only [f, y]
  compute_degree <;> simp

lemma C0_irred : Irreducible (x ^ 3 + x + 1) := by
  have : Fintype k := Fintype.ofFinite k
  have : 1 + x.coeff 3 ≠ 0 := by simp [coeff_X]
  have h3 : (x ^ 3 + x + 1).natDegree = 3 := by compute_degree!
  rw [irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega)]
  rw [roots_eq_zero_iff_isRoot_eq_bot]
  · ext c
    simp only [IsRoot.def, Polynomial.eval_add, eval_pow, Polynomial.eval_X, Polynomial.eval_one,
      Pi.bot_apply, «Prop».bot_eq_false, iff_false]
    have hc (c : ZMod 2) : c = 0 ∨ c = 1 := by
      sorry
    sorry
  · sorry

lemma f_irred : Irreducible (f) := by
  rw [irreducible_of_monic]
  · intro f' g hf hg
    contrapose!
    intro h1 h
    obtain ⟨a, rfl⟩ : ∃ a, f' = y - .C a := sorry
    obtain ⟨b, rfl⟩ : ∃ b, g = y - .C b := sorry
    ring_nf at h
    have hadd : a + b = 0 := sorry
    have hmul : a * b = x ^ 3 + x + 1 := sorry
    have := C0_irred
    sorry
  · sorry
  · sorry


abbrev F := FractionRing A

instance : IsDomain A := AdjoinRoot.isDomain_of_prime (irreducible_iff_prime.mp f_irred)

instance : Algebra k[X] A := inferInstance

instance : Algebra A F := inferInstance

instance : Algebra k[X] F := inferInstance

instance : IsScalarTower k[X] A F := inferInstance

instance : FaithfulSMul k[X] F where
  eq_of_smul_eq_smul {p q} h := by
    simp only [Algebra.smul_def, mul_eq_mul_right_iff] at h
    specialize h 1
    simp only [IsScalarTower.algebraMap_apply k[X] A F, AdjoinRoot.algebraMap_eq,
      algebraMap.coe_inj, one_ne_zero, or_false] at h
    have hf : Function.Injective (AdjoinRoot.of f) :=
      AdjoinRoot.of.injective_of_degree_ne_zero (by simp [degree_f_eq_two])
    exact hf.eq_iff.mp h

instance : Algebra k⟮X⟯ F := inferInstance

abbrev x' := algebraMap k[X] F Polynomial.X
abbrev y' := algebraMap A F α

lemma eq : y' ^ 2 = y' + x' ^ 3 + x' + 1 := sorry

lemma monic_f : f.Monic := by
  simp only [f, y, map_add, map_pow, map_one]
  monicity <;>
  grind

open AdjoinRoot Module

def powerBasis_A : PowerBasis k[X] A := powerBasis' monic_f

theorem powerBasis_A_gen : (powerBasis' monic_f).gen = root f := by simp

theorem powerBasis_A_dim : (powerBasis' monic_f).dim = 2 := by
  simp_all only [powerBasis'_dim, natDegree_add_C, y]
  compute_degree
  exact one_ne_zero

def basis_F : Basis (Fin 2) k⟮X⟯ F := by
  apply Basis.mk (v := ![1, y'])
  · rw [LinearIndependent.pair_iff]
    intro s t h
    rw [← RatFunc.num_div_denom s, ← RatFunc.num_div_denom t, y'] at h
    sorry
  · intro f _
    obtain ⟨n, d, rfl⟩ := IsLocalization.exists_mk'_eq (nonZeroDivisors A) f
    simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Matrix.range_cons, Matrix.range_empty,
      Set.union_empty, Set.union_singleton, IsFractionRing.mk'_eq_div, y']
    sorry

def powerBasis_F : PowerBasis k⟮X⟯ F where
  gen   := y'
  dim   := 2
  basis := basis_F
  basis_eq_pow i := by fin_cases i <;> simp [basis_F]

instance : Algebra.IsQuadraticExtension k⟮X⟯ F where
  exists_basis    := Free.exists_basis k⟮X⟯ F
  finrank_eq_two' := by
    have := Finite.of_basis powerBasis_F.basis
    simp only [finrank_eq_card_basis powerBasis_F.basis, Fintype.card_fin]
    rfl

instance : Normal k⟮X⟯ F := inferInstance

instance : FunctionField k F where
  fg_top := finite_def.mp (Finite.of_basis powerBasis_F.basis)

abbrev v : Valuation F ℝ≥0 := sorry

example : IsCoeffRing k v A where
  reg a w hw := by
    have hv : 1 < v ((algebraMap A F) a) := sorry
    rw [← ValuationSubring.valuation_le_one_iff]
    sorry
  univ B _ _ hB := by sorry

end EllipticCurve
