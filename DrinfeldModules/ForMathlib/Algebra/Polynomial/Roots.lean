/-
Copyright (c) 2026 María Inés de Frutos-Fernández, Xavier Généreux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: María Inés de Frutos-Fernández, Xavier Généreux
-/
import Mathlib.Algebra.Polynomial.Roots

/-! # Roots of univariate polynomials -/

namespace Polynomial

theorem rootSet_algebraMap {R S : Type*} (R' : Type*) [CommRing R] [CommRing R'] [CommRing S]
    [IsDomain S] [Algebra R S] [Algebra R' S] [Algebra R R'] [FaithfulSMul R R']
    [IsScalarTower R R' S] {p : R[X]} :
    p.rootSet S = (p.map (algebraMap R R')).rootSet S := by
  by_cases hp : p = 0
  · aesop
  · have hfp : p.map (algebraMap R R') ≠ 0 := by
      simp [Polynomial.map_eq_zero_iff (FaithfulSMul.algebraMap_injective R R') (p := p), hp]
    aesop (add norm Polynomial.mem_rootSet_of_ne)

end Polynomial
