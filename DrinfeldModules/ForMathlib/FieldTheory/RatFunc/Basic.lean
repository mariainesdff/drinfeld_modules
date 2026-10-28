/-
Copyright (c) 2026 María Inés de Frutos-Fernández, Xavier Généreux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: María Inés de Frutos-Fernández, Xavier Généreux
-/
import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-! # Lemmas about rational functions

Numerators and denominators, `RatFunc.mapAlg` (the analogue of `Polynomial.mapAlg`), and
nonvanishing of `X ± C c`.
-/

open Polynomial nonZeroDivisors

namespace RatFunc

variable {K : Type*} [Field K] {x y : RatFunc K}

theorem mul_denom_eq_one (hx : x.denom = 1) (hy : y.denom = 1) :
    (x * y).denom = 1 := by
  apply Polynomial.Monic.eq_one_of_isUnit (monic_denom _) (isUnit_of_dvd_one _)
  convert denom_mul_dvd x y
  simp [hx, hy]

theorem mul_num_of_denom_eq_one (hx : x.denom = 1) (hy : y.denom = 1) :
    (x * y).num = x.num * y.num := by
  simpa [mul_one, hx, hy, mul_denom_eq_one hx hy] using num_denom_mul x y

theorem add_denom_eq_one (hx : x.denom = 1) (hy : y.denom = 1) :
    (x + y).denom = 1 := by
  apply Polynomial.Monic.eq_one_of_isUnit (monic_denom _) (isUnit_of_dvd_one _)
  convert denom_add_dvd x y
  simp [hx, hy]

theorem add_num_of_denom_eq_one (hx : x.denom = 1) (hy : y.denom = 1) :
    (x + y).num = x.num + y.num := by
  simpa [mul_one, hx, hy, add_denom_eq_one hx hy] using num_denom_add x y

section mapAlg

variable (k : Type*) [Field k] (F : Type*) [CommRing F] [IsDomain F] [Algebra k F]

lemma nonZeroDivisors_le_comap_mapAlg : k[X]⁰ ≤ F[X]⁰.comap (mapAlg k F) :=
  nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ fun p q h ↦
    Polynomial.map_injective (algebraMap k F) (algebraMap k F).injective
      (by simpa [mapAlg_eq_map] using h)

/-- Given an `[Algebra k F]` we get a map `k(X) →ₐ[k] F(X)`. See also `Polynomial.mapAlg`. -/
noncomputable def mapAlg : k⟮X⟯ →ₐ[k] F⟮X⟯ :=
  mapAlgHom (Polynomial.mapAlg k F) (nonZeroDivisors_le_comap_mapAlg k F)

lemma mapAlg_eq_map (x : k⟮X⟯) :
    mapAlg k F x = map (Polynomial.mapAlg k F) (nonZeroDivisors_le_comap_mapAlg k F) x :=
  rfl

@[simp] lemma mapAlg_algebraMap (g : k[X]) :
    mapAlg k F (algebraMap k[X] k⟮X⟯ g) = algebraMap F[X] F⟮X⟯ (g.map (algebraMap k F)) := by
  simpa [mapAlg_eq_map, Polynomial.mapAlg_eq_map] using
    map_apply_div (Polynomial.mapAlg k F) (nonZeroDivisors_le_comap_mapAlg k F) g 1

@[simp] lemma mapAlg_X : mapAlg k F X = X := by
  rw [← algebraMap_X, mapAlg_algebraMap, map_X, algebraMap_X]

@[simp] lemma mapAlg_C (c : k) : mapAlg k F (C c) = C (algebraMap k F c) := by
  rw [← algebraMap_C, mapAlg_algebraMap, map_C, algebraMap_C]

variable {F}

lemma X_sub_C_ne_zero (c : F) : (X : RatFunc F) - C c ≠ 0 := by
  simpa using algebraMap_ne_zero (Polynomial.X_sub_C_ne_zero c)

lemma X_add_C_ne_zero (c : F) : (X : RatFunc F) + C c ≠ 0 := by
  simpa using algebraMap_ne_zero (Polynomial.X_add_C_ne_zero c)

end mapAlg

end RatFunc
