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

theorem denom_mul_eq_one (hx : x.denom = 1) (hy : y.denom = 1) :
    (x * y).denom = 1 := by
  apply Polynomial.Monic.eq_one_of_isUnit (monic_denom _) (isUnit_of_dvd_one _)
  convert denom_mul_dvd x y
  simp [hx, hy]

theorem num_mul_of_denom_eq_one (hx : x.denom = 1) (hy : y.denom = 1) :
    (x * y).num = x.num * y.num := by
  simpa [mul_one, hx, hy, denom_mul_eq_one hx hy] using num_denom_mul x y

theorem denom_add_eq_one (hx : x.denom = 1) (hy : y.denom = 1) :
    (x + y).denom = 1 := by
  apply Polynomial.Monic.eq_one_of_isUnit (monic_denom _) (isUnit_of_dvd_one _)
  convert denom_add_dvd x y
  simp [hx, hy]

theorem num_add_of_denom_eq_one (hx : x.denom = 1) (hy : y.denom = 1) :
    (x + y).num = x.num + y.num := by
  simpa [mul_one, hx, hy, denom_add_eq_one hx hy] using num_denom_add x y

theorem denom_eq_one_iff : x.denom = 1 ↔ x = x.num := by
  nth_rw 2 [← x.num_div_denom]
  refine ⟨fun hx ↦ by simp [hx], fun hx ↦ ?_⟩
  by_cases hx0 : x = 0
  · simp [hx0]
  · nth_rw 1 [coePolynomial_eq_algebraMap, div_eq_iff (by simp [x.denom_ne_zero]),
      eq_comm, mul_eq_left₀ (by simp [hx0])] at hx
    rwa [← (algebraMap_injective K).eq_iff, map_one]

open scoped Classical in
theorem denom_pow {n : ℕ} : (x ^ n).denom = x.denom ^ n := by
  obtain ⟨c, _, hc⟩ := Polynomial.isUnit_iff.mp
    ((gcd_isUnit_iff (x.num ^ n) (x.denom ^ n)).mpr (isCoprime_num_denom x).pow)
  nth_rw 1 [← x.num_div_denom, div_pow, ← map_pow, ← map_pow,
    denom_div _ (pow_ne_zero _ (denom_ne_zero _))]
  simp only [← hc, div_C, leadingCoeff_monic_mul ((monic_denom _).pow n), leadingCoeff_C, inv_inv]
  rw [mul_comm, mul_assoc, ← map_mul, inv_mul_cancel₀ (by aesop)]
  simp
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
