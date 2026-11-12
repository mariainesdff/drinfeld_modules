/-
Copyright (c) 2026 María Inés de Frutos-Fernández, Xavier Généreux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: María Inés de Frutos-Fernández, Xavier Généreux
-/
import DrinfeldModules.ForMathlib.Algebra.Order.GroupWithZero.Canonical
import DrinfeldModules.ForMathlib.NumberTheory.FunctionField.Divisor
import DrinfeldModules.ForMathlib.NumberTheory.FunctionField.ProductFormula

/-!
# Riemann–Roch spaces

The space `L(D)` of a divisor `D` on a function field `F/k`.

## Main definitions

* `FunctionField.Divisor.LSpace D`: the `k`-subspace of `F` of elements whose pole orders are
  bounded by `D`.

## Main results

* `FunctionField.Divisor.finrank_LSpace_add_toDivisor_le`: `dim L(D + P) ≤ dim L(D) + deg P`
  (Rosen, Exercise 5.17).
* `FunctionField.Divisor.finrank_LSpace_le_of_le`: the iterated form,
  `dim L(C) ≤ dim L(D) + deg C - deg D` for `D ≤ C`.
* `FunctionField.Divisor.LSpace_neg_toDivisor_eq_bot`: `L(-P) = 0`, by the product formula.
* `Place.instNonempty`: a function field has a place.
* `FunctionField.Divisor.finiteDimensional_LSpace`: `L(D)` is finite-dimensional for every `D`.
-/

noncomputable section

open IsLocalRing Valuation WithZero

namespace FunctionField.Divisor

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- The Riemann–Roch space `L(D)`: elements of `F` with pole orders bounded by `D`. -/
def LSpace (D : Divisor k F) : Submodule k F where
  carrier := {y : F | ∀ w : Place k F, w.valuation.normalized y ≤ exp (D w)}
  add_mem' ha hb w := map_add_le _ (ha w) (hb w)
  zero_mem' w := by simp
  smul_mem' c y hy w := by simp_all [Algebra.smul_def, mul_le_of_le_one_of_le]

variable {D C : Divisor k F} {y : F}

lemma mem_LSpace_iff :
    y ∈ LSpace D ↔ ∀ w : Place k F, w.valuation.normalized y ≤ exp (D w) :=
  Iff.rfl

lemma LSpace_mono (h : D ≤ C) : LSpace D ≤ LSpace C := fun _ hy w ↦
  (hy w).trans (exp_le_exp.mpr (h w))

lemma LSpace_le_add_toDivisor (P : Place k F) : LSpace D ≤ LSpace (D + P.toDivisor) :=
  LSpace_mono (by simp)

lemma mem_LSpace_zero_iff :
    y ∈ LSpace (0 : Divisor k F) ↔ ∀ w : Place k F, y ∈ w.toValuationSubring := by
  simp [mem_LSpace_iff, ValuationSubring.valuation_le_one_iff]

lemma one_mem_LSpace_zero : (1 : F) ∈ LSpace (0 : Divisor k F) := fun w ↦ by simp

lemma mul_mem_LSpace {z : F} (hy : y ∈ LSpace D) (hz : z ∈ LSpace C) :
    y * z ∈ LSpace (D + C) := fun w ↦ by simpa [exp_add] using mul_le_mul' (hy w) (hz w)

lemma pow_mem_LSpace_nsmul (hy : y ∈ LSpace D) (j : ℕ) : y ^ j ∈ LSpace (j • D) := by
  induction j with
  | zero => simpa using one_mem_LSpace_zero
  | succ j ih => simpa [pow_succ, succ_nsmul] using mul_mem_LSpace ih hy

section Step

variable {P : Place k F} {f : F}

variable (hf : P.valuation.normalized f = exp (D P + 1))

include hf in
lemma div_mem_valuationSubring_of_mem (hy : y ∈ LSpace (D + P.toDivisor)) :
    y / f ∈ P.toValuationSubring := by
  rw [← P.valuation_le_one_iff, ← normalized_le_one_iff]
  simpa [hf, div_le_one₀] using hy P

/-- Division by an element `f` of exact pole order `D P + 1` at `P`, as a linear map from
`L(D + P)` into the valuation ring at `P`. -/
def stepDiv : LSpace (D + P.toDivisor) →ₗ[k] P.toValuationSubring where
  toFun y := ⟨(y : F) / f, div_mem_valuationSubring_of_mem hf y.2⟩
  map_add' y z := Subtype.ext (add_div _ _ f)
  map_smul' c y := Subtype.ext <| by simp [smul_div_assoc]

/-- The step map `L(D + P) → κ(P)`, `y ↦ (y/f mod 𝔪_P)`, with kernel `L(D)`
(see `stepResidue_ker`). -/
def stepResidue : LSpace (D + P.toDivisor) →ₗ[k] ResidueField P.toValuationSubring :=
  (IsScalarTower.toAlgHom k P.toValuationSubring _).toLinearMap ∘ₗ stepDiv hf

lemma stepResidue_apply (y : LSpace (D + P.toDivisor)) :
    stepResidue hf y = residue P.toValuationSubring
      ⟨(y : F) / f, div_mem_valuationSubring_of_mem hf y.2⟩ :=
  rfl

lemma stepResidue_ker :
    (stepResidue hf).ker = (LSpace D).comap (LSpace (D + P.toDivisor)).subtype := by
  ext y
  rw [LinearMap.mem_ker, stepResidue_apply, Submodule.mem_comap, Submodule.coe_subtype,
    residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff, ← normalized_lt_one_iff,
    map_div₀, hf, div_lt_one₀ exp_pos, lt_exp_add_one_iff]
  refine ⟨fun hP w ↦ ?_, fun hy ↦ hy P⟩
  obtain rfl | hw := eq_or_ne w P
  exacts [hP, by simpa [add_toDivisor_apply_of_ne hw] using y.2 w]

end Step

section Finrank

open Module

variable [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F] [FunctionField k F]
variable {P : Place k F}

local instance : FiniteDimensional k (ResidueField P.toValuationSubring) :=
  residueField_finite _

theorem finiteDimensional_LSpace_add_toDivisor [FiniteDimensional k (LSpace D)] :
    FiniteDimensional k (LSpace (D + P.toDivisor)) := by
  obtain ⟨f, hf⟩ := P.valuation.normalized_surjective (exp (D P + 1))
  have : FiniteDimensional k (stepResidue hf).ker := by
    rw [stepResidue_ker hf]
    exact (Submodule.comapSubtypeEquivOfLe (LSpace_le_add_toDivisor P)).symm.finiteDimensional
  have := (stepResidue hf).quotKerEquivRange.symm.finiteDimensional
  exact Module.Finite.of_submodule_quotient (stepResidue hf).ker

/-- Rosen, Exercise 5.17. -/
theorem finrank_LSpace_add_toDivisor_le :
    finrank k (LSpace (D + P.toDivisor)) ≤ finrank k (LSpace D) + P.degree := by
  by_cases hfd : Module.Finite k (LSpace (D + P.toDivisor))
  · obtain ⟨f, hf⟩ := P.valuation.normalized_surjective (exp (D P + 1))
    rw [← (stepResidue hf).finrank_range_add_finrank_ker, add_comm]
    gcongr
    · rw [stepResidue_ker hf]
      exact (Submodule.comapSubtypeEquivOfLe (LSpace_le_add_toDivisor P)).finrank_eq.le
    · exact Submodule.finrank_le _
  · simp [finrank_of_not_finite hfd]

theorem finiteDimensional_LSpace_of_le (h : D ≤ C) [FiniteDimensional k (LSpace D)] :
    FiniteDimensional k (LSpace C) := by
  obtain ⟨E, hE, rfl⟩ := le_iff_exists_nonneg_add.mp h
  clear h
  induction E, hE using induction_effective with
  | zero => rwa [add_zero]
  | add_single E w hE ih => exact add_assoc D E _ ▸ finiteDimensional_LSpace_add_toDivisor

/-- Rosen, Exercise 5.17, iterated. -/
theorem finrank_LSpace_le_of_le (h : D ≤ C) :
    (finrank k (LSpace C) : ℤ) ≤ finrank k (LSpace D) + (C.degree - D.degree) := by
  obtain ⟨E, hE, rfl⟩ := le_iff_exists_nonneg_add.mp h
  clear h
  rw [degree_add, add_sub_cancel_left]
  induction E, hE using induction_effective with
  | zero => rw [add_zero, degree_zero, add_zero]
  | add_single E w hE ih =>
    have := finrank_LSpace_add_toDivisor_le (D := D + E) (P := w)
    rw [← add_assoc, degree_add, degree_toDivisor]
    omega

end Finrank

section FiniteDimensional

open _root_.Algebra IntermediateField Module

variable [Algebra (RatFunc k) F] [FunctionField k F] [IsScalarTower k (RatFunc k) F]
variable [∀ x : F, Module.Finite k[x] (integralClosure k[x] F)]

/-- `L(-P) = 0`, by the product formula. -/
theorem LSpace_neg_toDivisor_eq_bot (P : Place k F) : LSpace (-P.toDivisor) = ⊥ := by
  refine (Submodule.eq_bot_iff _).mpr fun y hy ↦ by_contra fun hy0 ↦ ?_
  -- `y` has a zero at `P`, so it is transcendental over `k`
  have hylt : P.valuation y < 1 := by simpa using (hy P).trans_lt (show _ < 1 by simp)
  have : Fact (Transcendental k y) := ⟨P.valuation.transcendental_of_ne_one k y hy0 hylt.ne⟩
  -- but `y` has no poles, contradicting the pole side of the product formula
  have hpoles : Place.poles k y = ∅ := by
    ext w
    simpa [ValuationSubring.valuation_le_one_iff] using
      mem_LSpace_zero_iff.mp (LSpace_mono (by simp) hy) w
  exact finrank_pos.ne' (by simpa [hpoles] using (Place.prod_poles_eq k y).symm)

/-- A function field has a place: the image of `X` is transcendental, so it has a pole. -/
instance _root_.Place.instNonempty : Nonempty (Place k F) := by
  have : Fact (Transcendental k (algebraMap (RatFunc k) F RatFunc.X)) :=
    ⟨(transcendental_algebraMap_iff (algebraMap (RatFunc k) F).injective).mpr
      RatFunc.transcendental_X⟩
  by_contra h
  have hpoles : Place.poles k (algebraMap (RatFunc k) F RatFunc.X) = ∅ :=
    Finset.eq_empty_of_forall_notMem fun w _ ↦ h ⟨w⟩
  exact finrank_pos.ne' (by simpa [hpoles] using
    (Place.prod_poles_eq k (algebraMap (RatFunc k) F RatFunc.X)).symm)

/-- `L(D)` is finite-dimensional for every divisor `D`: it lies in `L(D ⊔ 0)`, which is reached
from `L(-P) = 0` by finitely many steps of Exercise 5.17. -/
instance finiteDimensional_LSpace (D : Divisor k F) : FiniteDimensional k (LSpace D) := by
  obtain ⟨P⟩ := (inferInstance : Nonempty (Place k F))
  have : FiniteDimensional k (LSpace (-P.toDivisor)) := by
    rw [LSpace_neg_toDivisor_eq_bot P]
    infer_instance
  have : FiniteDimensional k (LSpace (D ⊔ 0)) :=
    finiteDimensional_LSpace_of_le (D := -P.toDivisor)
      ((neg_nonpos.mpr P.toDivisor_nonneg).trans le_sup_right)
  exact Submodule.finiteDimensional_of_le (LSpace_mono (le_sup_left : D ≤ D ⊔ 0))

end FiniteDimensional

end FunctionField.Divisor
