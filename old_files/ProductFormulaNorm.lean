/-
Copyright (c) 2026 María Inés de Frutos-Fernández, Xavier Généreux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: María Inés de Frutos-Fernández, Xavier Généreux
-/
import DrinfeldModules.ForMathlib.Algebra.BigOperators.Finprod
import DrinfeldModules.ForMathlib.Data.NNReal.Basic
import DrinfeldModules.ForMathlib.NumberTheory.FunctionField.ProductFormula

/-!
# The Product Formula for function fields

In this file we prove the product formula for function fields: for any non-zero element `x` of a
function field `K`, we have `∏ |x|ᵥ = 1` where the product runs over the equivalence classes of
discrete valuations on `K`.

The `|⬝|ᵥ` are normalized so that for a non-zero `x`, `|x|ᵥ` is equal to the norm of the
corresponding maximal ideal of the valuation subring of `v` raised to the power of the
`v`-adic valuation of `x`.

## Main Results

* `FunctionField.prod_norm_eq_one`: for any non-zero element `x` of a function field `K`, we have
  `∏ |x|ᵥ = 1`, where the product runs over the equivalence classes of discrete valuations on `K`.

## Tags

function field, places, product formula
-/

noncomputable section

section ProductFormula

open Algebra IntermediateField NNReal Valuation WithZero

variable {k : Type*} [Field k] {F : Type*} [Field F] [Algebra k F] [Algebra (RatFunc k) F]
  [FunctionField k F] [IsScalarTower k (RatFunc k) F] {x : F}

-- TODO: use `log` in `WithZeroMulInt.toNNReal` in Mathlib.
theorem rankOne_hom_normalized_restrict_eq_absNorm_pow (hx : x ≠ 0) (w : Place k F) :
    ((IsRankOneDiscrete.rankOne w.valuation.normalized (one_lt_absNorm_nnreal k w)).hom)
      (w.valuation.normalized.restrict x) =
      ((absNorm k : ℝ≥0) ^ w.degree) ^ (w.valuation.normalized x).log := by
  rw [IsRankOneDiscrete.rankOne_hom_eq]
  simp only [WithZeroMulInt.toNNReal, MonoidWithZeroHom.coe_comp, MonoidWithZeroHom.coe_mk,
    ZeroHom.coe_mk, MonoidWithZeroHom.coe_ofClass, Function.comp_apply]
  rw [dif_neg (by simpa using hx)]
  congr
  rw [← exp_inj, exp_log (by simpa using hx)]
  simp only [exp, ofAdd_toAdd, coe_unzero]
  rw [IsRankOneDiscrete.valueGroup₀_equiv_withZeroMulInt_restrict_apply_of_surjective
    (normalized_surjective w.valuation)]

variable [h : ∀ x : F, Module.Finite k[x] (integralClosure k[x] F)]

section norm

private theorem FunctionField.prod_norm_eq_one_aux (n : ℝ≥0) (hn : 0 < n) (hx : x ≠ 0) :
    ∏ᶠ (w : Place k F), (n ^ w.degree) ^ (w.valuation.normalized x).log = 1 := by
  classical
  have : ∏ᶠ (w : Place k F), n ^ (w.degree • (w.valuation.normalized x).log) =
      n ^ ∑ᶠ (w : Place k F), (w.degree • (w.valuation.normalized x).log) := by
    rw [finprod_zpow_eq_zpow_finsum₀ _  hn]
  have h0 := FunctionField.sum_normalized_additive_valuation_eq_zero k x hx
  rw [FunctionField.sum_normalized_additive_valuation_eq_zero k x hx, zpow_zero] at this
  convert this using 3
  simp [zpow_mul]

-- TODO: use `log` in `WithZeroMulInt.toNNReal` in Mathlib.
theorem FunctionField.prod_norm_eq_one (hx : x ≠ 0) : (∏ᶠ w : Place k F, w.norm x) = 1 := by
  have h := FunctionField.prod_normalized_valuation_eq_one k hx
  have hx0 (w : Place k F) : w.valuation.normalized x ≠ 0 := by simp [hx]
  simp only [Place.degree] at h
  let (w : Place k F) := w.rankOne
  simp only [Place.norm, norm_def, ← NNReal.coe_one]
  rw [NNReal.coe_finprod, NNReal.coe_inj]
  calc
    _ = ∏ᶠ (w : Place k F), ((IsRankOneDiscrete.rankOne w.valuation.normalized
          (one_lt_absNorm_nnreal k w)).hom.comp
            w.valuation.normalizedOrderMonoidIso.toMonoidWithZeroHom)
          (w.valuation.restrict x) :=
      finprod_congr (fun _ ↦  by rw [IsRankOneDiscrete.rankOne_hom_eq_normalized])
    _ = ∏ᶠ (w : Place k F), ((IsRankOneDiscrete.rankOne w.valuation.normalized
        (one_lt_absNorm_nnreal k w)).hom) (w.valuation.normalized.restrict x) := by simp
    _ = (∏ᶠ (w : Place k F), (↑(absNorm k) ^ w.degree) ^ log (w.valuation.normalized x)) :=
      finprod_congr (fun w ↦ rankOne_hom_normalized_restrict_eq_absNorm_pow hx w)
    _ = 1 := by
      simp only [absNorm, Nat.cast_ite, Nat.cast_ofNat, ite_pow]
      split_ifs
      · exact prod_norm_eq_one_aux (Nat.card k) (by simp [Nat.card_pos]) hx
      · exact prod_norm_eq_one_aux 6 (by norm_num) hx

end norm

end ProductFormula
