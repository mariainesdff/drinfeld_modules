/-
Copyright (c) 2026 María Inés de Frutos-Fernández, Xavier Généreux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: María Inés de Frutos-Fernández, Xavier Généreux
-/
import DrinfeldModules.ForMathlib.Algebra.GroupWithZero.WithZero
import DrinfeldModules.ForMathlib.FieldTheory.IntermediateField.Adjoin.Defs
import DrinfeldModules.ForMathlib.NumberTheory.FunctionField.Rosen.PrimeDegreeFinite
import DrinfeldModules.ForMathlib.RingTheory.Adjoin.Polynomial.Transcendental
import DrinfeldModules.ForMathlib.RingTheory.DedekindDomain.ComapMaximalIdeal
import DrinfeldModules.ForMathlib.RingTheory.Valuation.Discrete.Normalized
import DrinfeldModules.FromFLT.DedekindDomain.IntegralClosure
import DrinfeldModules.ForMathlib.NumberTheory.FunctionField.ProductFormula
import Mathlib.NumberTheory.RamificationInertia.Basic
/-!
# The Product Formula for function fields

In this file we prove the Product Formula for function fields: for any non-zero element `x` of a
function field `K`, we have `∏ |x|ᵥ=1` where the product runs over the equivalence classes of
discrete valuations on `K`.

The `|⬝|ᵥ` are normalized so that for a non-zero `x`, `|x|ᵥ` is equal to the norm of the
corresponding maximal ideal of the valuation subring of `v` raised to the power of the
`v`-adic valuation of `x`.

## Main Results

* `FunctionField.prod_abs_eq_one`: for any non-zero element `x` of a function field `K`, we have
  `∏ |x|ᵥ=1`, where the product runs over the equivalence classes of discrete valuations on `K`.

## Tags
function field, places, product formula
-/

noncomputable section

section Place

variable (k : Type*) [Field k] {F : Type*} [Field F] [Algebra k F] [Algebra (RatFunc k) F]
  [IsScalarTower k (RatFunc k) F] [FunctionField k F] (x : F)

open NNReal Valuation

open Classical in
def absNorm : ℕ := if Finite k then Nat.card k else 6

variable (S : Place k F)

/-- The norm of a maximal ideal is `> 1` -/
lemma one_lt_absNorm :
    1 < (absNorm k) ^ (Place.degree S) :=
  Nat.one_lt_pow S.degree_pos.ne' (by aesop (add norm [absNorm, Finite.one_lt_card]))

/-- The norm of a maximal ideal as an element of `ℝ≥0` is `> 1` -/
lemma one_lt_absNorm_nnreal :
    1 < ((absNorm k) ^ (Place.degree S) : ℝ≥0) := mod_cast one_lt_absNorm k S

variable {k}

--TODO: open Place namespace, add `w` as variable
@[implicit_reducible]
def Place.rankOne (w : Place k F) : RankOne w.valuation :=
  IsRankOneDiscrete.rankOne w.valuation (one_lt_absNorm_nnreal k w)

abbrev Place.norm (w : Place k F) : F → ℝ :=
  let := w.rankOne
  w.valuation.norm

end Place

section ProductFormula

open IntermediateField Algebra

variable (k : Type*) [Field k] {F : Type*} [Field F] [Algebra k F] [Algebra (RatFunc k) F]
  [FunctionField k F] [IsScalarTower k (RatFunc k) F] {x : F} [ht : Fact (Transcendental k x)]
  [h : ∀ x : F, Module.Finite k[x] (integralClosure k[x] F)]

section norm

open IntermediateField NNReal Valuation

-- TODO: move
lemma NNReal.coe_finprod {α : Type*} (f : α → ℝ≥0) : ∏ᶠ a, (f a : ℝ) = ∏ᶠ a, f a := by
  classical
  rw [finprod_def, finprod_def]
  have : Function.HasFiniteMulSupport f ↔ Function.HasFiniteMulSupport (fun a ↦ (f a : ℝ)) := by
    have : f.mulSupport = (fun a ↦ (f a : ℝ)).mulSupport := by ext; simp
    simp [Function.HasFiniteMulSupport, this]
  simp_rw [this]
  split_ifs with h
  · simp only [NNReal.coe_prod]
    congr 1; ext; simp
  · simp

-- TODO: move

theorem Finset.prod_zpow_eq_zpow_sum {ι G : Type*} [CommGroup G] (s : Finset ι) (f : ι → ℤ)
    (g : G) : ∏ i ∈ s, g ^ f i = g ^ ∑ i ∈ s, f i := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi h =>
    simp [h, zpow_add]

-- TODO: move
theorem Finset.prod_zpow_eq_zpow_sum₀ {ι G : Type*} [CommGroupWithZero G] (s : Finset ι) (f : ι → ℤ)
    {g : G} (hg : g ≠ 0) : ∏ i ∈ s, g ^ f i = g ^ ∑ i ∈ s, f i := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi h =>
    simp [h, zpow_add₀ hg]

-- TODO: move
theorem finprod_zpow_eq_zpow_finsum₀ {ι G₀ : Type*} (f : ι → ℤ) [CommGroupWithZero G₀]
    [LinearOrder G₀] [PosMulStrictMono G₀] [ZeroLEOneClass G₀] {g : G₀} (hg : 0 < g) :
    ∏ᶠ (i : ι), g ^ (f i) = g ^ ∑ᶠ (i : ι), f i := by
  classical
  by_cases hg1 : g = 1
  · simp [hg1]
  rw [finprod_def, finsum_def]
  have hsupp : f.support = (fun a ↦ g ^ (f a)).mulSupport := by
    ext x;
    simp  [zpow_eq_one_iff_right₀ hg.le hg1]
  have : Function.HasFiniteSupport f ↔ Function.HasFiniteMulSupport (fun i ↦ g ^ (f i)) := by
    simp [Function.HasFiniteMulSupport, Function.HasFiniteSupport, hsupp]
  simp_rw [this]
  split_ifs with h
  · rw [Finset.prod_zpow_eq_zpow_sum₀ _ _ hg.ne']
    congr; ext; simp [hsupp]
  · simp

theorem aux (n : ℝ≥0) (hn : 0 < n) (hx : x ≠ 0) :
    ∏ᶠ (w : Place k F), (n ^ w.degree) ^ ((w.valuation).normalized x).log = 1 := by
  classical
  have : ∏ᶠ (w : Place k F), n ^ (w.degree • ((w.valuation).normalized x).log) =
      n ^ ∑ᶠ (w : Place k F), (w.degree • ((w.valuation).normalized x).log) := by
    rw [finprod_zpow_eq_zpow_finsum₀ _  hn]
  have h0 := FunctionField.sum_normalized_additive_valuation_eq_zero k x hx
  rw [FunctionField.sum_normalized_additive_valuation_eq_zero k x hx, zpow_zero] at this
  convert this using 3
  simp [zpow_mul]

omit ht h in
theorem aux2 (hx : x ≠ 0)
    [∀ (w : Place k F), w.valuation.normalized.IsRankOneDiscrete] :
    ∏ᶠ (w : Place k F), ((IsRankOneDiscrete.rankOne (w.valuation).normalized
        (one_lt_absNorm_nnreal k w)).hom)
      (w.valuation.normalized.restrict x) =
      ∏ᶠ (w : Place k F), ((absNorm k : ℝ≥0) ^ w.degree) ^
      (w.valuation.normalized x).log := by
  apply finprod_congr
  intro w
  rw [IsRankOneDiscrete.rankOne_hom_eq]
  simp only [WithZeroMulInt.toNNReal, MonoidWithZeroHom.coe_comp, MonoidWithZeroHom.coe_mk,
    ZeroHom.coe_mk, MonoidWithZeroHom.coe_ofClass, Function.comp_apply]
  rw [dif_neg (by simpa using hx)]
  congr
  rw [← WithZero.exp_inj]
  rw [WithZero.exp_log (by simpa using hx)]
  simp only [WithZero.exp, ofAdd_toAdd, WithZero.coe_unzero]
  rw [IsRankOneDiscrete.valueGroup₀_equiv_withZeroMulInt_restrict_apply_of_surjective
    (normalized_surjective w.valuation)]

-- set_option backward.isDefEq.respectTransparency false in
-- TODO: use `log` in `WithZeroMulInt.toNNReal` in Mathlib.
theorem FunctionField.prod_norm_eq_one (hx : x ≠ 0) : (∏ᶠ w : Place k F, w.norm x) = 1 := by
  have h := FunctionField.prod_normalized_valuation_eq_one k x
  have hx0 (w : Place k F) : (w.valuation).normalized x ≠ 0 := by simp [hx]
  simp only [Place.degree] at h
  let (w : Place k F) := w.rankOne
  simp only [Place.norm, norm_def, ← NNReal.coe_one]
  rw [NNReal.coe_finprod, coe_inj]
  calc
    _ = ∏ᶠ (w : Place k F), ((IsRankOneDiscrete.rankOne (w.valuation).normalized
        (one_lt_absNorm_nnreal k w)).hom.comp
          (w.valuation).normalizedOrderMonoidIso.toMonoidWithZeroHom)
          ((w.valuation).restrict x) := by
      apply finprod_congr (fun _ ↦  by rw [IsRankOneDiscrete.rankOne_hom_eq_normalized])
    _ = ∏ᶠ (w : Place k F), ((IsRankOneDiscrete.rankOne (w.valuation).normalized
        (one_lt_absNorm_nnreal k w)).hom) ((w.valuation).normalized.restrict x) := by simp
    _ = (∏ᶠ (w : Place k F), (↑(absNorm k) ^ w.degree) ^
        WithZero.log ((w.valuation).normalized x)) := by
      exact aux2 _ hx
    _ = 1 := by
      simp only [absNorm, Nat.cast_ite, Nat.cast_ofNat, ite_pow]
      split_ifs
      · exact aux k (Nat.card k) (by simp [Nat.card_pos]) hx
      · exact aux k 6 (by norm_num) hx

end norm

end ProductFormula
