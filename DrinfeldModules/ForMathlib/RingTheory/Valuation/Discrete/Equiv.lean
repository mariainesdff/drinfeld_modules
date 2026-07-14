/-
Copyright (c) 2026 María Inés de Frutos-Fernández, Xavier Généreux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: María Inés de Frutos-Fernández, Xavier Généreux
-/
import DrinfeldModules.ForMathlib.Algebra.Order.Group.Cyclic
import DrinfeldModules.ForMathlib.RingTheory.Valuation.Discrete.Basic
import DrinfeldModules.ForMathlib.RingTheory.Valuation.ValuativeRel.Basic

import Mathlib.Algebra.Group.Int.TypeTags
import Mathlib.Analysis.AbsoluteValue.Equivalence
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.RingTheory.Valuation.Discrete.RankOne
import Mathlib.Topology.Algebra.Valued.NormedValued

import Mathlib.RingTheory.Valuation.ExtendToLocalization
import Mathlib.RingTheory.Localization.NumDen
import Mathlib.RingTheory.Valuation.Quotient

/-! # Equivalent discrete valuations. -/

section OldProof

-- Note that this proof only works for `Field K` because the proof uses the `valuationSubring`;
-- however the result holds for general rings.

lemma Valuation.IsEquiv.isUniformizer' {K Γ Γ' : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
    [LinearOrderedCommGroupWithZero Γ'] {v : Valuation K Γ} {w : Valuation K Γ'} (h : v.IsEquiv w)
    [v.IsRankOneDiscrete] [w.IsRankOneDiscrete] {π : K} (hπ : v.IsUniformizer π) :
    w.IsUniformizer π := by
  have h_sub : v.valuationSubring = w.valuationSubring := (isEquiv_iff_valuationSubring _ _).mp h
  have hmem : π ∈ v.valuationSubring := hπ.val_lt_one.le -- with mem_valuationSubring_iff
  let y := (⟨π, by simpa [h_sub] using hmem⟩ : w.valuationSubring)
  change v.IsUniformizer (⟨π, hmem⟩ : v.valuationSubring) at hπ
  have heq := hπ.is_generator
  change w.IsUniformizer y
  apply isUniformizer_of_maximalIdeal_eq_span
  grind
  -- Note this grind is doing a lot here!
  -- It is solving the goal through hEq - which I believe would be quite
  -- hard to do manually!
  -- TODO: Add note about this.
  -- NOTE (MI): The alternative proof below does not rely on HEq (as recommended).

end OldProof

namespace Valuation

open IsRankOneDiscrete MonoidWithZeroHom

variable {R Γ Γ' : Type*} [Ring R] [LinearOrderedCommGroupWithZero Γ]
  [LinearOrderedCommGroupWithZero Γ'] {v : Valuation R Γ} {w : Valuation R Γ'}
  [v.IsRankOneDiscrete] [w.IsRankOneDiscrete]

theorem IsRankOneDiscrete.valueGroup_genLTOne_eq_generator' :
    LinearOrderedCommGroup.genLTOne (ofClass v).valueGroup = generator' v := by
  simp only [LinearOrderedCommGroup.genLTOne_eq_of_top]
  let f := Subgroup.topOrderMonoidIso (G := (ofClass v).valueGroup)
  rw [← f.symm.injective.eq_iff]
  simp only [OrderMonoidIso.toMulEquiv_eq_coe,
     OrderMonoidIso.coe_mulEquiv ]
  rw [f.symm.map_genLTOne, eq_comm]
  apply LinearOrderedCommGroup.Subgroup.genLTOne_unique
  · rw [← map_one f.symm, OrderMonoidIso.lt_symm_apply]
    simp [generator'_lt_one v]
  · simp only [Subgroup.eq_top_iff', Subtype.forall, Subgroup.mem_top, forall_true_left]
    intro γ hγ
    rw [← generator_zpowers_eq_valueGroup, Subgroup.mem_zpowers_iff] at hγ
    obtain ⟨k, hk⟩ := hγ
    exact ⟨k, by simp only [← hk]; rfl⟩

section IsEquiv

theorem IsEquiv.orderMonoidIso'_generator' (h : v.IsEquiv w) :
    h.orderMonoidIso' (generator' v) = generator' w := by
  simp [← valueGroup_genLTOne_eq_generator', LinearOrderedCommGroup.genLTOne_eq_of_top,
    h.orderMonoidIso'.map_genLTOne]

/-
Note on dependent rewrites and grind in the following proof:

### The problem

Let `S₁` and `S₂` be valuation subrings of `K` and `𝔐 S` be the maximal ideal associated
to a valuation subring `S`. Note that in this example `S₁` and `S₂` are not variables which means
that the `subst` tactic does not apply out of the box.
We have the following goal:

```
⊢ ...
heq : (𝔐 S₁ : Ideal S₁) = (span {⟨π, (hmem : π ∈ S₁)⟩} : Ideal S₁)
hmem : π ∈ S₁
h_sub : S₁ = S₂
π : K
```

Using `rw [h_sub]` at `heq` successfully abstracts the 3 of the 4 occurrences of `S₁`
```
fun _a ↦ (𝔐 _a : Ideal _a) = (span {⟨π, (hmem : π ∈ S₁)⟩} : Ideal _a)
```
which misses `(hmem : π ∈ S₁)`. (TODO explain why - `hmem` is a free var., it lives elsewhere
in the context independently of heq.)

### Solutions

The solution is using the equivalent `revert + rw` / `generalize + subst` or using `grind`.

#### `revert + rw`

If we revert the hypotheses
```
heq : 𝔐 S₁ = span {⟨π, hmem⟩}
hmem : π ∈ S₁
```
we obtain the following target in the goal
```
∀ (hmem : π ∈ S₁),
  v.IsUniformizer ↑⟨π, hmem⟩ → 𝔐 S₁ = Ideal.span {⟨π, hmem⟩}
    → w.IsUniformizer π
```
and `rw [h_sub]` successfully abstracts all occurrences of `S₁`.

#### `generalize + subst`

Looking at the
second, we abstract the valuation subring `S₁` to a variable `S`:
```
generalize S₁ = S at hmem heq h_sub
```
after which the `subst` tactic will handle the proper reverting and substituting of the context.
Also note that `hmem` needs to be generalized before `heq` since it occurs in it as the
`generalize` tactic assumes it should not. (The `revert` tactic is not sensitive to order,
the distinction looks like a design decision but maybe we should ask?)

#### `grind`

The same goal as above is easily seen to be equivalent to
```
⊢ 𝔐 S₂ = Ideal.span {⟨π, h_sub ▸ hmem⟩}
heq : 𝔐 S₁ = span {⟨π, hmem⟩}
hmem : π ∈ S₁
h_sub : S₁ = S₂
```
From `h_sub`, we get two results. On one side,
```
𝔐 S₁ ≍ 𝔐 S₂
```
and on the other we have that
```
(⟨π, ...⟩ : S₁) ≍ (⟨π, ...⟩ : S₂)
```
which, unfolded looks like
```
@mk K (· ∈ S₁) π _proof1 ≍ @mk K (· ∈ S₂) π _proof2
```
which are ≍ by congruence. Indeed, `(· ∈ S₁) = (· ∈ S₂)` is derived from `h_sub`.


With these, we get
```
𝔐 S₂ ≍ 𝔐 S₁ = span {⟨π, hmem⟩} ≍ span {⟨π, h_sub ▸ hmem⟩}
```
which is an (homogenous) equality.
-/


lemma IsEquiv.isUniformizer' (h : v.IsEquiv w) {π : K} (hπ : v.IsUniformizer π) :
    w.IsUniformizer π := by
  have h_sub : v.valuationSubring = w.valuationSubring := (isEquiv_iff_valuationSubring _ _).mp h
  have hmem : π ∈ v.valuationSubring := hπ.val_lt_one.le -- with mem_valuationSubring_iff
  change v.IsUniformizer (⟨π, hmem⟩ : v.valuationSubring) at hπ
  have heq := hπ.is_generator
  change w.IsUniformizer (⟨π, h_sub ▸ hmem⟩ : w.valuationSubring)
  apply isUniformizer_of_maximalIdeal_eq_span
  grind
  -- Note this grind is doing a lot here!
  -- NOTE (MI): The alternative proof below does not rely on HEq (as recommended).

theorem IsUniformizer.iff' {π : K} : v.IsUniformizer π ↔ v.restrict π = generator' v := by
  rw [← MonoidWithZeroHom.ValueGroup₀.embedding_strictMono.injective.eq_iff,
    IsUniformizer.iff, embedding_restrict, embedding_generator']

lemma IsEquiv.isUniformizer (h : v.IsEquiv w) {π : R} (hπ : v.IsUniformizer π) :
    w.IsUniformizer π := by
  rw [IsUniformizer.iff'] at hπ ⊢
  rw [← orderMonoidIso'_generator' h, orderMonoidIso'_eq, ← hπ, orderMonoidIso_restrict]

theorem IsEquiv.isUniformizer_iff (h : v.IsEquiv w) {π : R} :
    v.IsUniformizer π ↔ w.IsUniformizer π :=
  ⟨h.isUniformizer, h.symm.isUniformizer⟩

theorem IsUniformizer.eq_one_iff_mul_isUniformizer {π : R} (hπ : v.IsUniformizer π) (y : R) :
    v y = 1 ↔ v.IsUniformizer (π * y) := by
  rw [IsUniformizer.iff, map_mul, hπ.val]
  exact ⟨fun h ↦ h ▸ mul_one _,
    fun h ↦ mul_left_cancel₀ (generator_ne_zero v) (h.trans (mul_one _).symm)⟩

-- Q: can we generalize this one to `Ring`?
theorem isEquiv_iff_isUniformizer {K Γ Γ' : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
    [LinearOrderedCommGroupWithZero Γ'] {v : Valuation K Γ} {w : Valuation K Γ'}
    [v.IsRankOneDiscrete] [w.IsRankOneDiscrete] :
    v.IsEquiv w ↔ ∀ π : K, v.IsUniformizer π ↔ w.IsUniformizer π := by
  refine ⟨fun h _ ↦ h.isUniformizer_iff, fun h ↦ ?_⟩
  rw [isEquiv_iff_valuationSubring, ValuationSubring.eq_iff_unitGroup]
  obtain ⟨π, hπ₁⟩ := exists_isUniformizer_of_isCyclic_of_nontrivial v
  have hπ₂ : w.IsUniformizer (π : K) := (h _).mp hπ₁
  ext x
  simp [ValuationSubring.mem_unitGroup_iff, hπ₁.eq_one_iff_mul_isUniformizer,
    hπ₂.eq_one_iff_mul_isUniformizer, h,
    ← (isEquiv_valuation_valuationSubring _).eq_one_iff_eq_one]

end IsEquiv

section AbsoluteValue

-- TODO: Can we generalize to `Ring K`?
variable {K Γ : Type*} [LinearOrderedCommGroupWithZero Γ] [Field K] {v w : Valuation K Γ}
  [hv : IsRankOneDiscrete v] [hw : IsRankOneDiscrete w] {e : NNReal} (he : 1 < e)

/-- Absolute value corresponding to a discrete valuation. -/
@[simps]
noncomputable def IsRankOneDiscrete.absoluteValue : AbsoluteValue K ℝ :=
  letI : v.RankOne := hv.rankOne v he
  { toFun    := v.norm
    map_mul' := by simp [v.norm_def]
    nonneg'  := by simp [v.norm_def]
    eq_zero' := by simp [v.norm_def, v.restrict_def]
    add_le' x y := by
      calc
        v.norm (x + y) ≤ max (v.norm x) (v.norm y) := by
          simp only [v.norm_def, le_sup_iff, NNReal.coe_le_coe, (RankOne.strictMono v).le_iff_le]
          exact map_add' v.restrict x y
        _ ≤ v.norm x + v.norm y :=
          max_le_add_of_nonneg (by simp [v.norm_def]) (by simp [v.norm_def]) }

lemma isEquiv_iff_absoluteValue_isEquiv :
    v.IsEquiv w ↔ (hv.absoluteValue he).IsEquiv (hw.absoluteValue he) := by
  letI : v.RankOne := hv.rankOne v he
  letI : w.RankOne := hw.rankOne w he
  simp [IsEquiv, AbsoluteValue.IsEquiv, v.norm_def, w.norm_def,
    (RankOne.strictMono v).le_iff_le, (RankOne.strictMono w).le_iff_le]

-- TODO: PR to [Mathlib.RingTheory.Valuation.Discrete.RankOne]
lemma IsRankOneDiscrete.rankOne_hom_eq :
    (hv.rankOne v he).hom =
      (WithZeroMulInt.toNNReal (ne_of_gt (lt_trans zero_lt_one he))).comp
        (ofClass (valueGroup₀_equiv_withZeroMulInt v)) :=
  rfl

end AbsoluteValue

section WithZeroMulInt

open WithZero WithZeroMulInt

variable {K : Type*} [Field K] {v w : Valuation R ℤᵐ⁰} [hv : IsRankOneDiscrete v]
  [hw : IsRankOneDiscrete w]

variable {v w : Valuation K ℤᵐ⁰} [hv : IsRankOneDiscrete v] [hw : IsRankOneDiscrete w]

--renamed from IsRankOneDiscrete.eq_of_valuationSubring_eq_of_mem_range
theorem IsRankOneDiscrete.eq_of_isEquiv_of_mem_range' (h : v.IsEquiv w)
    (hv : WithZero.exp (-1) ∈ Set.range v) (hw : WithZero.exp (-1) ∈ Set.range w) : v = w := by
  have h_gen_eq : generator v = generator w := by
    rw [generator_eq_exp_neg_one_of_mem_range hv, generator_eq_exp_neg_one_of_mem_range hw]
  ext x
  by_cases hx : x = 0
  · simp [hx]
  obtain ⟨π, hπ₁⟩ := exists_isUniformizer_of_isCyclic_of_nontrivial v
  have hπ₂ : w.IsUniformizer (π : K) := h.isUniformizer_iff.mp hπ₁
  obtain ⟨n, u, hn₁⟩ := exists_zpow_Uniformizer (by simpa using hx) (Uniformizer.mk' hπ₁)
  have h1 : v ((u : v.valuationSubring) : K) = 1 := by
    simp [isEquiv_iff_val_eq_one.mp v.isEquiv_valuation_valuationSubring]
  simp [hn₁,  hπ₁.val, hπ₂.val, h_gen_eq, h1, h.eq_one_iff_eq_one.mp h1, Uniformizer.mk']

section Ring

variable {R : Type*} [CommRing R] {v : Valuation R Γ} {w : Valuation R Γ'}
  (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]

lemma _root_.MonoidWithZeroHom.ValueGroup.mk_eq_div {A B : Type*} [MonoidWithZero A]
    [CommGroupWithZero B] (f : A →*₀ B) {r s : A} (hr : f r ≠ 0) (hs : f s ≠ 0) :
    (valueGroup.mk f r s hr hs : Bˣ) = f s / f r := by
  simp [valueGroup.mk]
  field_simp

variable [vr : ValuativeRel R] [hv : v.Compatible]

variable (v) in
noncomputable def vQ : Valuation (R ⧸ vr.supp) Γ := v.onQuot (by
  letI := ValuativeRel.ofValuation v
  intro x
  simp only [ValuativeRel.supp_eq_valuation_supp]
  simp only [mem_supp_iff]
  have : vr.valuation.IsEquiv v := by
    apply IsEquiv.symm
    rwa [← compatible_iff_isEquiv]
  simp [this.eq_zero])

lemma onQuot_mk (r : R) : vQ v ((Ideal.Quotient.mk vr.supp) r) = v r := rfl

variable (L : Type*) [Field L] [Algebra (R ⧸ vr.supp) L] [IsFractionRing (R ⧸ vr.supp) L]

omit vr hv in
lemma IsEquiv.supp (h : v.IsEquiv w) : v.supp = w.supp := by
  ext; simp [h.eq_zero]

variable (R v) in
noncomputable def vL : Valuation L Γ := by
  refine (vQ v).extendToLocalization (S := nonZeroDivisors (R ⧸ vr.supp)) ?_ L
  intro r hr
  simp only [vQ, Ideal.mem_primeCompl_iff, mem_supp_iff]
  simp only [mem_nonZeroDivisors_iff_ne_zero, ne_eq] at hr
  rw [← mem_supp_iff]
  rw [v.supp_quot]
  have : v.supp = vr.valuation.supp := by
    apply IsEquiv.supp
    rwa [← compatible_iff_isEquiv]
  rw [this]
  simp_rw [← ValuativeRel.supp_eq_valuation_supp]
  simp [Ideal.map_quotient_self (ValuativeRel.supp R), hr]


@[simp]
lemma vL_algebraMap [Algebra R L] [IsScalarTower R (R ⧸ vr.supp) L] (r : R) :
    vL R v L (algebraMap R L r) = v r := by
  have : (algebraMap R L) r = (algebraMap (R ⧸ vr.supp) L) (algebraMap R (R ⧸ vr.supp) r) :=
    IsScalarTower.algebraMap_apply R (R ⧸ vr.supp) L r
  simp only [vL, this, Ideal.Quotient.algebraMap_eq, extendToLocalization_apply_map_apply]
  rw [onQuot_mk]

@[simp]
lemma vL_algebraMap' (r : R ⧸ vr.supp) :
    vL R v L (algebraMap (R ⧸ vr.supp) L r) = vQ v r := by
  simp only [vL,extendToLocalization_apply_map_apply]

lemma vQ_isRankOneDiscrete [hv : IsRankOneDiscrete v] : v.vQ.IsRankOneDiscrete where
  exists_generator_lt_one' := by
    let hv' := hv
    obtain ⟨γ, hγ, hg1⟩ := hv'
    refine ⟨γ, ?_, hg1⟩
    rw [hγ]
    ext g
    simp only [mem_valueGroup_iff_exists_mk_of_comm, MonoidWithZeroHom.coe_ofClass]
    refine ⟨fun ⟨x, y, hx0, hy0, h⟩ ↦ by
      use Ideal.Quotient.mk _ x, Ideal.Quotient.mk _ y
      simp only [h, onQuot_mk, ne_eq, hy0, not_false_eq_true, exists_true_left, hx0]
      ext
      simp [ValueGroup.mk_eq_div, onQuot_mk],
    fun ⟨x, y, hx0, hy0, h⟩ ↦ ?_⟩
    obtain ⟨r, hr⟩ :=  Ideal.Quotient.mk_surjective x
    obtain ⟨s, hs⟩ :=  Ideal.Quotient.mk_surjective y
    use r, s
    refine ⟨?_, ?_, ?_⟩
    · simpa only [← hr, ne_eq, onQuot_mk] using hx0
    · simpa only [← hs, ne_eq, onQuot_mk] using hy0
    · ext
      rw [ValueGroup.mk_eq_div]
      rw [MonoidWithZeroHom.coe_ofClass]
      simp [ h, ValueGroup.mk_eq_div, ← hr, ← hs, vQ]
      rfl

lemma vL_isRankOneDiscrete [hv : IsRankOneDiscrete v] : (vL R v L).IsRankOneDiscrete where
  exists_generator_lt_one' := by
    let hv' := v.vQ_isRankOneDiscrete
    obtain ⟨γ, hγ, hg1⟩ := hv'
    refine ⟨γ, ?_, hg1⟩
    rw [hγ]
    ext g
    simp only [mem_valueGroup_iff_exists_mk_of_comm, MonoidWithZeroHom.coe_ofClass]
    refine ⟨fun ⟨x, y, hx0, hy0, h⟩ ↦ ?_, fun ⟨x, y, hx0, hy0, h⟩ ↦ ?_⟩
    · use algebraMap _ L x, algebraMap _ L y
      refine ⟨by simp [hx0], by simp [hy0], ?_⟩
      rw [h]
      ext
      simp [ValueGroup.mk_eq_div]
    obtain ⟨nx, dx, hdx0, hx⟩ := IsFractionRing.div_surjective (R ⧸ vr.supp) x
    obtain ⟨ny, dy, hdy0, hy⟩ := IsFractionRing.div_surjective (R ⧸ vr.supp) y
    simp only [mem_nonZeroDivisors_iff_ne_zero, ne_eq] at hdx0 hdy0
    simp only [← hx, map_div₀, vL_algebraMap', ne_eq, div_eq_zero_iff, not_or, ← hy] at hx0 hy0
    refine ⟨nx * dy, dx * ny,by simp [hx0, hy0], by simp [hx0, hy0], ?_⟩
    · ext
      rw [ValueGroup.mk_eq_div]
      rw [MonoidWithZeroHom.coe_ofClass]
      simp [h, ValueGroup.mk_eq_div, ← hx, ← hy]
      field_simp -- This is slow

lemma isEquiv_of_compatible_of_compatible [hw : w.Compatible] : v.IsEquiv w := by
  rw [compatible_iff_isEquiv] at *
  exact hv.trans hw.symm

variable (v w) in
lemma vQ_isEquiv [w.Compatible] : (vQ v).IsEquiv (vQ w) := by
  have h : v.IsEquiv w := isEquiv_of_compatible_of_compatible
  rw [IsEquiv] at h
  rw [IsEquiv]
  intro x y
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective y
  simp [onQuot_mk, h]

set_option linter.unusedSectionVars false in -- False positive
lemma vL_isEquiv [w.Compatible] : (vL R v L).IsEquiv (vL R w L) := by
  have h' : v.IsEquiv w := isEquiv_of_compatible_of_compatible
  have h : v.vQ.IsEquiv w.vQ := vQ_isEquiv v w
  rw [IsEquiv] at h
  rw [isEquiv_iff_val_le_one]
  intro x
  obtain ⟨nx, dx, hx0, rfl⟩ := IsFractionRing.div_surjective (R ⧸ vr.supp) x
  simp only [map_div₀]
  rw [div_le_one₀, div_le_one₀]
  · simp only [vL, extendToLocalization_apply_map_apply, h]
  all_goals
    rw [pos_iff_ne_zero, ne_zero_iff]
    exact IsLocalization.to_map_ne_zero_of_mem_nonZeroDivisors L (fun ⦃x⦄ a ↦ a) hx0

lemma vL_mem_range {v : Valuation R ℤᵐ⁰} [IsRankOneDiscrete v] [v.Compatible]
    (hv : WithZero.exp (-1) ∈ Set.range v) :
    WithZero.exp (-1) ∈ Set.range (vL R v L) := by
  obtain ⟨r, hr⟩ := hv
  exact ⟨algebraMap (R ⧸ ValuativeRel.supp R) L r, by  simp [vL, onQuot_mk, hr]⟩

--renamed from IsRankOneDiscrete.eq_of_valuationSubring_eq_of_mem_range
omit vr in
theorem IsRankOneDiscrete.eq_of_isEquiv_of_mem_range [IsDomain R] {v w : Valuation R ℤᵐ⁰}
    [IsRankOneDiscrete v] [IsRankOneDiscrete w] (h : v.IsEquiv w)
    (hv : WithZero.exp (-1) ∈ Set.range v) (hw : WithZero.exp (-1) ∈ Set.range w) : v = w := by
  let vr := ValuativeRel.ofValuation v
  have : v.Compatible := Compatible.ofValuation v
  have : w.Compatible := by
    rw [compatible_iff_isEquiv]
    apply h.symm.trans
    rwa [← compatible_iff_isEquiv]
  let K := FractionRing (R ⧸ vr.supp)
  -- TODO: generalize
  have hvK : (vL R v K).IsRankOneDiscrete := vL_isRankOneDiscrete K
  have hwK : (vL R w K).IsRankOneDiscrete := vL_isRankOneDiscrete K
  ext x
  calc v x
    _ = vL R v K (algebraMap R K x) := by
      simp [vL, IsScalarTower.algebraMap_apply R (R ⧸ vr.supp) K x, onQuot_mk]
    _ = vL R w K (algebraMap R K x) := by rw [IsRankOneDiscrete.eq_of_isEquiv_of_mem_range'
      (vL_isEquiv K) (vL_mem_range K hv) (vL_mem_range K hw)]
    _ = w x := by simp [vL, IsScalarTower.algebraMap_apply R (R ⧸ vr.supp) K x, onQuot_mk]

-- TODO: check if other lemmas can be generalized to `Ring` as well.

end Ring

variable (v) in
lemma valueGroup₀_equiv_withZeroMulInt_restrict_zpow_eq (x : K) :
    ((hv.valueGroup₀_equiv_withZeroMulInt v) (v.restrict x)) ^ (- logEquiv hv.generator) = v x := by
  by_cases hx : x = 0
  · simp only [hx, map_zero, logEquiv_apply, zpow_neg, inv_eq_zero]
    rw [zero_zpow]
    simp [ne_eq, ← exp_inj (y := (0 : ℤ)), (IsRankOneDiscrete.generator_lt_one v).ne]
  obtain ⟨c, hc⟩ : ∃ c : ℤ, (hv.generator' : ValueGroup₀ (ofClass v))⁻¹ ^ c = v.restrict x := by
    rw [restrict_def, ValueGroup₀.restrict₀_of_ne_zero (by simp [hx])]
    simp [← coe_inv, ← coe_zpow, coe_inj,-inv_zpow', ← Subgroup.mem_zpowers_iff,
       hv.generator'_zpowers_eq_top, Subgroup.mem_top]
  have hc' : hv.generator ^ (- c) = v x := by
    simp [← v.embedding_restrict, ← hc, hv.embedding_generator']
  rw [restrict_def, ValueGroup₀.restrict₀_of_ne_zero (by simp [hx])] at hc ⊢
  simp only [← coe_inv, ← coe_zpow, coe_inj] at hc
  rw [IsRankOneDiscrete.valueGroup₀_equiv_withZeroMulInt_apply, map'_coe, MonoidHom.coe_coe]
  have hg' : Subgroup.zpowers (hv.generator' v)⁻¹ = ⊤ := by
    simp [Subgroup.zpowers_inv, IsRankOneDiscrete.generator'_zpowers_eq_top v]
  rw [← hc, mulintEquivOfZPowersEqTop_symm_apply_zpow hg' c]
  simp only [logEquiv_apply, ← hc', zpow_neg]
  conv_rhs => rw [← exp_log (hv.generator_ne_zero v)]
  simp [exp, ← WithZero.coe_zpow, ← Int.ofAdd_mul, mul_comm c]

lemma isEquiv_iff_of_withZeroMulInt :
    v.IsEquiv w ↔ ∃ (n : ℤ) (d : ℤ), 0 < n ∧ 0 < d ∧ ∀ (r : K), v r ^ d = w r ^ n := by
  letI : v.RankOne := hv.rankOne v one_lt_two
  letI : w.RankOne := hw.rankOne w one_lt_two
  /- Since w is nontrivial, there exists `a : K` with `w a ≠ 0` and `w a ≠ 1`. -/
  obtain ⟨a, ha0'', ha1⟩  : w.IsNontrivial := inferInstance
  have ha0 : ((hw.valueGroup₀_equiv_withZeroMulInt w) (w.restrict a)) ≠ 0 := by
    simp [w.restrict_eq_zero_iff, ha0'']
  have ha0' : ((hv.valueGroup₀_equiv_withZeroMulInt v) (v.restrict a)) ≠ 0 := by
    simpa [v.restrict_eq_zero_iff] using ha0''
  refine ⟨fun h ↦ ?_, fun ⟨n, d, hn, hd, h⟩ r s ↦ by rw [← zpow_le_zpow_iff_left₀
    zero_le zero_le hd, h r, h s, zpow_le_zpow_iff_left₀ zero_le zero_le hn]⟩
  have ha1' :  ((hv.valueGroup₀_equiv_withZeroMulInt v) (v.restrict a)) ≠ 1 := by
    rw [← map_one (IsRankOneDiscrete.valueGroup₀_equiv_withZeroMulInt v),
      ← OrderMonoidIso.coe_mulEquiv, ← OrderMonoidIso.toMulEquiv_eq_coe,
      (hv.valueGroup₀_equiv_withZeroMulInt v).injective.ne_iff , ne_eq, restrict_eq_one_iff]
    simpa [IsEquiv.eq_one_iff_eq_one h]
  have ha1'' : ¬unzero ha0' = 1 := by
      rw [← WithZero.coe_inj]
      simp [- IsRankOneDiscrete.valueGroup₀_equiv_withZeroMulInt_apply, ha1']
  have h0' : Multiplicative.toAdd (unzero ha0') ≠ 0 := by
    simpa [valueGroup₀_equiv_withZeroMulInt_apply, ne_eq, toAdd_eq_zero]
  rw [v.isEquiv_iff_absoluteValue_isEquiv one_lt_two, AbsoluteValue.isEquiv_iff_exists_rpow_eq] at h
  /- Since the absolute values associated to `v` and `w` are equivalent, there exists `c : ℝ`
    such that `0 < c` and `|x|_v ^ c = |x|_w` for all `x : K`. -/
  obtain ⟨c, hc_pos, h_eq⟩ := h
  simp only [IsRankOneDiscrete.absoluteValue_apply, v.norm_def, IsRankOneDiscrete.rankOne_hom_eq,
    MonoidWithZeroHom.coe_comp, Function.comp_apply, funext_iff, w.norm_def] at h_eq
  /- In particular, `|a|_v ^ c = |a|_w`. Since `|a|_v` is equal to 2 raised to the negative
    of the additive valuation `a_v(a)` associated to `v` (and analogously for `w`), we can take
    log_2 on both sides and simplify to deduce that `c` is the coercion of a rational number. -/
  have hc := h_eq a -- take log_2 and deduce c is rational.
  simp only [MonoidWithZeroHom.coe_ofClass] at hc
  rw [toNNReal_neg_apply _ ha0, toNNReal_neg_apply _ ha0'] at hc
  · simp_rw [NNReal.coe_zpow, NNReal.coe_ofNat, ← Real.rpow_intCast] at hc
    rw [← Real.rpow_mul zero_le_two, Real.rpow_right_inj zero_lt_two (by linarith), mul_comm,
      ← eq_mul_inv_iff_mul_eq₀ (by simpa)] at hc
    /- We take `n` and `d` to be the absolute values of the denominator and the numerator of the
      (positive) rational number found in the previous step. -/
    -- TODO: update comment
    · refine ⟨- log hv.generator * |Multiplicative.toAdd (unzero ha0')|,
        - log hw.generator * |Multiplicative.toAdd (unzero ha0)|, ?_, ?_, ?_⟩
      · apply mul_pos
        · simp only [Int.neg_pos, log_lt_iff_lt_exp (hv.generator_ne_zero v), exp_zero]
          exact hv.generator_lt_one v
        · simpa [abs_pos, ne_eq]
      · apply mul_pos
        · simp only [Int.neg_pos, log_lt_iff_lt_exp (hw.generator_ne_zero w), exp_zero]
          exact hw.generator_lt_one w
        · simp only [abs_pos, ne_eq, toAdd_eq_zero]
          rw [← WithZero.coe_inj]
          simp [- IsRankOneDiscrete.valueGroup₀_equiv_withZeroMulInt_apply,
            w.restrict_eq_one_iff, ha1]
      · have (a b c d : ℝ) : a * ((b * c) * d) = (c * d) * (b * a) := by ring
        /- We use the definitions of `c`, `n` and `d` to conclude the result. -/
        intro x
        simp only [← (toNNReal_strictMono one_lt_two).injective.eq_iff, ← NNReal.coe_inj,
          map_zpow₀, NNReal.coe_zpow, ← Real.rpow_intCast]
        rw [← Real.rpow_left_inj (z := (↑|Multiplicative.toAdd (unzero ha0')|)⁻¹)
          (by positivity) (by positivity) (by simpa),
          ← Real.rpow_mul NNReal.zero_le_coe, ← Real.rpow_mul NNReal.zero_le_coe]
        conv_rhs => rw [Int.cast_mul, mul_assoc, mul_inv_cancel₀ (by simpa), mul_one]
        rw [← NNReal.coe_rpow, ← valueGroup₀_equiv_withZeroMulInt_restrict_zpow_eq,
          ← valueGroup₀_equiv_withZeroMulInt_restrict_zpow_eq w]
        simp only [logEquiv_apply, map_zpow₀,  Int.cast_mul, Int.cast_abs, NNReal.coe_rpow,
            NNReal.coe_zpow]
        rw [← Real.rpow_intCast, ← Real.rpow_mul (NNReal.zero_le_coe),
          ← Real.rpow_intCast, ← Real.rpow_mul (NNReal.zero_le_coe), this,
          Real.rpow_mul NNReal.zero_le_coe]
        congr
        simp only [MonoidWithZeroHom.coe_ofClass, valueGroup₀_equiv_withZeroMulInt_apply] at h_eq
        simp only [valueGroup₀_equiv_withZeroMulInt_apply, ← h_eq]
        rw [← abs_eq_self.mpr (le_of_lt hc_pos)]
        simp [hc, valueGroup₀_equiv_withZeroMulInt_apply]

end WithZeroMulInt

end Valuation
