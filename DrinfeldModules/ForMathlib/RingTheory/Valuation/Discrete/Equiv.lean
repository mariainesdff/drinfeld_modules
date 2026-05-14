import Mathlib.Algebra.Group.Int.TypeTags
import Mathlib.Analysis.AbsoluteValue.Equivalence
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.RingTheory.Valuation.Discrete.RankOne
import Mathlib.RingTheory.Valuation.RankOne
import Mathlib.Topology.Algebra.Valued.NormedValued
import DrinfeldModules.ForMathlib.RingTheory.Valuation.Discrete.Normalized
import DrinfeldModules.ForMathlib.RingTheory.Valuation.Discrete.Basic

-- Mathlib.Algebra.Order.GroupWithZero.Unbundled.OrderIso (#33051)
-- theorem zpow_le_zpow_iff_left₀ {G₀ : Type u_3} [GroupWithZero G₀] [LinearOrder G₀]
--     [PosMulReflectLT G₀] {a b : G₀} [MulPosMono G₀] (ha : 0 ≤ a) (hb : 0 ≤ b)
--     {n : ℤ} (hn : 0 < n) : a ^ n ≤ b ^ n ↔ a ≤ b :=
--   (zpow_left_strictMonoOn₀ (G₀ := G₀) hn).le_iff_le ha hb

-- TODO: generalize away from ℤᵐ⁰ after #26872

namespace Valuation

/- section norm

-- In #26872

variable {L : Type*} [Field L] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation L Γ₀)

def norm [hv : RankOne v] : L → ℝ := fun x : L => hv.hom (v x)

lemma norm_def [hv : RankOne v] (x : L) : v.norm x = hv.hom (v x) := rfl

end norm -/

section IsEquiv

open Valuation

variable {K : Type*} [Field K]
variable {Γ₀ Γ₁ : Type*} [LinearOrderedCommGroupWithZero Γ₀] [LinearOrderedCommGroupWithZero Γ₁]
lemma IsEquiv.isUniformizer
    {Γ₀ Γ₁ : Type*} [LinearOrderedCommGroupWithZero Γ₀] [LinearOrderedCommGroupWithZero Γ₁]
    {v₁ : Valuation K Γ₀} {v₂ : Valuation K Γ₁}
    [v₁.IsRankOneDiscrete] [v₂.IsRankOneDiscrete]
    (h : v₁.IsEquiv v₂) {π : K} (hπ : v₁.IsUniformizer π) : v₂.IsUniformizer π := by
  have h_sub : v₁.valuationSubring = v₂.valuationSubring :=
    (Valuation.isEquiv_iff_valuationSubring _ _).mp h
  have hmem : π ∈ v₁.valuationSubring := hπ.val_lt_one.le -- with mem_valuationSubring_iff
  let y := (⟨π, by simpa [h_sub] using hmem⟩ : v₂.valuationSubring)
  change v₁.IsUniformizer (⟨π, hmem⟩ : v₁.valuationSubring) at hπ
  have heq := hπ.is_generator
  change v₂.IsUniformizer y
  apply isUniformizer_of_maximalIdeal_eq_span
  grind
  --
  -- Note this grind is doing a lot here!
  -- It is solving the goal through hEq - which I believe would be quite
  -- hard to do manually!
  -- TODO: Add note about this.


theorem IsEquiv.isUniformizer_iff
    {Γ₀ Γ₁ : Type*} [LinearOrderedCommGroupWithZero Γ₀] [LinearOrderedCommGroupWithZero Γ₁]
    {v₁ : Valuation K Γ₀} {v₂ : Valuation K Γ₁}
    [v₁.IsRankOneDiscrete] [v₂.IsRankOneDiscrete]
    (h : v₁.IsEquiv v₂) {π : K} : v₁.IsUniformizer π ↔ v₂.IsUniformizer π :=
  ⟨h.isUniformizer, h.symm.isUniformizer⟩

theorem IsUniformizer.eq_one_iff_mul_isUniformizer
    {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation K Γ} [v.IsRankOneDiscrete] {π : K} (hπ : v.IsUniformizer π) (y : K) :
    v y = 1 ↔ v.IsUniformizer (π * y) := by
  rw [Valuation.IsUniformizer.iff, map_mul, hπ.val]
  exact ⟨fun h => h ▸ mul_one _,
    fun h => mul_left_cancel₀ (Valuation.IsRankOneDiscrete.generator_ne_zero v)
      (h.trans (mul_one _).symm)⟩

theorem isEquiv_iff_isUniformizer
    {Γ₀ Γ₁ : Type*} [LinearOrderedCommGroupWithZero Γ₀] [LinearOrderedCommGroupWithZero Γ₁]
    (v₁ : Valuation K Γ₀) (v₂ : Valuation K Γ₁)
    [v₁.IsRankOneDiscrete] [v₂.IsRankOneDiscrete] :
    v₁.IsEquiv v₂ ↔ ∀ π : K, v₁.IsUniformizer π ↔ v₂.IsUniformizer π := by
  refine ⟨fun h _ => h.isUniformizer_iff, fun h => ?_⟩
  rw [Valuation.isEquiv_iff_valuationSubring, ValuationSubring.eq_iff_unitGroup]
  obtain ⟨π, hπ₁⟩ := exists_isUniformizer_of_isCyclic_of_nontrivial v₁
  have hπ₂ : v₂.IsUniformizer (π : K) := (h _).mp hπ₁
  ext x
  simp only [ValuationSubring.mem_unitGroup_iff,
    ← (Valuation.isEquiv_valuation_valuationSubring _).eq_one_iff_eq_one,
    hπ₁.eq_one_iff_mul_isUniformizer, hπ₂.eq_one_iff_mul_isUniformizer, h]

open IsRankOneDiscrete

theorem IsRankOneDiscrete.eq_of_valuationSubring_eq_of_mem_range
    (v₁ v₂ : Valuation K (WithZero (Multiplicative ℤ)))
    [v₁.IsRankOneDiscrete] [v₂.IsRankOneDiscrete]
    (h_equiv : v₁.IsEquiv v₂)
    (h_gen₁ : WithZero.exp (-1) ∈ Set.range v₁)
    (h_gen₂ : WithZero.exp (-1) ∈ Set.range v₂) :
    v₁ = v₂ := by
  have h_gen_eq : generator v₁ = generator v₂ := by
    rw [generator_eq_exp_neg_one_of_mem_range h_gen₁, generator_eq_exp_neg_one_of_mem_range h_gen₂]
  ext x
  by_cases hx : x = 0
  · simp [hx]
  obtain ⟨π, hπ₁⟩ := Valuation.exists_isUniformizer_of_isCyclic_of_nontrivial v₁
  have hπ₂ : v₂.IsUniformizer (π : K) := h_equiv.isUniformizer_iff.mp hπ₁
  obtain ⟨n, u, hn₁⟩ := exists_zpow_Uniformizer (by simpa using hx)
    (Valuation.Uniformizer.mk' hπ₁)
  have h1 : v₁ ((u : v₁.valuationSubring) : K) = 1 := by
    simp [Valuation.isEquiv_iff_val_eq_one.mp v₁.isEquiv_valuation_valuationSubring]
  simp [hn₁, map_mul, map_zpow₀, hπ₁.val, hπ₂.val, h_gen_eq, h1,
    h_equiv.eq_one_iff_eq_one.mp h1, Valuation.Uniformizer.mk']

end IsEquiv

section WithZeroMulInt

open WithZero WithZeroMulInt

-- TODO: Can we generalize to `Ring K`?
variable {K Γ : Type*} [LinearOrderedCommGroupWithZero Γ] [Field K] {v w : Valuation K Γ}
  [hv : IsRankOneDiscrete v] [hw : IsRankOneDiscrete w] {e : NNReal} (he : 1 < e)

-- In #26872
/- @[simps]
noncomputable def IsRankOneDiscrete.rankOne : RankOne v where
  exists_val_nontrivial := by
    obtain ⟨x, hx⟩ := v.exists_isUniformizer_of_isCyclic_of_nontrivial
    exact ⟨x, hx.val_ne_zero, ne_of_lt hx.val_lt_one⟩
  hom' :=  toNNReal (ne_of_gt (lt_trans zero_lt_one he))
  strictMono' := toNNReal_strictMono he -/

set_option backward.isDefEq.respectTransparency false in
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

set_option backward.isDefEq.respectTransparency false in -- Needed for the `restrict_le_iff`.
lemma isEquiv_iff_norm_isEquiv :
    v.IsEquiv w ↔ (hv.absoluteValue he).IsEquiv (hw.absoluteValue he) := by
  letI : v.RankOne := hv.rankOne v he
  letI : w.RankOne := hw.rankOne w he
  simp only [Valuation.IsEquiv, AbsoluteValue.IsEquiv, IsRankOneDiscrete.absoluteValue_apply,
    v.norm_def, NNReal.coe_le_coe, w.norm_def, StrictMono.le_iff_le (RankOne.strictMono v),
    StrictMono.le_iff_le (RankOne.strictMono w), restrict_le_iff v, restrict_le_iff w]

-- TODO: move
lemma IsRankOneDiscrete.rankOne_hom_eq :
    (hv.rankOne v he).hom =
      (toNNReal (ne_of_gt (lt_trans zero_lt_one he))).comp (valueGroup₀_equiv_withZeroMulInt v) :=
  rfl

open MonoidWithZeroHom

set_option backward.isDefEq.respectTransparency false in
lemma valueGroup₀_equiv_withZeroMulInt_restrict_zpow_eq (v : Valuation K ℤᵐ⁰)
    [hv : IsRankOneDiscrete v] (x : K) :
    ((hv.valueGroup₀_equiv_withZeroMulInt v) (v.restrict x)) ^ (- logEquiv hv.generator) = v x := by
  by_cases hx : x = 0
  · simp only [hx, map_zero, logEquiv_apply, zpow_neg, inv_eq_zero]
    rw [zero_zpow]
    simp [ne_eq, ← exp_inj (y := (0 : ℤ)), (IsRankOneDiscrete.generator_lt_one v).ne]
  obtain ⟨c, hc⟩ : ∃ c : ℤ, (hv.generator' : ValueGroup₀ v)⁻¹ ^ c = v.restrict x := by
    rw [restrict_def, ValueGroup₀.restrict₀_of_ne_zero (by simp [hx])]
    simp [← coe_inv, ← coe_zpow, coe_inj,-inv_zpow', ← Subgroup.mem_zpowers_iff,
      hv.generator'_zpowers_eq_top, Subgroup.mem_top]
  have hc' : hv.generator ^ (- c) = v x := by
    rw [← v.embedding_restrict, ← hc]
    simp only [zpow_neg, inv_zpow', map_inv₀, map_zpow₀, inv_inj]
    erw [hv.embedding_generator'] -- Coming from ValueGroup₀.embedding
  rw [restrict_def, ValueGroup₀.restrict₀_of_ne_zero (by simp [hx])] at hc ⊢
  simp only [← coe_inv, ← coe_zpow, coe_inj] at hc
  rw [IsRankOneDiscrete.valueGroup₀_equiv_withZeroMulInt_apply, map'_coe, MonoidHom.coe_coe]
  have hg' : Subgroup.zpowers (hv.generator' v)⁻¹ = ⊤ := by
    simp only [Subgroup.zpowers_inv]
    exact IsRankOneDiscrete.generator'_zpowers_eq_top v
  rw [← hc, mulintEquivOfZPowersEqTop_symm_apply_zpow hg' c]
  simp only [logEquiv_apply, ← hc', zpow_neg]
  conv_rhs => rw [← exp_log (hv.generator_ne_zero v)]
  simp [exp, ← WithZero.coe_zpow, ← Int.ofAdd_mul, mul_comm c]

-- TODO: golf, clean up
set_option backward.isDefEq.respectTransparency false in
lemma isEquiv_iff_of_withZeroMulInt {v w : Valuation K ℤᵐ⁰}
    [hv : IsRankOneDiscrete v] [hw : IsRankOneDiscrete w] :
    v.IsEquiv w ↔ ∃ (n : ℤ) (d : ℤ), 0 < n ∧ 0 < d ∧ ∀ (r : K), v r ^ d = w r ^ n := by
  letI : v.RankOne := hv.rankOne v one_lt_two
  letI : w.RankOne := hw.rankOne w one_lt_two
  /- Since w is nontrivial, there exists `a : K` with `w a ≠ 0` and `w a ≠ 1`. -/
  obtain ⟨a, ha0'', ha1⟩  : w.IsNontrivial := inferInstance
  have ha0 : ((hw.valueGroup₀_equiv_withZeroMulInt w) (w.restrict a)) ≠ 0 := by
    simp [w.restrict_eq_zero_iff, ha0'']
  have ha0' : ((hv.valueGroup₀_equiv_withZeroMulInt v) (v.restrict a)) ≠ 0 := by
    simp only [ne_eq, map_eq_zero] at ha0''
    simp [v.restrict_eq_zero_iff, ha0'']
  refine ⟨fun h ↦ ?_, fun ⟨n, d, hn, hd, h⟩ r s ↦ ?_⟩
  · have ha1' :  ((hv.valueGroup₀_equiv_withZeroMulInt v) (v.restrict a)) ≠ 1 := by
      rw [← map_one (IsRankOneDiscrete.valueGroup₀_equiv_withZeroMulInt v),
        (hv.valueGroup₀_equiv_withZeroMulInt v).injective.ne_iff, ne_eq, restrict_eq_one_iff]
      simpa [Valuation.IsEquiv.eq_one_iff_eq_one h]
    have ha1'' : ¬unzero ha0' = 1 := by
      rw [← WithZero.coe_inj]
      simp [- IsRankOneDiscrete.valueGroup₀_equiv_withZeroMulInt_apply, ha1']
    have h0' : Multiplicative.toAdd (unzero ha0') ≠ 0 := by
      simp [ne_eq, toAdd_eq_zero, ha1'']
    have h0 : ((Multiplicative.toAdd (unzero ha0') : ℤ) : ℝ) ≠ 0 := by
      simp [ne_eq, Int.cast_eq_zero, h0']
    rw [v.isEquiv_iff_norm_isEquiv one_lt_two, AbsoluteValue.isEquiv_iff_exists_rpow_eq] at h
    /- Since the absolute values associated to `v` and `w` are equivalent, there exists `c : ℝ`
      such that `0 < c` and `|x|_v ^ c = |x|_w` for all `x : K`. -/
    obtain ⟨c, hc_pos, h_eq⟩ := h
    simp only [IsRankOneDiscrete.absoluteValue_apply, v.norm_def, IsRankOneDiscrete.rankOne_hom_eq,
      MonoidWithZeroHom.coe_comp, MonoidWithZeroHom.coe_coe, Function.comp_apply,
      funext_iff, w.norm_def] at h_eq
    /- In particular, `|a|_v ^ c = |a|_w`. Since `|a|_v` is equal to 2 raised to the negative
      of the additive valuation `a_v(a)` associated to `v` (and analogously for `w`), we can take
      log_2 on both sides and simplify to deduce that `c` is the coercion of a rational number. -/
    have hc := h_eq a -- take log_2 and deduce c is rational.
    rw [toNNReal_neg_apply, toNNReal_neg_apply] at hc
    · simp_rw [NNReal.coe_zpow, NNReal.coe_ofNat, ← Real.rpow_intCast] at hc
      rw [← Real.rpow_mul zero_le_two, Real.rpow_right_inj zero_lt_two (by linarith), mul_comm,
        ← eq_mul_inv_iff_mul_eq₀] at hc
      /- We take `n` and `d` to be the absolute values of the denominator and the numerator of the
        (positive) rational number found in the previous step. -/
      -- TODO: update comment
      · use - log hv.generator * |Multiplicative.toAdd (unzero ha0')|,
          - log hw.generator * |Multiplicative.toAdd (unzero ha0)|
        refine ⟨?_, ?_, ?_⟩
        · apply mul_pos
          · simp only [Int.neg_pos, log_lt_iff_lt_exp (hv.generator_ne_zero v), exp_zero]
            exact hv.generator_lt_one v
          · simp [abs_pos, ne_eq, h0']
        · apply mul_pos
          · simp only [Int.neg_pos, log_lt_iff_lt_exp (hw.generator_ne_zero w), exp_zero]
            exact hw.generator_lt_one w
          · simp only [abs_pos, ne_eq, toAdd_eq_zero]
            rw [← WithZero.coe_inj]
            simp [- IsRankOneDiscrete.valueGroup₀_equiv_withZeroMulInt_apply,
              w.restrict_eq_one_iff, ha1]
        · /- We use the definitions of `c`, `n` and `d` to conclude the result. -/
          have h0' : ((|Multiplicative.toAdd (unzero ha0')| : ℤ) : ℝ)⁻¹ ≠ 0 := by simp [ha1'']
          intro x
          simp only [← (toNNReal_strictMono one_lt_two).injective.eq_iff, ← NNReal.coe_inj,
            map_zpow₀, NNReal.coe_zpow, ← Real.rpow_intCast]
          rw [← Real.rpow_left_inj (by positivity) (by positivity) h0',
            ← Real.rpow_mul NNReal.zero_le_coe, ← Real.rpow_mul NNReal.zero_le_coe]
          conv_rhs => rw [
             Int.cast_mul,
            mul_assoc,
            mul_inv_cancel₀ (by simp [ha1'']), mul_one]
          rw [← NNReal.coe_rpow]
          rw [← valueGroup₀_equiv_withZeroMulInt_restrict_zpow_eq]
          conv_rhs => rw [← valueGroup₀_equiv_withZeroMulInt_restrict_zpow_eq w]
          simp only [logEquiv_apply,
            map_zpow₀,  Int.cast_mul, Int.cast_abs, NNReal.coe_rpow,
             NNReal.coe_zpow]
          rw [← Real.rpow_intCast, ← Real.rpow_mul (NNReal.zero_le_coe)]
          rw [← Real.rpow_intCast, ← Real.rpow_mul (NNReal.zero_le_coe)]
          have (a b c d : ℝ) : a * ((b * c) * d) = (c * d) * (b * a) := by ring
          rw [this, Real.rpow_mul NNReal.zero_le_coe]
          congr
          rw [← h_eq]
          rw [hc]
          congr 1
          rw [← abs_inv, ← abs_mul, ← hc, abs_eq_self]
          exact (le_of_lt hc_pos)
      · simp [ha1'']
    · exact ha0
    · exact ha0'
  · have hv : v r ≤ v s ↔ (v r) ^ d ≤ (v s) ^ d := by
      rw [zpow_le_zpow_iff_left₀ zero_le' zero_le' hd]
    have hw : w r ≤ w s ↔ (w r) ^ n ≤ (w s) ^ n := by
      rw [zpow_le_zpow_iff_left₀ zero_le' zero_le' hn]
    rw [hv, hw, h r, h s]

lemma isEquiv_iff :
    v.IsEquiv w ↔
      ∃ (n : ℤ) (d : ℤ), 0 < n ∧ 0 < d ∧ ∀ (r : K), v.normalized r ^ d = w.normalized r ^ n := by
  rw [← isEquiv_iff_of_withZeroMulInt]
  exact ⟨fun h ↦(IsEquiv.normalized _).symm.trans (h.trans (IsEquiv.normalized _)),
    fun h ↦ (IsEquiv.normalized _).trans (h.trans (IsEquiv.normalized _).symm)⟩

end WithZeroMulInt

end Valuation
