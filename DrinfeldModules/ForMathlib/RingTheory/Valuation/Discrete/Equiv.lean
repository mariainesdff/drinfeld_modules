import Mathlib.Analysis.AbsoluteValue.Equivalence
import Mathlib.RingTheory.Valuation.Discrete.RankOne
import Mathlib.RingTheory.Valuation.RankOne
import Mathlib.Topology.Algebra.Valued.NormedValued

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

section WithZeroMulInt

open WithZero WithZeroMulInt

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

@[simps]
noncomputable def IsRankOneDiscrete.absoluteValue : AbsoluteValue K ℝ :=
  letI : v.RankOne := hv.rankOne v he
  { toFun    := v.norm
    map_mul' := by simp [v.norm_def]; sorry
    nonneg'  := by simp [v.norm_def]
    eq_zero' := by simp [v.norm_def]; sorry
    add_le' x y := by
      calc
        v.norm (x + y) ≤ max (v.norm x) (v.norm y) := by
          sorry
          /- simp only [v.norm_def, rankOne_hom, le_sup_iff, NNReal.coe_le_coe,
            (toNNReal_strictMono he).le_iff_le]
          exact le_max_iff.mp (Valuation.map_add_le_max' v _ _) -/
        _ ≤ v.norm x + v.norm y :=
          max_le_add_of_nonneg (by simp [v.norm_def]) (by simp [v.norm_def]) }

lemma isEquiv_iff_norm_isEquiv :
    v.IsEquiv w ↔ (hv.absoluteValue he).IsEquiv (hw.absoluteValue he) := by
  letI : v.RankOne := hv.rankOne v he
  letI : w.RankOne := hw.rankOne w he
  simp only [Valuation.IsEquiv, AbsoluteValue.IsEquiv, IsRankOneDiscrete.absoluteValue_apply,
    v.norm_def, NNReal.coe_le_coe, w.norm_def, StrictMono.le_iff_le (RankOne.strictMono v),
    StrictMono.le_iff_le (RankOne.strictMono w)]
  sorry

lemma isEquiv_iff :
    v.IsEquiv w ↔ ∃ (n : ℤ) (d : ℤ), 0 < n ∧ 0 < d ∧ ∀ (r : K), v r ^ d = w r ^ n := by
  sorry
  /- letI : v.RankOne := hv.rankOne v one_lt_two
  letI : w.RankOne := hw.rankOne w one_lt_two
  /- Since w is nontrivial, there exists `a : K` with `w a ≠ 0` and `w a ≠ 1`. -/
  obtain ⟨a, ha0, ha1⟩  : w.IsNontrivial := inferInstance
  have ha0' : v a ≠ 0 := by aesop
  refine ⟨fun h ↦ ?_, fun ⟨n, d, hn, hd, h⟩ r s ↦ ?_⟩
  · have ha1' : v a ≠ 1 := by simpa [Valuation.IsEquiv.eq_one_iff_eq_one h]
    have h0' : Multiplicative.toAdd (unzero ha0') ≠ 0 := by
      simp only [ne_eq, toAdd_eq_zero]
      rw [← WithZero.coe_inj]
      simp [ha1']
    have h0 : ((Multiplicative.toAdd (unzero ha0') : ℤ) : ℝ) ≠ 0 := by
      simp [ne_eq, Int.cast_eq_zero, h0']
    rw [v.isEquiv_iff_norm_isEquiv one_lt_two, AbsoluteValue.isEquiv_iff_exists_rpow_eq] at h
    /- Since the absolute values associated to `v` and `w` are equivalent, there exists `c : ℝ`
      such that `0 < c` and `|x|_v ^ c = |x|_w` for all `x : K`. -/
    obtain ⟨c, hc_pos, h_eq⟩ := h
    simp only [IsRankOneDiscrete.absoluteValue_apply, funext_iff, v.norm_def, w.norm_def,
      IsRankOneDiscrete.rankOne_hom] at h_eq
    /- In particular, `|a|_v ^ c = |a|_w`. Since `|a|_v` is equal to 2 raised to the negative
      of the additive valuation `a_v(a)` associated to `v` (and analogously for `w`), we can take
      log_2 on both sides and simplify to deduce that `c` is the coercion of a rational number. -/
    have hc := h_eq a -- take log_2 and deduce c is rational.
    rw [toNNReal_neg_apply _ ha0, toNNReal_neg_apply _ ha0'] at hc
    simp_rw [NNReal.coe_zpow, NNReal.coe_ofNat, ← Real.rpow_intCast] at hc
    rw [← Real.rpow_mul zero_le_two, Real.rpow_right_inj zero_lt_two (by linarith), mul_comm,
      ← eq_mul_inv_iff_mul_eq₀ h0] at hc
    /- We take `n` and `d` to be the absolute values of the denominator and the numerator of the
      (positive) rational number found in the previous step. -/
    use |Multiplicative.toAdd (unzero ha0')|, |Multiplicative.toAdd (unzero ha0)|
    refine ⟨?_, ?_, ?_⟩
    · simp [abs_pos, ne_eq, h0']
    · simp only [abs_pos, ne_eq, toAdd_eq_zero]
      rw [← WithZero.coe_inj]
      simp [ha1]
    · /- We use the definitions of `c`, `n` and `d` to conclude the result. -/
      have h0' : ((|Multiplicative.toAdd (unzero ha0')| : ℤ) : ℝ)⁻¹ ≠ 0 := by aesop
      intro x
      simp only [← (toNNReal_strictMono one_lt_two).injective.eq_iff, ← NNReal.coe_inj, map_zpow₀,
        NNReal.coe_zpow, ← Real.rpow_intCast]
      rw [← Real.rpow_left_inj (by positivity) (by positivity) h0',
        ← Real.rpow_mul NNReal.zero_le_coe, ← Real.rpow_mul NNReal.zero_le_coe,
        mul_inv_cancel₀ (by aesop), Real.rpow_one, ← h_eq]
      congr
      rw [Int.cast_abs, Int.cast_abs, ← abs_inv, ← abs_mul, hc, abs_eq_self, ← hc]
      exact (le_of_lt hc_pos)
  · have hv : v r ≤ v s ↔ (v r)^d ≤ (v s)^d := by
      rw [zpow_le_zpow_iff_left₀ zero_le' zero_le' hd]
    have hw : w r ≤ w s ↔ (w r)^n ≤ (w s)^n := by
      rw [zpow_le_zpow_iff_left₀ zero_le' zero_le' hn]
    rw [hv, hw, h r, h s] -/

end WithZeroMulInt

end Valuation
