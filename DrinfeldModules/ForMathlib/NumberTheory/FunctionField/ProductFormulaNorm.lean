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

theorem FunctionField.prod_norm_eq_one' (hx : x ≠ 0) : (∏ᶠ w : Place k F, w.norm x) = 1 := by
  have h := FunctionField.prod_normalized_valuation_eq_one k x
  have hx0 (w : Place k F) : (w.valuation).normalized x ≠ 0 := sorry
  simp only [Place.degree] at h
  let (w : Place k F) := w.rankOne
  simp only [Place.norm, norm_def, ← NNReal.coe_one]
  have : ∏ᶠ (w : Place k F),
    ((RankOne.hom (w.valuation)) ((w.valuation).restrict x) : ℝ) =
      ∏ᶠ (w : Place k F), ((RankOne.hom (w.valuation))
        ((w.valuation).restrict x)) := by sorry
  rw [this, coe_inj]
  calc
    _ = ∏ᶠ (w : Place k F), ((IsRankOneDiscrete.rankOne (w.valuation).normalized
        (one_lt_absNorm_nnreal k w)).hom.comp (w.valuation).normalizedValueGroupHom)
          ((w.valuation).restrict x) := by
      apply finprod_congr (fun _ ↦  by rw [IsRankOneDiscrete.rankOne_hom_eq_normalized])
    _ = ∏ᶠ (w : Place k F), ((IsRankOneDiscrete.rankOne (w.valuation).normalized
        (one_lt_absNorm_nnreal k w)).hom)
          ((w.valuation).normalized.restrict x) := by simp [normalizedValueGroupHom_restrict]
    _ = (∏ᶠ (w : Place k F), (↑(absNorm k) ^ w.degree) ^
        Multiplicative.toAdd (WithZero.unzero (hx0 w))) := by
      simp only [IsRankOneDiscrete.rankOne_hom_eq, MonoidWithZeroHom.coe_comp,
        Function.comp_apply, /-Valuation.foo-/]
      simp only [WithZeroMulInt.toNNReal, MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk, map_eq_zero,
        /-dif_neg (hx0 _)-/]
      simp only [MonoidWithZeroHom.coe_ofClass,
        IsRankOneDiscrete.valueGroup₀_equiv_withZeroMulInt_apply, map_eq_zero]
      simp_rw [← Valuation.foo] at hx0

      --simp_rw [if_neg hx0 _]
      sorry
    _ =  1 := by
      simp only [absNorm, Nat.cast_ite, Nat.cast_ofNat, ite_pow]
      split_ifs
      · sorry
      · sorry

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

/- TODO: `Algebra k w.valuationSubring ≠ Algebra k w.valuation.valuationSubring` is causing trouble.
-/
set_option backward.isDefEq.respectTransparency false in
theorem aux (n : ℝ≥0) (hx : x ≠ 0) :
    ∏ᶠ (w : Place k F), (n ^ w.degree) ^
      ((w.valuation).normalized x).log = 1 := by
  classical
  have : ∏ᶠ (w : Place k F), n ^ ((w.degree : ℤ) *
    ((w.valuation).normalized x).log) =
    n ^ ∑ᶠ (w : Place k F), ((w.degree : ℤ) *
    ((w.valuation).normalized x).log) := sorry
  have h0 := FunctionField.sum_normalized_additive_valuation_eq_zero k x hx
  simp_rw [← zpow_natCast]
  simp_rw [← zpow_mul]
  rw [this]
  simp only [Place.degree, Int.nsmul_eq_mul] at h0
  simp only [finsum_def, Function.support_mul, dite_eq_right_iff, pow_dite, zpow_zero] at h0 ⊢
  intro h
  have h' : Function.HasFiniteSupport fun (w : Place k F) ↦
    (w.degree : ℤ) * ((w.valuation).normalized x).log := sorry
  specialize h0 h'
  convert zpow_zero n
  sorry
  -- have hw (w : Place k F) : (w.valuation).valuationSubring = w.valuationSubring := by
  --   rw [ValuationSubring.valuationSubring_valuation]

  -- convert h0 using 2
  -- · congr
  --   ext x
  --   congr
  --   · sorry
  --   --simp? [ValuationSubring.valuationSubring_valuation]
  --   · unfold foo1
  --     grind
  -- · congr
  --   · rw [ValuationSubring.valuationSubring_valuation]
  --   · refine heq_of_eqRec_eq ?_ ?_
  --     · rw [ValuationSubring.valuationSubring_valuation]
  --     · simp only [_root_.foo, eq_mpr_eq_cast]
  --       sorry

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
        (one_lt_absNorm_nnreal k w)).hom.comp (w.valuation).normalizedValueGroupHom)
          ((w.valuation).restrict x) := by
      apply finprod_congr (fun _ ↦  by rw [IsRankOneDiscrete.rankOne_hom_eq_normalized])
    _ = ∏ᶠ (w : Place k F), ((IsRankOneDiscrete.rankOne (w.valuation).normalized
        (one_lt_absNorm_nnreal k w)).hom)
          ((w.valuation).normalized.restrict x) := by simp [normalizedValueGroupHom_restrict]
    _ = (∏ᶠ (w : Place k F), (↑(absNorm k) ^ w.degree) ^
        WithZero.log ((w.valuation).normalized x)) := by
      simp only [IsRankOneDiscrete.rankOne_hom_eq, MonoidWithZeroHom.coe_comp,
        Function.comp_apply /-, Valuation.foo-/]
      --simp_rw [Valuation.foo]
      simp only [WithZeroMulInt.toNNReal, MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk, map_eq_zero,
        /-dif_neg (hx0 _)-/]
      -- The rest will not be needed once `toNNReal` uses `log`.
      apply finprod_congr
      intro w
      --congr
      rw [← WithZero.exp_inj /-, WithZero.exp_log (by simp [hx])-/]
      simp [WithZero.exp]
      sorry
    _ = 1 := by
      simp only [absNorm, Nat.cast_ite, Nat.cast_ofNat, ite_pow]
      split_ifs <;> exact aux k _ hx



end norm

end ProductFormula
