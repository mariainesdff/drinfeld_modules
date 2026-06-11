import DrinfeldModules.ForMathlib.Algebra.GroupWithZero.WithZero
import DrinfeldModules.ForMathlib.FieldTheory.IntermediateField.Adjoin.Defs
import DrinfeldModules.ForMathlib.NumberTheory.FunctionField.Rosen.PrimeDegreeFinite
import DrinfeldModules.ForMathlib.RingTheory.Adjoin.Polynomial.Transcendental
import DrinfeldModules.ForMathlib.RingTheory.DedekindDomain.ComapMaximalIdeal
import DrinfeldModules.ForMathlib.RingTheory.Valuation.Discrete.Normalized
import DrinfeldModules.FromFLT.DedekindDomain.IntegralClosure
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

variable (k : Type*) [Field k] {F : Type*} [Field F] [Algebra k F] (x : F)

variable (F) in
/--
A place over a base field `k` is a discrete valuation subring which contains its base field.
-/
@[ext] structure Place where
  valuationSubring : ValuationSubring F
  isDiscrete : IsDiscreteValuationRing valuationSubring
  isTrivialOn : valuationSubring.valuation.IsTrivialOn k

attribute [instance] Place.isDiscrete Place.isTrivialOn

variable {Fq} in
abbrev Place.valuation (w : Place k F) := w.valuationSubring.valuation

instance : CoeOut (Place k F) (ValuationSubring F) where
  coe p := p.valuationSubring

instance : CoeOut (Place k F) (Subring F) where
  coe p := p.valuationSubring.toSubring

instance (w : Place k F) : Algebra k w.valuationSubring := by
  apply ((algebraMap k F).codRestrict w.valuationSubring ?_).toAlgebra
  simp [← ValuationSubring.valuation_le_one_iff w.valuationSubring ((algebraMap k F) _)]

-- instance foo1 (w : Place k F) : Algebra k w.valuation.valuationSubring := by
--   letI hEquiv : w.valuationSubring ≃+* w.valuation.valuationSubring :=
--     .subringCongr (by grind [ValuationSubring.valuationSubring_valuation])
--   exact (hEquiv.toRingHom.comp (algebraMap k w.valuationSubring)).toAlgebra

instance (w : Place k F) : IsScalarTower k w.valuationSubring F :=
  .of_algebraMap_eq (congrFun rfl)

/-- The degree of a place. -/
abbrev Place.degree (w : Place k F) := Valuation.degree k w.valuationSubring

/-- Package a valuation subring with the three structural conditions into a `Place`. -/
@[simps]
def Place.ofValuationSubring (S : ValuationSubring F)
    [IsDiscreteValuationRing S] [S.valuation.IsTrivialOn k] : Place k F where
  valuationSubring := S
  isDiscrete := inferInstance
  isTrivialOn := inferInstance

-- TODO : PR
instance (S : ValuationSubring F) [IsDiscreteValuationRing S] :
    Valuation.IsRankOneDiscrete S.valuation := by
  apply Valuation.isRankOneDiscrete_of_isEquiv (hv := IsDiscreteValuationRing.isRankOneDiscrete S F)
  -- This part needs to be PRed
  rw [Valuation.isEquiv_iff_valuationSubring ((IsDiscreteValuationRing.maximalIdeal S).valuation F)
      S.valuation]
  apply ValuationSubring.toSubring_injective
  ext
  simp [← IsDiscreteValuationRing.map_algebraMap_eq_valuationSubring]

-- New content starts here:

open NNReal Valuation

open Classical in
def absNorm : ℕ := if Finite k then Nat.card k else 6

variable (S : ValuationSubring F) [IsDiscreteValuationRing S] [Algebra k S]

/-- The norm of a maximal ideal is `> 1` -/
lemma one_lt_absNorm :
    1 < (absNorm k) ^ (Valuation.degree k S) := by
  sorry

/-- The norm of a maximal ideal as an element of `ℝ≥0` is `> 1` -/
lemma one_lt_absNorm_nnreal :
    1 < ((absNorm k) ^ (Valuation.degree k S) : ℝ≥0) := mod_cast one_lt_absNorm k S

variable {k}

--TODO: open Place namespace, add `w` as variable
@[implicit_reducible]
def Place.rankOne (w : Place k F) : RankOne w.valuation :=
  IsRankOneDiscrete.rankOne w.valuation (one_lt_absNorm_nnreal k w.valuationSubring)

abbrev Place.norm (w : Place k F) : F → ℝ :=
  let := w.rankOne
  w.valuation.norm

end Place

section ProductFormula


variable (k : Type*) [Field k] {F : Type*} [Field F] [Algebra k F] [Algebra (RatFunc k) F]
  [FunctionField k F] [IsScalarTower k (RatFunc k) F] {x : F}

-- MI: I would suggest the name `FunctionField.prod_normalized_valuation_eq_one`
/-- **The product formula** for a function field `F` over `Fq`: for any non-zero `x : F`, the
product of `(|x|_w)^(deg w)` over all places of `F` (trivial on `Fq`) equals `1`. -/
theorem FunctionField.prod_normalized_valuation_eq_one (hx : x ≠ 0) :
    (∏ᶠ w : Place k F, (w.valuation.normalized x) ^ (w.degree k)) = 1 := by
  sorry

open WithZero in
theorem FunctionField.sum_normalized_additive_valuation_eq_zero (hx : x ≠ 0) :
    (∑ᶠ w : Place k F,  w.degree k • WithZero.log (w.valuation.normalized x)) = 0 := by
  rw [← exp_eq_one, ← FunctionField.prod_normalized_valuation_eq_one k hx, exp_finsum]
  exact finprod_congr (fun w ↦  by rw [exp_nsmul, exp_log (by simp [hx])])

section norm

open IntermediateField NNReal Valuation

theorem FunctionField.prod_norm_eq_one' (hx : x ≠ 0) : (∏ᶠ w : Place k F, w.norm x) = 1 := by
  have h := FunctionField.prod_normalized_valuation_eq_one k hx
  have hx0 (w : Place k F) : (Place.valuation k w).normalized x ≠ 0 := sorry
  simp only [Place.degree] at h
  let (w : Place k F) := w.rankOne
  simp only [Place.norm, norm_def, ← NNReal.coe_one]
  have : ∏ᶠ (w : Place k F),
    ((RankOne.hom (Place.valuation k w)) ((Place.valuation k w).restrict x) : ℝ) =
      ∏ᶠ (w : Place k F), ((RankOne.hom (Place.valuation k w))
        ((Place.valuation k w).restrict x)) := by sorry
  rw [this, coe_inj]
  calc
    _ = ∏ᶠ (w : Place k F), ((IsRankOneDiscrete.rankOne (w.valuation k).normalized
        (one_lt_absNorm_nnreal k w.valuationSubring)).hom.comp (w.valuation k).normalizedValueGroupHom)
          ((w.valuation k).restrict x) := by
      apply finprod_congr (fun _ ↦  by rw [IsRankOneDiscrete.rankOne_hom_eq_normalized])
    _ = ∏ᶠ (w : Place k F), ((IsRankOneDiscrete.rankOne (w.valuation k).normalized
        (one_lt_absNorm_nnreal k w.valuationSubring)).hom)
          ((w.valuation k).normalized.restrict x) := by simp [normalizedValueGroupHom_restrict]
    _ = (∏ᶠ (w : Place k F), (↑(absNorm k) ^ degree k w.valuationSubring) ^
        Multiplicative.toAdd (WithZero.unzero (hx0 w))) := by
      simp only [IsRankOneDiscrete.rankOne_hom_eq, MonoidWithZeroHom.coe_comp,
        MonoidWithZeroHom.coe_coe, Function.comp_apply, Valuation.foo]
      simp only [WithZeroMulInt.toNNReal, MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk, map_eq_zero,
        dif_neg (hx0 _)]
    _ =  1 := by
      simp only [absNorm, Nat.cast_ite, Nat.cast_ofNat, ite_pow]
      split_ifs
      · sorry
      · sorry

/- TODO: `Algebra k w.valuationSubring ≠ Algebra k w.valuation.valuationSubring` is causing trouble.
-/
set_option backward.isDefEq.respectTransparency false in
theorem aux (n : ℝ≥0) (hx : x ≠ 0) :
    ∏ᶠ (w : Place k F), (n ^ degree k w.valuationSubring) ^
      ((Place.valuation k w).normalized x).log = 1 := by
  classical
  have : ∏ᶠ (w : Place k F), n ^ ((degree k w.valuationSubring : ℤ) *
    ((Place.valuation k w).normalized x).log) =
    n ^ ∑ᶠ (w : Place k F), ((degree k w.valuationSubring : ℤ) *
    ((Place.valuation k w).normalized x).log) := sorry
  have h0 := FunctionField.sum_normalized_additive_valuation_eq_zero k hx
  simp_rw [← zpow_natCast]
  simp_rw [← zpow_mul]
  rw [this]
  simp only [Place.degree, Int.nsmul_eq_mul] at h0
  simp only [finsum_def, Function.support_mul, dite_eq_right_iff, pow_dite, zpow_zero] at h0 ⊢
  intro h
  have h' : Function.HasFiniteSupport fun (w : Place k F) ↦
    (degree k w.valuationSubring : ℤ) * ((Place.valuation k w).normalized x).log := sorry
  specialize h0 h'
  convert zpow_zero n
  -- have hw (w : Place k F) : (Place.valuation k w).valuationSubring = w.valuationSubring := by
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


--set_option backward.isDefEq.respectTransparency false in
-- TODO: use `log` in `WithZeroMulInt.toNNReal` in Mathlib.
theorem FunctionField.prod_norm_eq_one (hx : x ≠ 0) : (∏ᶠ w : Place k F, w.norm x) = 1 := by
  have h := FunctionField.prod_normalized_valuation_eq_one k hx
  have hx0 (w : Place k F) : (Place.valuation k w).normalized x ≠ 0 := by simp [hx]
  simp only [Place.degree] at h
  let (w : Place k F) := w.rankOne
  simp only [Place.norm, norm_def, ← NNReal.coe_one]
  have : ∏ᶠ (w : Place k F),
    ((RankOne.hom (Place.valuation k w)) ((Place.valuation k w).restrict x) : ℝ) =
      ∏ᶠ (w : Place k F), ((RankOne.hom (Place.valuation k w))
        ((Place.valuation k w).restrict x)) := by
    sorry
  rw [this, coe_inj]
  calc
    _ = ∏ᶠ (w : Place k F), ((IsRankOneDiscrete.rankOne (w.valuation k).normalized
        (one_lt_absNorm_nnreal k w.valuationSubring)).hom.comp (w.valuation k).normalizedValueGroupHom)
          ((w.valuation k).restrict x) := by
      apply finprod_congr (fun _ ↦  by rw [IsRankOneDiscrete.rankOne_hom_eq_normalized])
    _ = ∏ᶠ (w : Place k F), ((IsRankOneDiscrete.rankOne (w.valuation k).normalized
        (one_lt_absNorm_nnreal k w.valuationSubring)).hom)
          ((w.valuation k).normalized.restrict x) := by simp [normalizedValueGroupHom_restrict]
    _ = (∏ᶠ (w : Place k F), (↑(absNorm k) ^ degree k w.valuationSubring) ^
        WithZero.log ((Place.valuation k w).normalized x)) := by
      simp only [IsRankOneDiscrete.rankOne_hom_eq, MonoidWithZeroHom.coe_comp,
        MonoidWithZeroHom.coe_coe, Function.comp_apply, Valuation.foo]
      simp only [WithZeroMulInt.toNNReal, MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk, map_eq_zero,
        dif_neg (hx0 _)]
      -- The rest will not be needed once `toNNReal` uses `log`.
      apply finprod_congr
      intro w
      congr
      rw [← WithZero.exp_inj, WithZero.exp_log (by simp [hx])]
      simp [WithZero.exp]
    _ =  1 := by
      simp only [absNorm, Nat.cast_ite, Nat.cast_ofNat, ite_pow]
      split_ifs <;> exact aux k _ hx

end norm

end ProductFormula
