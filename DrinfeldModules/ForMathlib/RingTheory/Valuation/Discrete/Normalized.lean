import Mathlib.RingTheory.Valuation.Discrete.Basic
import DrinfeldModules.ForMathlib.RingTheory.Valuation.Discrete.Equiv

set_option autoImplicit false
section Valuation.map

variable {R Γ₀ Γ'₀ : Type*} [Ring R] [LinearOrderedCommMonoidWithZero Γ₀]
  [LinearOrderedCommMonoidWithZero Γ'₀] (f : Γ₀ →*₀ Γ'₀) (hf : StrictMono ⇑f) (v : Valuation R Γ₀)

def Valuation.IsEquiv.map_self : v.IsEquiv (v.map f hf.monotone) := fun a b ↦ by
  aesop (add norm StrictMono.le_iff_le)

end Valuation.map

open WithZero Function

variable {A Γ : Type*} [CommRing A] [LinearOrderedCommGroupWithZero Γ]

open Valuation Valuation.IsRankOneDiscrete MonoidWithZeroHom

instance (v : Valuation A Γ) : IsOrderedMonoid (valueGroup v) where
  mul_le_mul_left a b hab c := IsOrderedMonoid.mul_le_mul_left (a : Γˣ) (b : Γˣ) hab c

/-- This is the restriction of `f` as a function taking values in `valueGroup₀ f`. -/
@[simps!]
def ValueGroup₀.restrict₀ (f : Valuation A Γ) : A →*₀ ValueGroup₀ f where
  toFun a :=
    if h : f a = 0 then 0 else (⟨Units.mk0 (f a) h, mem_valueGroup _ ⟨a, rfl⟩⟩ : valueGroup f)
  map_one' := by simp; rfl
  map_mul' := by
    intro a b
    simp only [map_mul, Units.mk0_mul, dite_mul, zero_mul]
    split_ifs with h hb ha
    any_goals rfl
    all_goals rw [mul_eq_zero] at h; tauto
  map_zero' := by simp

def Valuation.restrict (f : Valuation A Γ) : Valuation A (ValueGroup₀ f) where
  __ := ValueGroup₀.restrict₀ f
  map_add_le_max' x y := by
    obtain h | h := map_add' f x y
    · simp_all only [ValueGroup₀.restrict₀, ZeroHom.toFun_eq_coe, ZeroHom.coe_mk, le_sup_iff]
      split
      next h_1 => simp_all only [zero_le', or_self]
      next h_1 =>
        split
        next h_2 => simp_all only [le_zero_iff]
        next h_2 =>
          simp_all only [coe_le_coe, Subtype.mk_le_mk]
          split
          next h_3 =>
            simp_all only [le_zero_iff, coe_ne_zero, or_false]
            exact h
          next h_3 =>
            simp_all only [coe_le_coe, Subtype.mk_le_mk]
            apply Or.inl
            exact h
    · simp_all only [ValueGroup₀.restrict₀, ZeroHom.toFun_eq_coe, ZeroHom.coe_mk, le_sup_iff]
      split
      next h_1 => simp_all only [zero_le', or_self]
      next h_1 =>
        split
        next h_2 =>
          simp_all only [le_zero_iff, coe_ne_zero, false_or]
          split
          next h_3 => simp_all only [le_zero_iff]
          next h_3 =>
            simp_all only [coe_le_coe, Subtype.mk_le_mk]
            exact h
        next h_2 =>
          simp_all only [coe_le_coe, Subtype.mk_le_mk]
          split
          next h_3 => simp_all only [le_zero_iff]
          next h_3 =>
            simp_all only [coe_le_coe, Subtype.mk_le_mk]
            apply Or.inr
            exact h

theorem Valuation.IsEquiv.restrict (f : Valuation A Γ) : f.restrict.IsEquiv f := by
  intro a b
  unfold Valuation.restrict
  aesop

@[simp]
def MulZToZpowersHom {G : Type*} [Group G] (γ : G) :
    Multiplicative ℤ →* Subgroup.zpowers γ where
      toFun := fun m : Multiplicative ℤ ↦ (⟨γ ^ m.toAdd, by simp⟩ : Subgroup.zpowers γ)
      map_one' := by simp
      map_mul' a b := by simp [zpow_add]

noncomputable section

def MulZToZpowers {G : Type*} [Group G] (γ : G) (hc : Function.Injective fun (x : ℤ) => γ ^ x) :
    Multiplicative ℤ ≃* Subgroup.zpowers γ :=  by
  apply MulEquiv.ofBijective (MulZToZpowersHom γ)
  refine ⟨?_, ?_⟩
  · replace hc : Injective fun x : ℤ => (⟨γ ^ x, by simp⟩ : Subgroup.zpowers γ) := by
      intro a b hab
      simpa using hc (a₁ := a) (a₂ := b) (by simpa using hab)
    simpa only using (Equiv.injective_comp (Multiplicative.ofAdd (α := ℤ)) _).mpr hc
  · intro y
    obtain ⟨y, n, rfl⟩ := y
    use Multiplicative.ofAdd n
    simp

@[simp]
theorem MulZToZpowers_def {G : Type*} [Group G] (γ : G)
    (hc : Function.Injective fun (x : ℤ) => γ ^ x) (m : Multiplicative ℤ) :
    MulZToZpowers γ hc m = (⟨γ ^ m.toAdd, by simp⟩ : Subgroup.zpowers γ) := rfl

@[simp]
theorem MulZToZpowers_symm_def {G : Type*} [Group G] (γ : G)
    (hc : Function.Injective fun (x : ℤ) => γ ^ x) (m : Multiplicative ℤ) :
    MulZToZpowers γ hc m = γ ^ m.toAdd := rfl

open LinearOrderedCommGroupWithZero

theorem MulZToZpowers.strictMono {G : Type u_1} [CommGroup G] [LinearOrder G] [IsOrderedMonoid G]
    (γ : G) (hγ : 1 < γ) (hc : Function.Injective fun (x : ℤ) => γ ^ x) :
    StrictMono (MulZToZpowers γ hc) :=
  fun _ _ hab ↦ zpow_lt_zpow_right hγ hab

theorem Valuation.IsRankOneDiscrete.zpow_generator_injective (f : Valuation A Γ)
    [f.IsRankOneDiscrete] : Injective fun x : ℤ => (generator f)⁻¹ ^ x := by
  suffices Injective fun x : ℤ => (generator f : Γ) ^ x by
      intro a b hab
      rw [Units.ext_iff] at hab
      simpa using this (a₁ := a) (a₂ := b) (by simpa using hab)
  exact zpow_right_injective₀ (by simp) (by simp [generator_ne_one])

def Valuation.IsRankOneDiscrete.isEquivValueGroupZPowers (v : Valuation A Γ) [v.IsRankOneDiscrete] :
    valueGroup v ≃* Subgroup.zpowers (generator v)⁻¹ where
  toFun a := ⟨a, by simp [generator_zpowers_eq_valueGroup]⟩
  invFun a := ⟨a, by
    obtain ⟨a, ha⟩ := a
    simpa [← generator_zpowers_eq_valueGroup, Subgroup.zpowers_inv] using ha⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

def myIso (f : Valuation A Γ) [f.IsRankOneDiscrete] : (ValueGroup₀ f) ≃* ℤᵐ⁰ :=
  (MulEquiv.withZero ((isEquivValueGroupZPowers f).trans
    (MulZToZpowers _ (zpow_generator_injective f)).symm))

variable (v : Valuation A Γ) [v.IsRankOneDiscrete]

theorem myIso.strictMono : StrictMono (myIso v) := by
  unfold myIso
  intro a b hab
  simp
  apply WithZero.map'_strictMono
  · intro a b hab
    rw [← StrictMono.lt_iff_lt (MulZToZpowers.strictMono
      (generator v)⁻¹ (by simpa using generator_lt_one v) (zpow_generator_injective v))]
    simpa using hab
  · apply WithZero.map'_strictMono _ hab
    unfold isEquivValueGroupZPowers
    simp
    exact fun ⦃a b⦄ a_1 => a_1

-- Other option to fet the isomorphism.
section Iso2

instance {G : Type*} [Group G] (γ : G) : IsCyclic (Subgroup.zpowers γ) :=
  (Subgroup.isCyclic_iff_exists_zpowers_eq_top (Subgroup.zpowers γ)).mpr (by use γ)

theorem Valuation.IsRankOneDiscrete.card {G : Type*} [Group G] (γ : G)
    (hc : Function.Injective fun (x : ℤ) => γ ^ x) :
    Nat.card (Subgroup.zpowers γ) = 0 := by
  simpa using injective_zpow_iff_not_isOfFinOrder.mp hc

-- then use `zmodCyclicMulEquiv` but the definition is a bit annoying to use since there is
-- litle api about this defintion

end Iso2

def Valuation.normalized : Valuation A ℤᵐ⁰ :=
    v.restrict.map (myIso v) (myIso.strictMono v).monotone

instance [hnt : v.IsNontrivial] : v.normalized.IsNontrivial := by
  obtain ⟨a, ha⟩ := hnt
  use a
  simp [normalized, restrict]
  obtain ⟨h0, h1⟩ := ha
  refine ⟨h0, ?_⟩
  simp only [dif_neg h0]
  -- why doesn't `contrapose!` work????
  contrapose! h1

  rw [← WithZero.coe_one, WithZero.coe_inj, OneMemClass.one_def (valueGroup v)] at h1
  simpa [Units.ext_iff] using h1

instance : v.normalized.IsRankOneDiscrete := by sorry
  -- this follows from nontrivial (in mathlib or by importing the right file)

#check (normalized v)

variable {α : Type u_1} {β : Type u_2} [AddZeroClass α] [AddZeroClass β] in
@[simp] lemma map'_coe (f : (Multiplicative α) →* (Multiplicative β)) (x : α) : map' f (exp x) = exp (f x) := rfl

@[simp]
theorem MyIso_generator_eq :
    myIso v (WithZero.coe (⟨generator v, generator_mem_valueGroup v⟩)) = exp (-1 : ℤ) := by
  let hv := zpow_generator_injective v
  simp [-exp_neg, myIso, isEquivValueGroupZPowers]
  suffices (MulZToZpowers (generator v)⁻¹ hv)
    ((MulZToZpowers (generator v)⁻¹ hv).symm ⟨generator v, by simp⟩)
    = (MulZToZpowers (generator v)⁻¹ hv) (Multiplicative.ofAdd (-1 : ℤ)) by
      simp_all [-MulZToZpowers_def]; rfl
  simp

#check LinearOrderedCommGroup.Subgroup.genLTOne_unique

@[simp]
theorem Valuation.normalised_generator :
    generator (normalized v) = Units.mk0 (exp (-1 : ℤ)) (by simp) := by
  rw [← valueGroup_genLTOne_eq_generator]
  symm
  apply LinearOrderedCommGroup.Subgroup.genLTOne_unique
  · simp [Int.reduceNeg, -exp_neg, ← Units.val_lt_val]
    exact compareOfLessAndEq_eq_lt.mp rfl
  · simp
    -- ext x
    sorry --  Subgroup.zpowers (Units.mk0 (exp 1)⁻¹ _) = valueGroup v.normalized

attribute [-simp] exp_neg coe_inv in
attribute [local simp←] exp_neg in
theorem Valuation.normalised_isUniformizer {π : A} :
    v.normalized.IsUniformizer π ↔ v.IsUniformizer π := by
  simp only [Valuation.IsUniformizer.iff]--, normalized]
  constructor
  · intro h
    have : v.normalized π ≠ 0 := IsUniformizer.val_ne_zero h
    simp at h
    simp_all [normalized, restrict]
    suffices (myIso v).symm ((myIso v) ↑(⟨Units.mk0 (v π) (this),
      by refine mem_valueGroup v (by simp)⟩ : ↥(valueGroup v))) = (myIso v).symm (exp (-1)) by
        simp [myIso, isEquivValueGroupZPowers] at this
        rw [WithZero.exp] at this
        simpa [← SetLike.coe_eq_coe, Units.ext_iff] using this
    simp_all
  · intro h
    simp only [normalised_generator, Int.reduceNeg, exp_neg]
    have : v π ≠ 0 := IsUniformizer.val_ne_zero h
    simp_all [normalized, restrict]

theorem Valuation.IsEquiv.normalised_self (v : Valuation A Γ) [v.IsRankOneDiscrete] :
    v.IsEquiv v.normalized :=
  Valuation.IsEquiv.trans (Valuation.IsEquiv.restrict v).symm
    (Valuation.IsEquiv.map_self _ (myIso.strictMono v) v.restrict)

theorem exists_zpow_Uniformizer {K Γ₀ : Type*} [Field K]
    [LinearOrderedCommGroupWithZero Γ₀] {v : Valuation K Γ₀} [IsRankOneDiscrete v]
    {r : K} (hr : r ≠ 0) (x : Uniformizer v) :
    ∃ n : ℤ, ∃ u : (v.valuationSubring)ˣ, r = (x.1 ^ n) * u.1 := by
  obtain ⟨num, den, hd, rfl⟩ := IsFractionRing.div_surjective (A := v.valuationSubring) r
  have hnum : num ≠ 0 := fun h ↦ by simp [h] at hr
  have hden : den ≠ 0 := fun h ↦ by simp [h] at hr
  obtain ⟨n1, u1, h1⟩ := exists_pow_Uniformizer hnum x
  obtain ⟨n2, u2, h2⟩ := exists_pow_Uniformizer hden x
  have hu2 : ((u2 : v.valuationSubring) : K)⁻¹ = u2⁻¹ :=
    inv_eq_of_mul_eq_one_left (by norm_cast; simp)
  use ((n1 : ℤ) - n2), u1 * u2⁻¹
  simp only [ValuationSubring.algebraMap_apply, h1, SubmonoidClass.coe_pow, h2, div_eq_mul_inv,
    mul_inv_rev, hu2, zpow_sub₀ (Uniformizer.ne_zero x), zpow_natCast, Units.val_mul,
    MulMemClass.coe_mul]
  ring

theorem Valuation.IsEquiv.normalised_eq {K : Type*} [Field K] (v₁ : Valuation K Γ)
    {Γ₂ : Type*} [LinearOrderedCommGroupWithZero Γ₂] (v₂ : Valuation K Γ₂)
    [v₁.IsRankOneDiscrete] [v₂.IsRankOneDiscrete] (h : v₁.IsEquiv v₂) :
    v₁.normalized = v₂.normalized := by
  have : v₁.normalized.IsEquiv v₂.normalized :=
    (((IsEquiv.normalised_self v₁).symm).trans h).trans (normalised_self v₂)
  obtain ⟨m₁, m₂, hm₁, hm₂, heq⟩ := by rwa [isEquiv_iff] at this
  obtain ⟨π₁, hπ₁⟩ := exists_isUniformizer_of_isCyclic_of_nontrivial v₁
  have heq₁ := heq π₁
  simp_all [Valuation.normalised_isUniformizer]
  have : m₁ ∣ m₂ := by
    use - log (v₂.normalized ↑π₁)
    have : (exp m₂)⁻¹ = (exp (m₁ * (v₂.normalized ↑π₁).log)) := by
      rw [heq₁, ← smul_eq_mul, WithZero.exp_zsmul, WithZero.exp_log]
      rw [((Valuation.IsEquiv.normalised_self v₂).symm.trans h.symm).ne_zero]
      exact IsUniformizer.val_ne_zero hπ₁
    rw [← exp_neg m₂, exp_inj] at this
    grind
  obtain ⟨c, rfl⟩ := this
  replace heq₁ : (exp (c))⁻¹ = v₂.normalized ↑π₁ := by
    rw [← smul_eq_mul, WithZero.exp_zsmul, ← inv_zpow (exp c) m₁] at heq₁
    apply StrictMonoOn.injOn (zpow_left_strictMonoOn₀ hm₁) <;> aesop
  replace heq (r : K) : v₁.normalized r ^ (c) = v₂.normalized r := by
    apply StrictMonoOn.injOn (zpow_left_strictMonoOn₀ hm₁) <;> aesop (add norm zpow_mul')
  obtain ⟨π₂, hπ₂⟩ := exists_isUniformizer_of_isCyclic_of_nontrivial v₂
  have heq₂ := heq π₂
  have hπ₂' := by rw [← Valuation.normalised_isUniformizer] at hπ₂; exact hπ₂
  simp [ IsUniformizer.val hπ₂'] at heq₂
  rw [← exp_log ((((Valuation.IsEquiv.normalised_self v₁).symm.trans h).ne_zero).mpr
    (IsUniformizer.val_ne_zero hπ₂))] at heq₂
  simp [← exp_neg] at heq₂
  rw [Int.mul_eq_neg_one_iff_eq_one_or_neg_one] at heq₂
  obtain H | ⟨_, H⟩ := heq₂
  · aesop
  grind
