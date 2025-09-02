-- /-
-- Copyright (c) 2024 María Inés de Frutos Fernández. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: María Inés de Frutos Fernández, Xavier Généreux
-- -/
-- import Mathlib.Algebra.SkewMonoidAlgebra.Basic
-- import Mathlib.Algebra.Algebra.Equiv
-- import Mathlib.Algebra.Algebra.NonUnitalHom
-- import Mathlib.Data.Finsupp.Basic
-- import Mathlib.LinearAlgebra.FreeModule.Basic
-- import Mathlib.Logic.Function.Basic
-- import Mathlib.Algebra.Group.Pointwise.Finset.Basic -- Note: this is needed for the support


-- set_option autoImplicit false -- DO NOT DELETE BEFORE PRing


-- /-!

-- This file presents a skewed version of `Mathlib.Algebra.MonoidAlgebra.Basic`.

-- We define `SkewMonoidAlgebra k G` attached with a skewed convolution product.
-- Here, the product of two elements `f g : SkewMonoidAlgebra k G` is the finitely supported
-- function whose value at `a` is the sum of `f x * (x • g y)` over all pairs `x, y`
-- such that `x * y = a`.

-- The associativity of the skewed multiplication depends on the `[MulSemiringAction G k]` instance.
-- In particular, this means that unlike in `Mathlib.Algebra.MonoidAlgebra.Basic`, `G` will
-- need to be a monoid for most of our uses.

-- TODO: Add lemmas that show `IsSMulRegular.skewMonoidAlgebra` and
-- `IsSMulRegular.skewMonoidAlgebra_iff` as a consequence of
-- `SkewMonoidAlgebra.Module.free` and that this property is preserved under
-- a LinearEquiv. (See #10541 for discussion)
-- -/

-- namespace Function
-- namespace Injective

-- variable {M₁ : Type*} {M₂ : Type*} [Mul M₁]

-- /-- A type endowed with `*` has left cancellative multiplication, if it admits
-- an injective map that preserves `*` to a type with left cancellative multiplication.
-- See note [reducible non-instances]. -/
-- @[to_additive isLeftCancelAdd "A type endowed with `+` has left
-- cancellative addition, if it admits an injective map that preserves `+` to a type with
-- left cancellative addition."]
-- theorem isLeftCancelMul [Mul M₂] [IsLeftCancelMul M₂]
--     (f : M₁ → M₂) (hf : Injective f) (mul : ∀ x y, f (x * y) = f x * f y) : IsLeftCancelMul M₁ :=
--   { mul_left_cancel x y z H := hf <| (mul_right_inj (f x)).1 <| by rw [← mul, ← mul, H] }

-- /-- A type endowed with `*` has right cancellative multiplication, if it admits
-- an injective map that preserves `*` to a type with right cancellative multiplication.
-- See note [reducible non-instances]. -/
-- @[to_additive isRightCancelAdd "A type endowed with `+` has right
-- cancellative addition, if it admits an injective map that preserves `+` to a type with
-- right cancellative addition."]
-- theorem isRightCancelMul [Mul M₂] [IsRightCancelMul M₂]
--     (f : M₁ → M₂) (hf : Injective f) (mul : ∀ x y, f (x * y) = f x * f y) : IsRightCancelMul M₁ :=
--   { mul_right_cancel x y z H := hf <| (mul_left_inj (f y)).1 <| by rw [← mul, ← mul, H] }

-- /-- A type endowed with `*` has cancellative multiplication, if it admits an injective map that
-- preserves `*` to a type with cancellative multiplication. See note [reducible non-instances]. -/
-- @[to_additive isCancelAdd "A type endowed with `+` has
-- cancellative addition, if it admits an injective map that preserves `+` to a type with
-- cancellative addition."]
-- theorem isCancelMul [Mul M₂] [IsCancelMul M₂]
--     (f : M₁ → M₂) (hf : Injective f) (mul : ∀ x y, f (x * y) = f x * f y) : IsCancelMul M₁ :=
--   { hf.isLeftCancelMul f mul, hf.isRightCancelMul f mul with }

-- end Injective
-- end Function

-- noncomputable section

-- open Function hiding Commute
-- namespace SkewMonoidAlgebra

-- universe u₁ u₂

-- variable {k : Type u₁} {G : Type u₂} {H : Type*} {R : Type*}

-- section AddCommMonoid

-- variable [AddCommMonoid k]

-- instance isCancelAdd [IsCancelAdd k] : IsCancelAdd (SkewMonoidAlgebra k G) :=
--   Function.Injective.isCancelAdd toFinsupp toFinsupp_injective toFinsupp_add

-- section Single

-- theorem toFinsupp_single' : single = (fun (a : G) (b : k) ↦ ofFinsupp (Finsupp.single a b)) := rfl

-- theorem single_left_inj {a a' : G} {b : k} (h : b ≠ 0) : single a b = single a' b ↔ a = a' := by
--   rw [← toFinsupp_inj]
--   exact Finsupp.single_left_inj h

-- theorem support_single_ne_zero {b : k} (a : G) (h : b ≠ 0) : (single a b).support = {a} := by
--   rw [single, support, Finsupp.support_single_ne_zero _ h]

-- theorem support_single_subset {a : G} {b : k} : (single a b).support ⊆ {a} := by
--   rw [single, support]
--   exact Finsupp.support_single_subset

-- end Single

-- section sum

-- theorem support_sum {k' G' : Type*} [DecidableEq G'] [AddCommMonoid k'] {f : SkewMonoidAlgebra k G}
--     {g : G → k → SkewMonoidAlgebra k' G'} :
--     (f.sum g).support ⊆ f.support.biUnion fun a => (g a (f.coeff a)).support := by
--   simp_rw [support, toFinsupp_sum']
--   apply Finsupp.support_sum

-- end sum

-- end AddCommMonoid

-- section AddCommGroup

-- variable [AddCommGroup k]

-- theorem support_neg (p : SkewMonoidAlgebra k G) : (-p).support = p.support := by
--   rw [support, toFinsupp_neg, Finsupp.support_neg]
--   rfl

-- end AddCommGroup

-- /-! #### Derived instances -/

-- section MiscTheorems

-- variable [Semiring k]

-- theorem coeff_mul [DecidableEq G] [Monoid G] [MulSemiringAction G k] (f g : SkewMonoidAlgebra k G)
--     (x : G) : (f * g).coeff x = f.sum fun a₁ b₁ => g.sum fun a₂ b₂ =>
--       if a₁ * a₂ = x then b₁ * a₁ • b₂ else 0 := by
--   rw [mul_def, coeff_sum]; congr; ext
--   rw [coeff_sum]; congr; ext
--   exact coeff_single_apply

-- /-Note : This might need to be moved to a `support` file like for `MonoidAlgebra`-/
-- section support_mul

-- variable [Monoid G] [MulSemiringAction G k]

-- open scoped Pointwise

-- open Finset Finsupp in
-- theorem support_mul [DecidableEq G] (a b : SkewMonoidAlgebra k G) :
--     (a * b).support ⊆ a.support * b.support := by
--   rw [mul_def]
--   exact support_sum.trans <| biUnion_subset.2 fun _x hx ↦
--     support_sum.trans <| biUnion_subset.2 fun _y hy ↦
--       support_single_subset.trans <| singleton_subset_iff.2 <| mem_image₂_of_mem hx hy

-- end support_mul

-- open BigOperators

-- theorem coeff_mul_antidiagonal [Monoid G] (f g : SkewMonoidAlgebra k G) [MulSemiringAction G k]
--     (x : G) (s : Finset (G × G)) (hs : ∀ {p : G × G}, p ∈ s ↔ p.1 * p.2 = x) :
--     (f * g).coeff x = ∑ p ∈ s, f.coeff p.1 * p.1 • g.coeff p.2 := by
--   classical
--   let F : G × G → k := fun p => if p.1 * p.2 = x then f.coeff p.1 * p.1 • g.coeff p.2 else 0
--   calc
--     (f * g).coeff x = ∑ a₁ ∈ f.support, ∑ a₂ ∈ g.support, F (a₁, a₂) := coeff_mul f g x
--     _ = ∑ p ∈ f.support ×ˢ g.support, F p := by rw [← Finset.sum_product _ _ _]
--     _ = ∑ p ∈ (f.support ×ˢ g.support).filter fun p : G × G => p.1 * p.2 = x,
--       f.coeff p.1 * p.1 • g.coeff p.2 := (Finset.sum_filter _ _).symm
--     _ = ∑ p ∈ s.filter fun p : G × G => p.1 ∈ f.support ∧ p.2 ∈ g.support,
--       f.coeff p.1 * p.1 • g.coeff p.2 :=
--       (Finset.sum_congr (by ext; simp [Finset.mem_filter, Finset.mem_product, hs, and_comm])
--         fun _ _ => rfl)
--     _ = ∑ p ∈ s, f.coeff p.1 * p.1 • g.coeff p.2 :=
--       Finset.sum_subset (Finset.filter_subset _ _) fun p hps hp => by
--         simp only [Finset.mem_filter, mem_support_iff, not_and, Classical.not_not] at hp ⊢
--         by_cases h1 : f.coeff p.1 = 0
--         · rw [h1, zero_mul]
--         · rw [hp hps h1, smul_zero, mul_zero]

-- @[simp]
-- theorem single_mul_single [Monoid G] [MulSemiringAction G k] {a₁ a₂ : G} {b₁ b₂ : k} :
--     (single a₁ b₁) * (single a₂ b₂) = single (a₁ * a₂) (b₁ * a₁ • b₂) :=
--   (sum_single_index (by simp [zero_mul, single_zero, sum_zero])).trans
--     (sum_single_index (by simp [smul_zero, mul_zero, single_zero]))

-- /-- Like `mapDomain_zero`, but for the `1` we define in this file -/
-- theorem mapDomain_one {α : Type*} {β : Type*} {α₂ : Type*} [Semiring β] [Monoid α] [Monoid α₂]
--     {F : Type*} [FunLike F α α₂] [MonoidHomClass F α α₂] (f : F) :
--     (mapDomain f (1 : SkewMonoidAlgebra β α) : SkewMonoidAlgebra β α₂) =
--       (1 : SkewMonoidAlgebra β α₂) := by
--   simp_rw [one_def, mapDomain_single, map_one]

-- /- Like `mapDomain_add`, but for the skewed convolutive multiplication we define in this
--   file. This theorem holds assuming that `(hf : ∀ (a : α) (x : β), a • x = (f a) • x)`. -/
-- theorem mapDomain_mul {α : Type*} {β : Type*} {α₂ : Type*} [Semiring β] [Monoid α]
--     [MulSemiringAction α β] [Monoid α₂] [MulSemiringAction α₂ β]
--     {F : Type*} [FunLike F α α₂] [MulHomClass F α α₂] {f : F} (x y : SkewMonoidAlgebra β α)
--     (hf : ∀ (a : α) (x : β), a • x = (f a) • x) :
--     mapDomain f (x * y) = mapDomain f x * mapDomain f y := by
--   rw [mul_def, map_sum]
--   have : (sum x fun a b => sum y fun a₂ b₂ => mapDomain (↑f) (single (a * a₂) (b * a • b₂))) =
--       sum (mapDomain (↑f) x) fun a₁ b₁ =>
--         sum (mapDomain (↑f) y) fun a₂ b₂ => single (a₁ * a₂) (b₁ * a₁ • b₂) := by
--     simp_rw [mapDomain_single, map_mul]
--     rw [sum_mapDomain_index (by simp) (by simp [add_mul, single_add, sum_add])]
--     congr
--     ext a b c
--     rw [sum_mapDomain_index (by simp) (by simp [smul_add, mul_add, single_add])]
--     simp_rw [hf]
--   convert this using 4
--   rw [map_sum]

-- variable (k G)

-- /-- The embedding of a monoid into its skew monoid algebra. -/
-- def of [Monoid G] [MulSemiringAction G k] : G →* SkewMonoidAlgebra k G where
--   toFun a      := single a 1
--   map_one'     := rfl
--   map_mul' a b := by simp


-- @[simp]
-- lemma of_apply [Monoid G] [MulSemiringAction G k] (a : G) : (of k G) a = single a 1 := by
--   simp [of, MonoidHom.coe_mk, OneHom.coe_mk]

-- theorem smul_of [Monoid G] [MulSemiringAction G k] (g : G) (r : k) : r • of k G g = single g r := by
--   rw [of_apply, smul_single, smul_eq_mul, mul_one]

-- theorem of_injective [Monoid G] [MulSemiringAction G k] [Nontrivial k] :
--     Function.Injective (of k G) := fun a b h => by
--   simp_rw [of_apply, ← toFinsupp_inj] at h
--   simpa using (Finsupp.single_eq_single_iff _ _ _ _).mp h

-- variable {k} {G}

-- theorem coeff_mul_single_aux [Monoid G] [MulSemiringAction G k] (f : SkewMonoidAlgebra k G) {r : k}
--     {x y z : G} (H : ∀ a, a * x = z ↔ a = y) : (f * single x r).coeff z = f.coeff y * y • r := by
--   classical
--   have A : ∀ a₁ b₁, ((single x r).sum fun a₂ b₂ => ite (a₁ * a₂ = z) (b₁ * a₁ • b₂) 0) =
--       ite (a₁ * x = z) (b₁ * a₁ • r) 0 :=
--     fun a₁ b₁ => sum_single_index <| by simp
--   calc
--     (HMul.hMul (β := SkewMonoidAlgebra k G) f (single x r)).coeff z =
--         sum f fun a b => if a = y then b * y • r else 0 := by simp [coeff_mul, A, H, sum_ite_eq']
--     _ = if y ∈ f.support then f.coeff y * y • r else 0 := (f.support.sum_ite_eq' _ _)
--     _ = f.coeff y * y • r := by
--       split_ifs with h <;> simp [support] at h <;> simp [h]

-- theorem coeff_mul_single_one [Monoid G] [MulSemiringAction G k] (f : SkewMonoidAlgebra k G) (r : k)
--     (x : G) : (HMul.hMul (β := SkewMonoidAlgebra k G) f (single 1 r)).coeff x = f.coeff x * x • r :=
--   f.coeff_mul_single_aux fun a => by rw [mul_one]

-- theorem coeff_mul_single_of_not_exists_mul [Monoid G] [MulSemiringAction G k] (r : k) {g g' : G}
--     (x : SkewMonoidAlgebra k G) (h : ¬∃ d, g' = d * g) : (x * single g r).coeff g' = 0 := by
--   classical
--   simp only [coeff_mul, smul_zero, mul_zero, ite_self, sum_single_index]
--   apply Finset.sum_eq_zero
--   simp_rw [ite_eq_right_iff]
--   rintro _ _ rfl
--   exact absurd ⟨_, rfl⟩ h

-- theorem coeff_single_mul_aux [Monoid G] [MulSemiringAction G k] (f : SkewMonoidAlgebra k G) {r : k}
--     {x y z : G} (H : ∀ a, x * a = y ↔ a = z) : (single x r * f).coeff y = r * x • f.coeff z := by
--   classical
--   have : (f.sum fun a b => ite (x * a = y) (0 * x • b) 0) = 0 := by
--     simp [zero_mul, ite_self,sum_zero]
--   calc
--     (HMul.hMul (α := SkewMonoidAlgebra k G) (single x r) f).coeff y =
--         sum f fun a b => ite (x * a = y) (r * x • b) 0 :=
--       (coeff_mul _ _ _).trans <| sum_single_index this
--     _ = f.sum fun a b => ite (a = z) (r * x • b) 0 := by simp [H]
--     _ = if z ∈ f.support then r * x • f.coeff z else 0 := (f.support.sum_ite_eq' _ _)
--     _ = _ := by split_ifs with h <;> simp [support] at h <;> simp [h]

-- theorem coeff_single_one_mul [Monoid G] [MulSemiringAction G k] (f : SkewMonoidAlgebra k G) (r : k)
--     (x : G) : (single (1 : G) r * f).coeff x = r * f.coeff x := by
--   rw [coeff_single_mul_aux, one_smul]
--   simp [one_mul]

-- theorem coeff_single_mul_of_not_exists_mul [Monoid G] [MulSemiringAction G k] (r : k) {g g' : G}
--     (x : SkewMonoidAlgebra k G) (h : ¬∃ d, g' = g * d) : (single g r * x).coeff g' = 0 := by
--   classical
--   rw [coeff_mul, sum_single_index]
--   · apply Finset.sum_eq_zero
--     simp_rw [ite_eq_right_iff]
--     rintro g'' _hg'' rfl
--     exact absurd ⟨_, rfl⟩ h
--   · simp [zero_mul, ite_self, sum_zero]

-- end MiscTheorems

-- section AddHom

-- variable [AddCommMonoid k]

-- /-- `single` as an `AddMonoidHom`.

-- See `lsingle` for the stronger version as a linear map. -/
-- @[simps]
-- def singleAddHom (a : G) : k →+ SkewMonoidAlgebra k G where
--   toFun := single a
--   map_zero' := single_zero a
--   map_add' _ := single_add a _

-- @[ext high]
-- theorem addHom_ext' {N : Type*} [AddZeroClass N] ⦃f g : SkewMonoidAlgebra k G →+ N⦄
--     (H : ∀ x, f.comp (singleAddHom x) = g.comp (singleAddHom x)) : f = g :=
--   addHom_ext fun x => DFunLike.congr_fun (H x)

-- end AddHom

-- /-! #### Non-unital, non-associative algebra structure -/

-- section NonUnitalNonAssocAlgebra

-- variable [Semiring k]

-- theorem liftNC_smul [MulOneClass G] {R : Type*} [Semiring R] (f : k →+* R) (g : G →* R) (c : k)
--     (φ : SkewMonoidAlgebra k G) :
--     liftNC (f : k →+ R) g (c • φ) = f c * liftNC (f : k →+ R) g φ := by
--   suffices this :
--     (liftNC ↑f g).comp (smulAddHom k (SkewMonoidAlgebra k G) c) =
--       (AddMonoidHom.mulLeft (f c)).comp (liftNC ↑f g) by exact DFunLike.congr_fun this φ
--   refine addHom_ext' fun a => AddMonoidHom.ext fun b => ?_
--   simp only [AddMonoidHom.coe_comp, Function.comp_apply, singleAddHom_apply, smulAddHom_apply,
--     smul_single, smul_eq_mul, AddMonoidHom.coe_mulLeft]
--   simp [liftNC_single, liftNC_single, AddMonoidHom.coe_coe, map_mul, mul_assoc]

-- variable (k) (G) [Monoid G] [MulSemiringAction G k]

-- instance isScalarTower_self [IsScalarTower k k k] :
--     IsScalarTower k (SkewMonoidAlgebra k G) (SkewMonoidAlgebra k G) :=
--   ⟨fun t a b => by
--     classical
--     simp only [smul_eq_mul]
--     refine Eq.trans (sum_smul_index' (g := a) (b := t) ?_) ?_ <;>
--       simp only [← smul_sum, smul_mul_assoc, ← smul_single,
--         zero_mul, imp_true_iff, sum_zero, single_zero]; rfl⟩

-- end NonUnitalNonAssocAlgebra

-- section DistribMulActionHom

-- variable [Semiring R] {M N : Type*} [AddCommMonoid M] [AddCommMonoid N]

-- /-- `single` as a `DistribMulActionSemiHom`.

-- See also `lsingle` for the version as a linear map. -/
-- @[simps]
-- def DistribMulActionHom.single [DistribMulAction R M] {α : Type*} (a : α) :
--     M →+[R] SkewMonoidAlgebra M α where
--   __ := singleAddHom a
--   map_smul' k m := by simp [singleAddHom, smul_single, MonoidHom.id_apply]

-- theorem distribMulActionHom_ext [DistribMulAction R M] [DistribMulAction R N] {α : Type*}
--     {f g : SkewMonoidAlgebra M α →+[R] N}
--     (h : ∀ (a : α) (m : M), f (single a m) = g (single a m)) : f = g :=
--   DistribMulActionHom.toAddMonoidHom_injective <| addHom_ext h

-- /-- See note [partially-applied ext lemmas]. -/
-- @[ext]
-- theorem distribMulActionHom_ext' [DistribMulAction R M] [DistribMulAction R N] {α : Type*}
--     {f g : SkewMonoidAlgebra M α →+[R] N}
--     (h : ∀ a : α, f.comp (DistribMulActionHom.single a) = g.comp (DistribMulActionHom.single a)) :
--     f = g :=
--   distribMulActionHom_ext fun a => DistribMulActionHom.congr_fun (h a)

-- /-- Interpret `single a` as a linear map. -/
-- def lsingle {α : Type*} (a : α) [Module R M] : M →ₗ[R] (SkewMonoidAlgebra M α) where
--   __ := singleAddHom a
--   map_smul' _ _ := (smul_single _ _ _).symm

-- /-- Two `R`-linear maps from `SkewMonoidAlgebra M α` which agree on each `single x y`
--   agree everywhere. -/
-- theorem lhom_ext {α : Type*} [Module R M] [Module R N] ⦃φ ψ : SkewMonoidAlgebra M α →ₗ[R] N⦄
--     (h : ∀ a b, φ (single a b) = ψ (single a b)) : φ = ψ :=
--   LinearMap.toAddMonoidHom_injective <| addHom_ext h

-- @[ext high]
-- theorem lhom_ext' {α : Type*} [Module R M] [Module R N] ⦃φ ψ : SkewMonoidAlgebra M α →ₗ[R] N⦄
--     (h : ∀ a, φ.comp (lsingle a) = ψ.comp (lsingle a)) : φ = ψ :=
--   lhom_ext fun a => LinearMap.congr_fun (h a)

-- variable {A : Type*} [NonUnitalNonAssocSemiring A] [Semiring k] [Monoid G] [MulSemiringAction G k]

-- /-- A non_unital `k`-algebra homomorphism from `SkewMonoidAlgebra k G` is uniquely defined by its
-- values on the functions `single a 1`. -/
-- theorem nonUnitalAlgHom_ext [DistribMulAction k A] {φ₁ φ₂ : SkewMonoidAlgebra k G →ₙₐ[k] A}
--     (h : ∀ x, φ₁ (single x 1) = φ₂ (single x 1)) : φ₁ = φ₂ := by
--   apply NonUnitalAlgHom.to_distribMulActionHom_injective
--   apply distribMulActionHom_ext'
--   intro a
--   ext
--   simp [DistribMulActionHom.comp_apply, NonUnitalAlgHom.coe_to_distribMulActionHom,
--     DistribMulActionHom.single_toFun, ZeroHom.toFun_eq_coe, AddMonoidHom.toZeroHom_coe,
--     singleAddHom_apply, h]

-- /-- See note [partially-applied ext lemmas]. -/
-- @[ext high]
-- theorem nonUnitalAlgHom_ext' [DistribMulAction k A] {φ₁ φ₂ : SkewMonoidAlgebra k G →ₙₐ[k] A}
--     (h : φ₁.toMulHom.comp (of k G).toMulHom = φ₂.toMulHom.comp (of k G).toMulHom) : φ₁ = φ₂ :=
--   nonUnitalAlgHom_ext <| DFunLike.congr_fun h

-- end DistribMulActionHom

-- /-! #### Algebra structure -/

-- section Algebra

-- variable [Monoid G]

-- section Semiring

-- variable [Semiring k] [MulSemiringAction G k]

-- /-- `single 1` as a `RingHom` -/
-- def singleOneRingHom : k →+* SkewMonoidAlgebra k G where
--   __ := singleAddHom 1
--   map_one' := rfl
--   map_mul' x y := by simp [ZeroHom.toFun_eq_coe, AddMonoidHom.toZeroHom_coe, singleAddHom_apply,
--     single_mul_single, mul_one, one_smul]

-- /-- If f : G → H is a multiplicative homomorphism between two monoids and
--   `∀ (a : G) (x : k), a • x = (f a) • x`, then `mapDomain f` is a ring homomorphism
--   between their skew monoid algebras. -/
-- def mapDomainRingHom {H F : Type*} [Monoid H] [FunLike F G H] [MonoidHomClass F G H]
--     [MulSemiringAction H k] {f : F} (hf : ∀ (a : G) (x : k), a • x = (f a) • x) :
--     SkewMonoidAlgebra k G →+* SkewMonoidAlgebra k H where
--   __ := (mapDomain f : SkewMonoidAlgebra k G →+ SkewMonoidAlgebra k H)
--   map_one' := mapDomain_one f
--   map_mul' x y := mapDomain_mul x y hf

-- /-- If two ring homomorphisms from `SkewMonoidAlgebra k G` are equal on all `single a 1`
-- and `single 1 b`, then they are equal. -/
-- theorem ringHom_ext {f g : SkewMonoidAlgebra k G →+* k} (h₁ : ∀ b, f (single 1 b) = g (single 1 b))
--     (h_of : ∀ a, f (single a 1) = g (single a 1)) : f = g :=
--   have {a : G} {b₁ b₂ : k} : (single 1 b₁) * (single a b₂) = single a (b₁ * b₂) := by
--     simp [single_mul_single, one_mul, one_smul]
--   RingHom.coe_addMonoidHom_injective <|
--     addHom_ext fun a b => by rw [← mul_one b, ← this, AddMonoidHom.coe_coe f,
--       AddMonoidHom.coe_coe g, f.map_mul, g.map_mul, h₁, h_of]

-- /-- If two ring homomorphisms from `SkewMonoidAlgebra k G` are equal on all `single a 1`
-- and `single 1 b`, then they are equal.

-- See note [partially-applied ext lemmas]. -/
-- @[ext high]
-- theorem ringHom_ext' {f g : SkewMonoidAlgebra k G →+* k}
--     (h₁ : f.comp singleOneRingHom = g.comp singleOneRingHom)
--     (h_of : (f : SkewMonoidAlgebra k G →* k).comp (of k G) =
--       (g : SkewMonoidAlgebra k G →* k).comp (of k G)) : f = g :=
--   ringHom_ext (RingHom.congr_fun h₁) (DFunLike.congr_fun h_of)

-- end Semiring

-- section CommSemiring

-- variable [CommSemiring k]

-- /-- The instance `Algebra k (SkewMonoidAlgebra A G)` whenever we have `Algebra k A`.
--   In particular this provides the instance `Algebra k (SkewMonoidAlgebra k G)`.
--   This requires `SmulTrivAction G k A`. -/
-- instance algebra {A : Type*} [Semiring A] [MulSemiringAction G A] [Algebra k A]
--     [SMulCommClass G k A] : Algebra k (SkewMonoidAlgebra A G) where
--   algebraMap := singleOneRingHom.comp (algebraMap k A)
--   smul_def' r a := by
--     simp only [RingHom.coe_comp, comp_apply]
--     ext
--     simp [coeff_smul, Algebra.smul_def, singleOneRingHom, singleAddHom, ZeroHom.toFun_eq_coe,
--       ZeroHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, coeff_single_one_mul];
--   commutes' r f := by
--     simp only [RingHom.coe_comp, comp_apply]
--     ext
--     simp [singleOneRingHom, singleAddHom, ZeroHom.toFun_eq_coe, ZeroHom.coe_mk, RingHom.coe_mk,
--       MonoidHom.coe_mk, OneHom.coe_mk, coeff_single_one_mul, Algebra.commutes, coeff_mul_single_one,
--       smul_algebraMap]

-- @[simp]
-- theorem coe_algebraMap {A : Type*} [Semiring A] [Algebra k A] [MulSemiringAction G A]
--     [SMulCommClass G k A] :
--     ⇑(@algebraMap k (SkewMonoidAlgebra A G) _ _ _) = single 1 ∘ algebraMap k A :=
--   rfl

-- theorem single_eq_algebraMap_mul_of (a : G) (b : k) [MulSemiringAction G k] [SMulCommClass G k k] :
--     single a b = (@algebraMap k (SkewMonoidAlgebra k G) _ _ _) b * of k G a := by
--   simp [coe_algebraMap, Algebra.id.map_eq_id, comp_apply, of_apply, single_mul_single, one_mul,
--     smul_one, mul_one]

-- theorem single_algebraMap_eq_algebraMap_mul_of {A : Type*} [Semiring A] [Algebra k A] (a : G)
--     (b : k) [MulSemiringAction G A] [SMulCommClass G k A] :
--     single a (algebraMap k A b) = (algebraMap k (SkewMonoidAlgebra A G)) b * of A G a := by
--   simp [coe_algebraMap, comp_apply, of_apply, single_mul_single, one_mul, smul_one, mul_one]

-- end CommSemiring

-- end Algebra

-- section coeff_mul

-- -- We now prove some additional statements that hold for group algebras.
-- variable [Semiring k] [Group G] [MulSemiringAction G k]

-- @[simp]
-- theorem coeff_mul_single (f : SkewMonoidAlgebra k G) (r : k) (x y : G) :
--     (f * single x r).coeff y = f.coeff (y * x⁻¹) * (y * x⁻¹) • r :=
--   f.coeff_mul_single_aux fun _a => eq_mul_inv_iff_mul_eq.symm

-- @[simp]
-- theorem coeff_single_mul (r : k) (x : G) (f : SkewMonoidAlgebra k G) (y : G) :
--     (single x r * f).coeff y = r * x • f.coeff (x⁻¹ * y) :=
--   f.coeff_single_mul_aux fun _z => eq_inv_mul_iff_mul_eq.symm

-- theorem coeff_mul_left (f g : SkewMonoidAlgebra k G) (x : G) :
--     (f * g).coeff x = f.sum fun a b => b * a • g.coeff (a⁻¹ * x) :=
--   calc
--     (f * g).coeff x = sum f fun a b => (single a b * g).coeff x := by
--       rw [← coeff_sum, ← sum_mul g f, f.sum_single]
--     _ = _ := by simp [coeff_single_mul]

-- theorem coeff_mul_right (f g : SkewMonoidAlgebra k G) (x : G) :
--     (f * g).coeff x = g.sum fun a b => f.coeff (x * a⁻¹) * (x * a⁻¹) • b :=
--   calc
--     (f * g).coeff x = sum g fun a b => (f * single a b).coeff x := by
--       rw [← coeff_sum, ← mul_sum f g, g.sum_single]
--     _ = _ := by simp [coeff_mul_single]

-- end coeff_mul

-- section CommMonoid

-- instance commSemiring [CommSemiring k] [CommMonoid G] [MulSemiringAction G k]
--     [SMulCommClass G k k] : CommSemiring (SkewMonoidAlgebra k G) where
--   mul_comm a b := by
--     have hgk (g : G) (r : k) : g • r = r := by
--       rw [← Algebra.id.map_eq_self r, smul_algebraMap g r]
--     simp only [mul_def, hgk, sum_def]
--     rw [Finsupp.sum_comm]
--     exact Finsupp.sum_congr (fun x _ ↦ Finsupp.sum_congr
--       (fun y _ ↦ by rw [mul_comm, mul_comm (a.toFinsupp y) _]))

-- end CommMonoid

-- end SkewMonoidAlgebra

-- end
