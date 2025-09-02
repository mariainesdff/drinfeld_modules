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

-- noncomputable section

-- open Function hiding Commute
-- namespace SkewMonoidAlgebra

-- universe u₁ u₂

-- variable {k : Type u₁} {G : Type u₂} {H : Type*} {R : Type*}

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

-- section semiring

-- variable [Semiring k]

-- section singleOneRingHom

-- variable [Monoid G] [MulSemiringAction G k]

-- @[simp]
-- theorem single_mul_single  {a₁ a₂ : G} {b₁ b₂ : k} :
--     (single a₁ b₁) * (single a₂ b₂) = single (a₁ * a₂) (b₁ * a₁ • b₂) :=
--   (sum_single_index (by simp [zero_mul, single_zero, sum_zero])).trans
--     (sum_single_index (by simp [smul_zero, mul_zero, single_zero]))

-- /-- `single 1` as a `RingHom` -/
-- def singleOneRingHom : k →+* SkewMonoidAlgebra k G where
--   __ := singleAddHom 1
--   map_one' := rfl
--   map_mul' x y := by simp [ZeroHom.toFun_eq_coe, AddMonoidHom.toZeroHom_coe, singleAddHom_apply,
--     single_mul_single, mul_one, one_smul]

-- /-- If two ring homomorphisms from `SkewMonoidAlgebra k G` are equal on all `single a 1`
-- and `single 1 b`, then they are equal. -/
-- theorem ringHom_ext {f g : SkewMonoidAlgebra k G →+* k} (h₁ : ∀ b, f (single 1 b) = g (single 1 b))
--     (h_of : ∀ a, f (single a 1) = g (single a 1)) : f = g :=
--   have {a : G} {b₁ b₂ : k} : (single 1 b₁) * (single a b₂) = single a (b₁ * b₂) := by
--     simp [single_mul_single, one_mul, one_smul]
--   RingHom.coe_addMonoidHom_injective <|
--     addHom_ext fun a b => by rw [← mul_one b, ← this, AddMonoidHom.coe_coe f,
--       AddMonoidHom.coe_coe g, f.map_mul, g.map_mul, h₁, h_of]

-- end singleOneRingHom

-- section MapDomain

-- variable {α α₂ β F : Type*} [Semiring β] [Monoid α] [Monoid α₂] [FunLike F α α₂]

-- /-- Like `mapDomain_zero`, but for the `1` we define in this file -/
-- theorem mapDomain_one [MonoidHomClass F α α₂] (f : F) :
--     (mapDomain f (1 : SkewMonoidAlgebra β α) : SkewMonoidAlgebra β α₂) =
--       (1 : SkewMonoidAlgebra β α₂) := by
--   simp_rw [one_def, mapDomain_single, map_one]

-- /- Like `mapDomain_add`, but for the skewed convolutive multiplication we define in this
--   file. This theorem holds assuming that `(hf : ∀ (a : α) (x : β), a • x = (f a) • x)`. -/
-- theorem mapDomain_mul [MulSemiringAction α β] [MulSemiringAction α₂ β]
--     [MulHomClass F α α₂] {f : F} (x y : SkewMonoidAlgebra β α)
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

-- /-- If f : G → H is a multiplicative homomorphism between two monoids and
--   `∀ (a : G) (x : k), a • x = (f a) • x`, then `mapDomain f` is a ring homomorphism
--   between their skew monoid algebras.

--   FunLike F α α₂[FunLike F G H]-/
-- def mapDomainRingHom [MulSemiringAction α β] [MulSemiringAction α₂ β]
--     [MonoidHomClass F α α₂] {f : F} (hf : ∀ (a : α) (x : β), a • x = (f a) • x) :
--     SkewMonoidAlgebra β α →+* SkewMonoidAlgebra β α₂ where
--   __ := (mapDomain f : SkewMonoidAlgebra β α →+ SkewMonoidAlgebra β α₂)
--   map_one' := mapDomain_one f
--   map_mul' x y := mapDomain_mul x y hf

-- end MapDomain

-- section of

-- variable (k G)

-- variable [Monoid G] [MulSemiringAction G k]

-- /-- The embedding of a monoid into its skew monoid algebra. -/
-- def of : G →* SkewMonoidAlgebra k G where
--   toFun a      := single a 1
--   map_one'     := rfl
--   map_mul' a b := by simp

-- @[simp]
-- lemma of_apply (a : G) : (of k G) a = single a 1 := by
--   simp [of, MonoidHom.coe_mk, OneHom.coe_mk]

-- theorem smul_of (g : G) (r : k) : r • of k G g = single g r := by
--   rw [of_apply, smul_single, smul_eq_mul, mul_one]

-- theorem of_injective [Nontrivial k] :
--     Function.Injective (of k G) := fun a b h => by
--   simp_rw [of_apply, ← toFinsupp_inj] at h
--   simpa using (Finsupp.single_eq_single_iff _ _ _ _).mp h

-- /-- If two ring homomorphisms from `SkewMonoidAlgebra k G` are equal on all `single a 1`
-- and `single 1 b`, then they are equal.

-- See note [partially-applied ext lemmas]. -/
-- @[ext high]
-- theorem ringHom_ext' {f g : SkewMonoidAlgebra k G →+* k}
--     (h₁ : f.comp singleOneRingHom = g.comp singleOneRingHom)
--     (h_of : (f : SkewMonoidAlgebra k G →* k).comp (of k G) =
--       (g : SkewMonoidAlgebra k G →* k).comp (of k G)) : f = g :=
--   ringHom_ext (RingHom.congr_fun h₁) (DFunLike.congr_fun h_of)

-- end of

-- /-! #### Non-unital, non-associative algebra structure -/

-- section NonUnitalNonAssocAlgebra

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

-- variable (k G) [Monoid G] [MulSemiringAction G k]

-- instance isScalarTower_self [IsScalarTower k k k] :
--     IsScalarTower k (SkewMonoidAlgebra k G) (SkewMonoidAlgebra k G) :=
--   ⟨fun t a b => by
--     classical
--     simp only [smul_eq_mul]
--     refine Eq.trans (sum_smul_index' (g := a) (b := t) ?_) ?_ <;>
--       simp only [← smul_sum, smul_mul_assoc, ← smul_single,
--         zero_mul, imp_true_iff, sum_zero, single_zero]; rfl⟩

-- end NonUnitalNonAssocAlgebra

-- end semiring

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

-- variable {A : Type*} [NonUnitalNonAssocSemiring A] [Monoid G] [Semiring k] [MulSemiringAction G k]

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
