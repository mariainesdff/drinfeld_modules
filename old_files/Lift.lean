/-
Copyright (c) 2024 María Inés de Frutos Fernández. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: María Inés de Frutos Fernández, Xavier Généreux
-/
import Mathlib.Algebra.SkewMonoidAlgebra.Basic
import Mathlib.Algebra.SkewMonoidAlgebra.Lift
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.SkewMonoidAlgebra.Single
import Mathlib.Algebra.Algebra.Equiv
/-!
# Lemmas about different kinds of "lifts" to `SkewMonoidAlgebra`.
-/

noncomputable section

namespace SkewMonoidAlgebra

universe u₁ u₂

variable {k : Type u₁} {G : Type u₂} {H : Type*} {R : Type*}

section CommSemiring

variable [Monoid G] [CommSemiring k]

open Function hiding Commute

-- /-- The instance `Algebra k (SkewMonoidAlgebra A G)` whenever we have `Algebra k A`.
--   In particular this provides the instance `Algebra k (SkewMonoidAlgebra k G)`.
--   This requires `SmulTrivAction G k A`. -/
-- instance algebra {A : Type*} [Semiring A] [MulSemiringAction G A] [Algebra k A]
--     [SMulCommClass G k A] : Algebra k (SkewMonoidAlgebra A G) where
--   algebraMap := singleOneRingHom.comp (algebraMap k A)
--   smul_def' r a := by
--     simp only [RingHom.coe_comp, comp_apply]
--     ext
--     simp only [coeff_smul, Algebra.smul_def, singleOneRingHom, singleAddHom, ZeroHom.toFun_eq_coe,
--       ZeroHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, coeff_single_one_mul];
--   commutes' r f := by
--     simp only [RingHom.coe_comp, comp_apply]
--     ext
--     simp only [singleOneRingHom, singleAddHom, ZeroHom.toFun_eq_coe, ZeroHom.coe_mk, RingHom.coe_mk,
--       MonoidHom.coe_mk, OneHom.coe_mk, coeff_single_one_mul, Algebra.commutes, coeff_mul_single_one,
--       smul_algebraMap]

-- @[simp]
-- theorem coe_algebraMap {A : Type*} [Semiring A] [Algebra k A] [MulSemiringAction G A]
--     [SMulCommClass G k A] :
--     ⇑(algebraMap k (SkewMonoidAlgebra A G)) = single 1 ∘ algebraMap k A :=
--   rfl

-- theorem single_eq_algebraMap_mul_of (a : G) (b : k) [MulSemiringAction G k] [SMulCommClass G k k] :
--     single a b = algebraMap k (SkewMonoidAlgebra k G) b * of k G a := by
--   simp [coe_algebraMap, comp_apply, of_apply, single_mul_single, one_mul,
--     smul_one, mul_one]

-- theorem single_algebraMap_eq_algebraMap_mul_of {A : Type*} [Semiring A] [Algebra k A] (a : G)
--     (b : k) [MulSemiringAction G A] [SMulCommClass G k A] :
--     single a (algebraMap k A b) = algebraMap k (SkewMonoidAlgebra A G) b * of A G a := by
--   simp [coe_algebraMap, comp_apply, of_apply, single_mul_single, one_mul, smul_one, mul_one]

end CommSemiring

section lift

variable [CommSemiring k] [Monoid G] [Monoid H]
variable {A : Type*} [Semiring A] [Algebra k A] {B : Type*} [Semiring B] [Algebra k B]

-- def liftNCAlgHom [MulSemiringAction G A] [SMulCommClass G k A] (f : A →ₐ[k] B)
--   (g : G →* B) (h_comm : ∀ {x y}, (f (y • x)) * g y = (g y) * (f x)) :
--     SkewMonoidAlgebra A G →ₐ[k] B :=
--   { liftNCRingHom (f : A →+* B) g h_comm with
--     commutes' := by simp [liftNCRingHom] }

theorem mapDomain_algebraMap {F : Type*} [FunLike F G H] [MonoidHomClass F G H]
    [MulSemiringAction G A] [MulSemiringAction H A] [SMulCommClass G k A] [SMulCommClass H k A]
    (f : F) (r : k) : mapDomain f (algebraMap k (SkewMonoidAlgebra A G) r) =
      algebraMap k (SkewMonoidAlgebra A H) r := by
  simp [coe_algebraMap, map_one, (· ∘ ·)]

/- Hypotheses needed for `k`-algebra homomorphism from `SkewMonoidAlgebra k G`-/
variable [MulSemiringAction G k] [SMulCommClass G k k]

-- /-- A `k`-algebra homomorphism from `SkewMonoidAlgebra k G` is uniquely defined by its
-- values on the functions `single a 1`. -/
-- theorem algHom_ext ⦃φ₁ φ₂ : AlgHom k (SkewMonoidAlgebra k G) A⦄
--     (h : ∀ x, φ₁ (single x 1) = φ₂ (single x 1)) : φ₁ = φ₂ :=
--     AlgHom.toLinearMap_injective (lhom_ext' fun a => (LinearMap.ext_ring (h a)))

-- @[ext high]
-- theorem algHom_ext' ⦃φ₁ φ₂ : AlgHom k (SkewMonoidAlgebra k G) A⦄
--     (h : (φ₁ : SkewMonoidAlgebra k G →* A).comp (of k G) =
--       (φ₂ : SkewMonoidAlgebra k G →* A).comp (of k G)) :
--     φ₁ = φ₂ := algHom_ext <| DFunLike.congr_fun h

variable (k G A)

-- /-- Any monoid homomorphism `G →* A` can be lifted to an algebra homomorphism
--   `SkewMonoidAlgebra k G →ₐ[k] A`. -/
-- def lift : (G →* A) ≃ (AlgHom k (SkewMonoidAlgebra k G) A) where
--   invFun f := (f : SkewMonoidAlgebra k G →* A).comp  (of k G)
--   toFun F := by
--     apply liftNCAlgHom (Algebra.ofId k A) F
--     simp_rw [show ∀ (g : G) (r : k), g • r = r by
--         exact fun _ _ ↦ smul_algebraMap _ (algebraMap k k _)]
--     exact Algebra.commutes _ _
--   left_inv f := by
--     ext
--     simp [liftNCAlgHom, liftNCRingHom]
--   right_inv F := by
--     ext
--     simp [liftNCAlgHom, liftNCRingHom]

-- variable {k G A}

-- theorem lift_apply' (F : G →* A) (f : SkewMonoidAlgebra k G) :
--     lift k G A F f = f.sum fun a b => algebraMap k A b * F a := rfl

-- theorem lift_apply (F : G →* A) (f : SkewMonoidAlgebra k G) :
--     lift k G A F f = f.sum fun a b => b • F a := by simp only [lift_apply', Algebra.smul_def]

-- theorem lift_def (F : G →* A) : ⇑(lift k G A F) =
--     liftNC ((algebraMap k A : k →+* A) : k →+ A) F := rfl

-- @[simp]
-- theorem lift_symm_apply (F : AlgHom k (SkewMonoidAlgebra k G) A) (x : G) :
--     (lift k G A).symm F x = F (single x 1) := rfl

-- theorem lift_of (F : G →* A) (x) : lift k G A F (of k G x) = F x := by
--   rw [of_apply, ← lift_symm_apply, Equiv.symm_apply_apply]

-- @[simp]
-- theorem lift_single (F : G →* A) (a b) : lift k G A F (single a b) = b • F a := by
--   rw [lift_def, liftNC_single, Algebra.smul_def, AddMonoidHom.coe_coe]

-- theorem lift_unique' (F : AlgHom k (SkewMonoidAlgebra k G) A) :
--     F = lift k G A ((F : SkewMonoidAlgebra k G →* A).comp (of k G)) :=
--   ((lift k G A).apply_symm_apply F).symm

-- /-- Decomposition of a `k`-algebra homomorphism from `SkewMonoidAlgebra k G` by
--   its values on `F (single a 1)`. -/
-- theorem lift_unique (F : AlgHom k (SkewMonoidAlgebra k G) A)
--     (f : SkewMonoidAlgebra k G) : F f  = f.sum fun a b => b • F (single a 1) := by
--   conv_lhs =>
--     rw [lift_unique' F]
--     simp [lift_apply]

-- /-- If `f : G → H` is a multiplicative homomorphism between two monoids, then
-- `mapDomain f` is an algebra homomorphism between their monoid algebras. -/
-- @[simps!]
-- def mapDomainAlgHom (k A : Type*) [CommSemiring k] [Semiring A] [Algebra k A] {H F : Type*}
--     [Monoid H] [FunLike F G H] [MonoidHomClass F G H] [MulSemiringAction G A]
--     [MulSemiringAction H A] [SMulCommClass G k A] [SMulCommClass H k A] {f : F}
--     (hf : ∀ (a : G) (x : A), a • x = (f a) • x) :
--     SkewMonoidAlgebra A G →ₐ[k] SkewMonoidAlgebra A H where
--   __ := mapDomainRingHom hf
--   commutes' := mapDomain_algebraMap f

end lift

section equivMapDomain

variable [AddCommMonoid k]

-- /-- Given `f : G ≃ H`, we can map `l : SkewMonoidAlgebra k G` to
-- `equivMapDomain f l : SkewMonoidAlgebra k H` (computably) by mapping the support forwards
-- and the function backwards. -/
-- def equivMapDomain (f : G ≃ H) (l : SkewMonoidAlgebra k G) : SkewMonoidAlgebra k H where
--   toFinsupp := ⟨l.support.map f.toEmbedding, fun a ↦ l.coeff (f.symm a),
--     by simp only [Finset.mem_map_equiv, mem_support_iff, ne_eq, implies_true]⟩

-- @[simp]
-- theorem coeff_equivMapDomain (f : G ≃ H) (l : SkewMonoidAlgebra k G) (b : H) :
--     (equivMapDomain f l).coeff b = l.coeff (f.symm b) :=
--   rfl

-- lemma toFinsupp_equivMapDomain (f : G ≃ H) (l : SkewMonoidAlgebra k G) :
--     (equivMapDomain f l).toFinsupp = Finsupp.equivMapDomain f l.toFinsupp := rfl

-- theorem equivMapDomain_eq_mapDomain (f : G ≃ H) (l : SkewMonoidAlgebra k G) :
--     equivMapDomain f l = mapDomain f l := by
--   apply toFinsupp_injective
--   ext x
--   simp only [toFinsupp_equivMapDomain, Finsupp.equivMapDomain_apply, toFinsupp_mapDomain,
--     Finsupp.mapDomain_equiv_apply]

-- theorem equivMapDomain_trans {G' G'' : Type*} (f : G ≃ G') (g : G' ≃ G'')
--     (l : SkewMonoidAlgebra k G) :
--     equivMapDomain (f.trans g) l = equivMapDomain g (equivMapDomain f l) := by
--   ext x; rfl

-- @[simp]
-- theorem equivMapDomain_refl (l : SkewMonoidAlgebra k G) : equivMapDomain (Equiv.refl _) l = l := by
--   ext x; rfl

-- @[simp]
-- theorem equivMapDomain_single (f : G ≃ H) (a : G) (b : k) :
--     equivMapDomain f (single a b) = single (f a) b := by
--   classical
--   apply toFinsupp_injective
--   simp_rw [toFinsupp_equivMapDomain, single, Finsupp.equivMapDomain_single]

end equivMapDomain

section domCongr

variable {A : Type*}

-- /-- Given `AddCommMonoid A` and `e : G ≃ H`, `domCongr e` is the corresponding `Equiv` between
-- `SkewMonoidAlgebra A G` and `SkewMonoidAlgebra A H`.-/
-- @[simps apply]
-- def domCongr [AddCommMonoid A] (e : G ≃ H) : SkewMonoidAlgebra A G ≃+ SkewMonoidAlgebra A H where
--   toFun        := equivMapDomain e
--   invFun       := equivMapDomain e.symm
--   left_inv v   := by simp only [← equivMapDomain_trans, Equiv.self_trans_symm, equivMapDomain_refl]
--   right_inv v  := by simp only [← equivMapDomain_trans, Equiv.symm_trans_self, equivMapDomain_refl]
--   map_add' a b := by simp only [equivMapDomain_eq_mapDomain, map_add]

-- /-- An equivalence of domains induces a linear equivalence of finitely supported functions.

-- This is `domCongr` as a `LinearEquiv`. -/
-- def domLCongr [Semiring k] [AddCommMonoid A] [Module k A] (e : G ≃ H) :
--     SkewMonoidAlgebra A G ≃ₗ[k] SkewMonoidAlgebra A H :=
--   (domCongr e : SkewMonoidAlgebra A G ≃+ SkewMonoidAlgebra A H).toLinearEquiv <| by
--     simp only [domCongr_apply]
--     intro c x
--     simp only [equivMapDomain_eq_mapDomain, mapDomain_smul]

variable (k A)

variable [Monoid G] [Monoid H] [Semiring A] [CommSemiring k] [Algebra k A] [MulSemiringAction G A]
  [MulSemiringAction H A] [SMulCommClass G k A] [SMulCommClass H k A]

-- /-- If `e : G ≃* H` is a multiplicative equivalence between two monoids and
--  ` ∀ (a : G) (x : A), a • x = (e a) • x`, then `SkewMonoidAlgebra.domCongr e` is an
--   algebra equivalence between their skew monoid algebras. -/
-- def domCongrAlg  {e : G ≃* H} (he : ∀ (a : G) (x : A), a • x = (e a) • x) :
--     SkewMonoidAlgebra A G ≃ₐ[k] SkewMonoidAlgebra A H :=
--   AlgEquiv.ofLinearEquiv
--     (domLCongr e : SkewMonoidAlgebra A G ≃ₗ[k] SkewMonoidAlgebra A H)
--     ((equivMapDomain_eq_mapDomain _ _).trans <| mapDomain_one e)
--     (fun f g => (equivMapDomain_eq_mapDomain _ _).trans <| (mapDomain_mul f g he).trans <|
--         congr_arg₂ _ (equivMapDomain_eq_mapDomain _ _).symm (equivMapDomain_eq_mapDomain _ _).symm)

-- theorem domCongrAlg_toAlgHom {e : G ≃* H} (he : ∀ (a : G) (x : A), a • x = (e a) • x) :
--     (domCongrAlg k A he).toAlgHom = mapDomainAlgHom k A he :=
--   AlgHom.ext <| fun _ => equivMapDomain_eq_mapDomain _ _

-- @[simp] theorem domCongrAlg_apply {e : G ≃* H} (he : ∀ (a : G) (x : A), a • x = (e a) • x)
--     (f : SkewMonoidAlgebra A G) (h : H) : (domCongrAlg k A he f).coeff h = f.coeff (e.symm h) :=
--   rfl

-- @[simp] theorem domCongr_support {e : G ≃* H}
--     (he : ∀ (a : G) (x : A), a • x = (e a) • x) (f : SkewMonoidAlgebra A G) :
--     (domCongrAlg k A he f).support = f.support.map e :=
--   rfl

-- @[simp] theorem domCongr_single {e : G ≃* H}
--     (he : ∀ (a : G) (x : A), a • x = (e a) • x) (g : G) (a : A) :
--     domCongrAlg k A he (single g a) = single (e g) a := equivMapDomain_single _ _ _

-- theorem domCongr_refl :
--     @domCongrAlg k _ _ A _ _ _ _ _ _ _ _ _ (MulEquiv.refl G) (fun _ _ => rfl) = AlgEquiv.refl := by
--   apply AlgEquiv.ext
--   intro a
--   ext
--   simp only [domCongrAlg_apply, MulEquiv.refl_symm, MulEquiv.refl_apply, AlgEquiv.coe_refl, id_eq]

-- @[simp] theorem domCongr_symm {e : G ≃* H}
--     (he : ∀ (a : G) (x : A), a • x = (e a) • x) :
--     (domCongrAlg k A he).symm = @domCongrAlg k _ _ A _ _ _ _ _ _ _ _ _ e.symm
--       (fun a x => by rw [he, MulEquiv.apply_symm_apply]) := rfl

end domCongr

section erase

variable {M α : Type*} [AddCommMonoid M]

-- /--
-- `erase a f` is the finitely supported function equal to `f` except at `a` where it is equal to `0`.
-- If `a` is not in the support of `f` then `erase a f = f`.
-- -/
-- def erase (a : α) (f : SkewMonoidAlgebra M α) : SkewMonoidAlgebra M α where
--   toFinsupp :=
--     ⟨ haveI := Classical.decEq α
--       f.support.erase a,
--       fun a' ↦ haveI := Classical.decEq α
--         if a' = a then 0 else f.coeff a', by
--       classical
--       intro a
--       simp only [Finset.mem_erase, mem_support_iff, ne_eq]
--       split_ifs with h
--       · exact ⟨fun H _ => H.1 h, fun H => (H rfl).elim⟩
--       · exact and_iff_right h⟩

@[simp]
theorem toFinsupp_erase (f : SkewMonoidAlgebra M α) (a : α) :
    (f.erase a).toFinsupp = f.toFinsupp.erase a := rfl

-- @[simp]
-- theorem support_erase [DecidableEq α] {a : α} {f : SkewMonoidAlgebra M α} :
--     (f.erase a).support = f.support.erase a := by
--   rcases f with ⟨⟩
--   ext
--   simp only [support, erase, Finset.mem_erase, Finsupp.mem_support_iff]

@[simp]
theorem erase_same [DecidableEq α] {f : SkewMonoidAlgebra M α} (a : α) :
    (f.erase a).coeff a = 0 := by
  rcases f with ⟨⟩
  simp [erase]

@[simp]
theorem erase_ne {a a' : α} [DecidableEq α]
    {f : SkewMonoidAlgebra M α} (h : a' ≠ a) : (f.erase a).coeff a' = f.coeff a' := by
  rcases f with ⟨⟩
  simp [erase, h]

-- @[simp]
-- theorem erase_single [DecidableEq α] {a : α} {b : M} :
--     erase a (single a b) = 0 := by
--   ext s; by_cases hs : s = a
--   · rw [hs, erase_same]
--     rfl
--   · rw [erase_ne hs]
--     simp_all [eq_comm, coeff_single]

@[simp]
theorem coeff_erase [DecidableEq α] (f : SkewMonoidAlgebra M α) (a a' : α) :
    (f.erase a).coeff a' = if a' = a then 0 else f.coeff a' := by
  exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)

@[simp]
theorem erase_zero [DecidableEq α] {a : α} :
    erase a (0 : SkewMonoidAlgebra M α) = 0 := by
  classical rw [← support_eq_empty, support_erase, support_zero, Finset.erase_empty]

-- theorem single_add_erase (a : α) (f : SkewMonoidAlgebra M α) :
--     single a (f.coeff a) + f.erase a = f := by
--   apply toFinsupp_injective
--   simp only [single, ← toFinsupp_apply, toFinsupp_add, toFinsupp_erase]
--   rw [Finsupp.single_add_erase]

-- @[elab_as_elim]
-- theorem induction {p : SkewMonoidAlgebra M α → Prop}
--     (f : SkewMonoidAlgebra M α) (h0 : p 0)
--     (ha : ∀ (a b) (f : SkewMonoidAlgebra M α), a ∉ f.support → b ≠ 0 → p f → p (single a b + f)) :
--     p f :=
--   suffices ∀ (s) (f : SkewMonoidAlgebra M α), f.support = s → p f from this _ _ rfl
--   fun s =>
--   Finset.cons_induction_on s (fun f hf => by rwa [support_eq_empty.1 hf]) fun a s has ih f hf => by
--     suffices p (single a (f.coeff a) + f.erase a) by rwa [single_add_erase] at this
--     classical
--     apply ha
--     · rw [support_erase, Finset.mem_erase]
--       exact fun H => H.1 rfl
--     · simp only [← mem_support_iff, hf, Finset.mem_cons_self]
--     · apply ih _ _
--       rw [support_erase, hf, Finset.erase_cons]

variable [Monoid G] [CommSemiring k] {V W : Type*} [AddCommMonoid V] [Module k V]
  [MulSemiringAction G k] [Module (SkewMonoidAlgebra k G) V]
  [IsScalarTower k (SkewMonoidAlgebra k G) V] [AddCommMonoid W] [Module k W]
  [Module (SkewMonoidAlgebra k G) W] [IsScalarTower k (SkewMonoidAlgebra k G) W] (f : V →ₗ[k] W)
  (h : ∀ (g : G) (v : V), f (single g (1 : k) • v) = single g (1 : k) • f v)

/-- Build a `k[G]`-linear map from a `k`-linear map and evidence that it is `G`-equivariant. -/
def equivariantOfLinearOfComm [SMulCommClass G k k] : V →ₗ[SkewMonoidAlgebra k G] W where
  toFun         := f
  map_add'      := map_add _
  map_smul' c v := by
    dsimp
    refine induction c ?_ ?_
    · simp only [zero_smul, map_zero]
    · intro g r c' _nm _nz w
      simp only [add_smul, f.map_add, w, single_eq_algebraMap_mul_of, ← smul_smul]
      erw [algebraMap_smul (SkewMonoidAlgebra k G) r, algebraMap_smul (SkewMonoidAlgebra k G) r,
        f.map_smul, h g v, of_apply]

@[simp]
theorem equivariantOfLinearOfComm_apply [SMulCommClass G k k] (v : V) :
    (equivariantOfLinearOfComm f h) v = f v :=
  rfl

end erase

section update
/- Note: this is needed for the [DecidableEq], is there a better way? -/
--open scoped Classical

variable {M α : Type*} [AddCommMonoid M]

-- /-- Replace the value of a `α →₀ M` at a given point `a : α` by a given value `b : M`.
-- If `b = 0`, this amounts to removing `a` from the `Finsupp.support`.
-- Otherwise, if `a` was not in the `Finsupp.support`, it is added to it.

-- This is the finitely-supported version of `Function.update`. -/
-- def update (f : SkewMonoidAlgebra M α) (a : α) (b : M) : SkewMonoidAlgebra M α where
--   toFinsupp :=
--   ⟨by
--       haveI := Classical.decEq α; haveI := Classical.decEq M
--       exact if b = 0 then f.support.erase a else insert a f.support,
--       haveI := Classical.decEq α
--       Function.update f.toFinsupp a b, by
--       classical
--       intro a1
--       rw [Function.update]
--       simp only [eq_rec_constant, dite_eq_ite, ne_eq]
--       split_ifs with hb ha ha <;>
--         try simp only [*, not_false_iff, iff_true, not_true, iff_false]
--       · rw [Finset.mem_erase]
--         simp
--       · rw [Finset.mem_erase]
--         aesop
--       · rw [Finset.mem_insert]
--         simp
--       · rw [Finset.mem_insert]
--         aesop⟩

@[simp]
theorem toFinsupp_update (f : SkewMonoidAlgebra M α) (a : α) (b : M) :
    (f.update a b).toFinsupp = f.toFinsupp.update a b := rfl

-- @[simp]
-- theorem update_self (f : SkewMonoidAlgebra M α) (a : α) : f.update a (f.coeff a) = f := by
--   rcases f with ⟨f⟩
--   apply toFinsupp_injective
--   simp

-- @[simp]
-- theorem zero_update (a : α) (b : M) : update 0 a b = single a b := by
--   apply toFinsupp_injective
--   simp

-- theorem support_update [DecidableEq α] [DecidableEq M] (f : SkewMonoidAlgebra M α) (a : α) (b : M) :
--     support (f.update a b) = if b = 0 then f.support.erase a else insert a f.support := by
--   classical
--   dsimp only [update]
--   simp only [support_ofFinsupp]
--   congr!

-- theorem coeff_update [DecidableEq α] (f : SkewMonoidAlgebra M α) (a : α) (b : M) :
--     (f.update a b).coeff = Function.update f.coeff a b := by
--   simp only [coeff, update, Finsupp.coe_mk]
--   congr!

-- theorem coeff_update_apply [DecidableEq α] (f : SkewMonoidAlgebra M α) (a a' : α) (b : M) :
--     (f.update a b).coeff a' = if a' = a then b else f.coeff a' := by
--   rw [coeff_update, Function.update_apply]

-- @[simp]
-- theorem coeff_update_same [DecidableEq α] (f : SkewMonoidAlgebra M α) (a : α) (b : M) :
--      (f.update a b).coeff a = b := by
--   rw [f.coeff_update_apply, if_pos rfl]

-- theorem coeff_update_ne [DecidableEq α] (f : SkewMonoidAlgebra M α)
--     (a a' : α) (b : M) (h : a' ≠ a) :
--     (f.update a b).coeff a' = f.coeff a' := by rw [f.coeff_update_apply, if_neg h]

-- @[simp]
-- theorem update_zero_eq_erase [DecidableEq α] (f : SkewMonoidAlgebra M α) (a : α) :
--     f.update a 0 = f.erase a := by
--   ext
--   simp [coeff_update_apply, coeff_erase]

end update

section Submodule

variable [CommSemiring k] [Monoid G] [MulSemiringAction G k]

variable {V : Type*} [AddCommMonoid V]

variable [Module k V] [Module (SkewMonoidAlgebra k G) V] [IsScalarTower k (SkewMonoidAlgebra k G) V]

-- /-- A submodule over `k` which is stable under scalar multiplication by elements of `G` is a
-- submodule over `SkewMonoidAlgebra k G`  -/
-- def submoduleOfSmulMem (W : Submodule k V) (h : ∀ (g : G) (v : V), v ∈ W → of k G g • v ∈ W) :
--     Submodule (SkewMonoidAlgebra k G) V where
--   carrier   := W
--   zero_mem' := W.zero_mem'
--   add_mem'  := W.add_mem'
--   smul_mem' := by
--     intro f v hv
--     rw [← sum_single f, sum_def, Finsupp.sum, Finset.sum_smul]
--     simp_rw [← smul_of, smul_assoc]
--     exact Submodule.sum_smul_mem W _ fun g _ => h g v hv

end Submodule

end SkewMonoidAlgebra

end
