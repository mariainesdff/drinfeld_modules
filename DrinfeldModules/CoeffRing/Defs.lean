/-
Copyright (c) 2026 María Inés de Frutos-Fernández, Xavier Généreux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: María Inés de Frutos-Fernández, Xavier Généreux
-/
import DrinfeldModules.ForMathlib.Algebra.Ring.Hom.Defs
import DrinfeldModules.ForMathlib.RingTheory.Valuation.Discrete.Basic
import Mathlib.FieldTheory.Finite.Valuation
import DrinfeldModules.Place.Basic
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas

/-! # Coefficient rings of Drinfeld modules -/

universe u

open IsDedekindDomain.HeightOneSpectrum Polynomial WithZero

-- NOTE: `Type u` is required for universe reasons (see `IsCoeffRing`).
variable (k : Type*) [Field k] {F : Type u} [Field F]

open Function Multiplicative Set Valuation

section CoeffRing

variable [Algebra k F] {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ)


-- X : Is `x ∈ Q.toValuationSubring` ok? Or do we want `Q.valuation x ≤ 1`?
/-- Given a valuation `v` on a field extension `F` of `k`, `coeffRing k v` is the
`k`-subalgebra of `F` of elements regular away from `v`, that is, consisting of
elements `x : F` such that `x ∈ Q.toValuationSubring` for every place `Q` of `F` over `k`
whose valuation is not equivalent to `v`. -/
def coeffRing : Subalgebra k F where
  carrier               := {x : F | ∀ (Q : Place k F) (_ : ¬ Q.valuation.IsEquiv v),
                            x ∈ Q.toValuationSubring}
  mul_mem' hx hy Q h    := mul_mem (hx Q h) (hy Q h)
  one_mem' Q _          := one_mem Q.toValuationSubring
  add_mem' ha hb Q h    := add_mem (ha Q h) (hb Q h)
  zero_mem' Q _         := zero_mem Q.toValuationSubring
  algebraMap_mem' c Q _ := Q.algebraMap_mem' c

variable {k R} in
theorem mem_coeffRing_iff {x : F} :
    x ∈ coeffRing k v ↔ ∀ (Q : Place k F) (_ : ¬ Q.valuation.IsEquiv v),
      x ∈ Q.toValuationSubring :=
  Iff.rfl

theorem coeffRing_toSubring_eq_iInf :
    (coeffRing k v).toSubring =
      ⨅ (Q : {Q : Place k F // ¬ Q.valuation.IsEquiv v}), Q.val.toValuationSubring.toSubring := by
  aesop (add norm [Subring.mem_iInf])

/-- `IsCoeffRing k v A` states that the `k`-algebra `A` is a coefficient ring for the place
associated to `v`: its image in `F` is regular away from `v` (`reg`) and it is universal
with this property (`univ`). Equivalently, `A` is isomorphic to `coeffRing k v`. -/
class IsCoeffRing (A : Type*) [CommRing A] [Algebra A F] [FaithfulSMul A F] : Prop where
  /-- Regularity condition: every element of `A` is regular away from `v`. -/
  reg : ∀ (x : A) (Q : Place k F) (_ : ¬ Q.valuation.IsEquiv v),
    algebraMap A F x ∈ Q.toValuationSubring
  /-- Universal condition: any algebra regular away from `v` factors through `A`. -/
  univ : ∀ (B : Type u) [CommRing B] [Algebra B F],
    (∀ (x : B) (Q : Place k F) (_ : ¬ Q.valuation.IsEquiv v),
      algebraMap B F x ∈ Q.toValuationSubring) →
      ∃ (f : B →+* A), algebraMap B F = (algebraMap A F).comp f

instance coeffRing_isCoeffRing : IsCoeffRing k v (coeffRing k v) where
  reg x Q h := x.prop Q h
  univ := fun B _ _ hB ↦ ⟨RingHom.codRestrict (algebraMap B F) (coeffRing k v) hB, rfl⟩

section IsCoeffRing

variable (A : Type u) [CommRing A] [Algebra A F] [FaithfulSMul A F]
  [hA : IsCoeffRing k v A] (a : A)

-- NOTE: `Type u` is required.
/-- Any coefficient ring `A` for `v` is canonically isomorphic to `coeffRing k v`, via the
codomain-restricted structure map `A → F`. -/
noncomputable def isCoeffRingEquivCoeffRing :
    A ≃+* (coeffRing k v) := by
  refine RingEquiv.ofBijective (RingHom.codRestrict (algebraMap A F) (coeffRing k v) hA.1) ?_
  obtain ⟨f, hf⟩ := (coeffRing_isCoeffRing k v).2 A hA.1
  obtain ⟨g, hg⟩ := hA.2 _ (coeffRing_isCoeffRing k v).1
  have hf_eq : f = (RingHom.codRestrict (algebraMap A F) (coeffRing k v) hA.1) := by
    ext; simp only [hf, RingHom.codRestrict_apply, RingHom.coe_comp, comp_apply]; rfl
  rw [← hf_eq]
  refine bijective_iff_has_inverse.mpr ⟨g, ?_, ?_⟩
  · have : g.comp f = RingHom.id _ := by
      nth_rewrite 1 [hg, RingHom.comp_assoc, ← RingHom.comp_id (algebraMap A F)] at hf
      exact ((RingHom.Injective.right_cancellable (FaithfulSMul.algebraMap_injective ..)).mp
        hf).symm
    rw [Function.leftInverse_iff_comp]
    simp only [RingHom.ext_iff, RingHom.coe_comp, comp_apply, RingHom.id_apply] at this
    ext x
    simpa only [comp_apply, id_eq] using this x
  · have : RingHom.id _ = f.comp g := by
      nth_rewrite 1 [hf, RingHom.comp_assoc, ← RingHom.comp_id (algebraMap (coeffRing k v) F)] at hg
      exact ((RingHom.Injective.right_cancellable (FaithfulSMul.algebraMap_injective ..)).mp hg)
    rw [Function.rightInverse_iff_comp]
    simp only [RingHom.ext_iff, RingHom.id_apply, RingHom.coe_comp, comp_apply] at this
    ext x
    simpa only [comp_apply, id_eq, SetLike.coe_eq_coe] using (this x).symm

lemma isCoeffRingEquivCoeffRing_apply :
    isCoeffRingEquivCoeffRing k v A a =
      RingHom.codRestrict (algebraMap A F) (coeffRing k v) hA.1 a := rfl

lemma algebraMap_isCoeffRingEquivCoeffRing :
    algebraMap (coeffRing k v) F (isCoeffRingEquivCoeffRing k v A a) = algebraMap A F a := rfl

lemma algebraMap_isCoeffRingEquivCoeffRing_symm (c : coeffRing k v) :
    algebraMap A F ((isCoeffRingEquivCoeffRing k v A).symm c) = algebraMap (coeffRing k v) F c := by
  have hc : c = isCoeffRingEquivCoeffRing k v A ((isCoeffRingEquivCoeffRing k v A).symm c) := by
    simp
  nth_rw 2 [hc]
  rw [algebraMap_isCoeffRingEquivCoeffRing k v A]

-- TODO: Check if needed
/-- A coefficient ring `A` is canonically a `k`-algebra: it contains `k` for the same reason
`coeffRing k v` is a `k`-subalgebra of `F`. -/
@[reducible]
noncomputable def IsCoeffRing.algebra : Algebra k A :=
  ((isCoeffRingEquivCoeffRing k v A).symm.toRingHom.comp
    (algebraMap k (coeffRing k v))).toAlgebra

theorem IsCoeffRing.isScalarTower :
    let := IsCoeffRing.algebra k v A
    IsScalarTower k A F :=
  let := IsCoeffRing.algebra k v A
  IsScalarTower.of_algebraMap_eq fun x ↦ by
    have hx : algebraMap k A x =
        (isCoeffRingEquivCoeffRing k v A).symm (algebraMap k (coeffRing k v) x) := rfl
    rw [hx, algebraMap_isCoeffRingEquivCoeffRing_symm, ← IsScalarTower.algebraMap_apply]

end IsCoeffRing

section pole

variable (A : Type u) [CommRing A] [Algebra A F]

variable {k} in
/-- A pole of `v` in `A` is an element of `A` whose image in `F` has valuation greater than `1`. -/
class Valuation.ExistsPole where
  /-- The chosen pole: an element of `A`. -/
  pole : A
  /-- The image of the pole in `F` has valuation strictly greater than `1`. -/
  one_lt_valuation_pole : 1 < v (algebraMap A F pole)

@[reducible] noncomputable def IsCoeffRing.existsPole_coeffRing [FaithfulSMul A F]
    [IsCoeffRing k v A] [p : v.ExistsPole A] : v.ExistsPole (coeffRing k v) where
  pole := isCoeffRingEquivCoeffRing k v A p.pole
  one_lt_valuation_pole := by
    rw [algebraMap_isCoeffRingEquivCoeffRing]
    exact p.one_lt_valuation_pole

section coeffRing

variable [p : v.ExistsPole (coeffRing k v)]

/-- A chosen pole of `v` inside `coeffRing k v`. -/
noncomputable abbrev coeffRing.pole := p.pole

/-- The pole has valuation `> 1`. -/
lemma coeffRing.one_lt_valuation_pole :
    1 < v (algebraMap _ F (coeffRing.pole k v)) :=
  p.one_lt_valuation_pole

lemma coeffRing.pole_spec : algebraMap _ F (coeffRing.pole k v) ∉ v.valuationSubring := by
  rw [Valuation.mem_valuationSubring_iff, not_le]
  exact coeffRing.one_lt_valuation_pole k v

theorem coeffRing.pole_ne_zero : (coeffRing.pole k v) ≠ 0 := by
  intro h
  apply coeffRing.pole_spec k v
  simp [h]

variable {k}

theorem coeffRing.pole_ne_algebraMap [v.IsTrivialOn k] (a : k) :
    (coeffRing.pole k v) ≠ algebraMap k _ a := by
  intro h
  apply coeffRing.pole_spec k v
  rw [h, ← IsScalarTower.algebraMap_apply, Valuation.mem_valuationSubring_iff]
  exact Valuation.IsTrivialOn.valuation_algebraMap_le_one v a

-- This seems too specific, I would remove it.
theorem coeffRing.pole_add_algebraMap_ne_zero [v.IsTrivialOn k] (a : k) :
    (coeffRing.pole k v) + algebraMap k _ a ≠ 0 := by
  rw [← sub_neg_eq_add, ne_eq, sub_eq_zero, ← _root_.map_neg]
  exact coeffRing.pole_ne_algebraMap v _

variable (k)

-- X : Why is this not an instance?
/-- A pole of `v` in `coeffRing k v` transports to a pole in any coefficient ring `A`, via the
isomorphism `isCoeffRingEquivCoeffRing`. -/
@[reducible] noncomputable def IsCoeffRing.existsPole [FaithfulSMul A F] [hcr : IsCoeffRing k v A] :
    v.ExistsPole A where
  pole := (isCoeffRingEquivCoeffRing k v A).symm p.pole
  one_lt_valuation_pole := by
    rw [algebraMap_isCoeffRingEquivCoeffRing_symm]
    exact p.one_lt_valuation_pole

theorem IsCoeffRing.forall_mem_valuationSubring_iff [FaithfulSMul A F] [IsCoeffRing k v A]
    (Q : Place k F) :
    (∀ a : A, algebraMap A F a ∈ Q.toValuationSubring) ↔ ¬ Q.valuation.IsEquiv v := by
  refine ⟨fun h hQ ↦ ?_, fun hQ a ↦ IsCoeffRing.reg a Q hQ⟩
  let hpole : v.ExistsPole A := IsCoeffRing.existsPole k v A
  exact absurd (hQ.le_one_iff_le_one.mp ((Q.valuation_le_one_iff _).mpr (h hpole.pole)))
    (not_le.mpr hpole.one_lt_valuation_pole)

end coeffRing

end pole

end CoeffRing

section Place

variable [Algebra k F] {v : Valuation F ℤᵐ⁰} {A : Type*} [CommRing A] [Algebra A F]
  [FaithfulSMul A F]

variable {k} in
/-- Only place with value 1 < is `v`. -/
lemma Place.eq_ofValuation_of_one_lt_valuation [IsCoeffRing k v A] (a : A)
    [v.IsRankOneDiscrete] [v.IsTrivialOn k] {P : Place k F}
    (hP : 1 < P.valuation (algebraMap A F a)) : P = Place.ofValuation k v := by
  apply Place.eq_ofValuation_of_isEquiv (v := v)
  by_contra hne
  exact absurd ((P.valuation_le_one_iff _).mpr (IsCoeffRing.reg a P hne)) (not_le.mpr hP)

end Place
