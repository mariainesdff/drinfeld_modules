/-
Copyright (c) 2026 María Inés de Frutos-Fernández, Xavier Généreux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: María Inés de Frutos-Fernández, Xavier Généreux
-/
import DrinfeldModules.ForMathlib.Algebra.Ring.Hom.Defs
import DrinfeldModules.ForMathlib.RingTheory.Valuation.Discrete.Basic
import Mathlib.FieldTheory.Finite.Valuation
import DrinfeldModules.Place

universe u

open IsDedekindDomain.HeightOneSpectrum Polynomial WithZero

-- NOTE: `Type u` is required for universe reasons (see `IsCoeffRing`).
variable (k : Type*) [Field k] {F : Type u} [Field F]

open Function Multiplicative Set Valuation

section CoeffRing

variable [Algebra k F] (S : ValuationSubring F)

/-- Given a valuation subring `S` of a field extension `F` of `k`, `coeffRing k R` is
the `k`-subalgebra of `F` of elements regular away from `S`, that is, consisting of
elements `x : F` such that `x ∈ P.toValuationSubring` for every place `P` of `F` over `k`
with `P.toValuationSubring ≠ S`. -/
def coeffRing : Subalgebra k F where
  carrier               := {x : F | ∀ (Q : Place k F) (_ : Q ≠ S), x ∈ Q.toValuationSubring}
  mul_mem' hx hy Q h    := mul_mem (hx Q h) (hy Q h)
  one_mem' Q _          := one_mem Q.toValuationSubring
  add_mem' ha hb Q h    := add_mem (ha Q h) (hb Q h)
  zero_mem' Q _         := zero_mem Q.toValuationSubring
  algebraMap_mem' c Q _ := Q.algebraMap_mem' c

variable {k R} in
theorem mem_coeffRing_iff {x : F} :
    x ∈ coeffRing k S ↔ ∀ (Q : Place k F) (_ : Q ≠ S), x ∈ Q.toValuationSubring :=
  Iff.rfl

theorem coeffRing_toSubring_eq_iInf :
    (coeffRing k S).toSubring =
      ⨅ (Q : {Q : Place k F // Q ≠ S}), Q.val.toValuationSubring.toSubring := by
  aesop (add norm [Subring.mem_iInf])

/-- `IsCoeffRing k S A` states that the `k`-algebra `A` is a coefficient ring for the place
associated to `S`: its image in `F` is regular away from `S` (`reg`) and it is universal
with this property (`univ`). Equivalently, `A` is isomorphic to `coeffRing k S`. -/
class IsCoeffRing (A : Type*) [CommRing A] [Algebra A F] [FaithfulSMul A F] : Prop where
  /-- Regularity condition: every element of `A` is regular away from `S`. -/
  reg : ∀ (x : A) (Q : Place k F) (_ : Q ≠ S), algebraMap A F x ∈ Q.toValuationSubring
  /-- Universal condition: any algebra regular away from `S` factors through `A`. -/
  univ : ∀ (B : Type u) [CommRing B] [Algebra B F],
    (∀ (x : B) (Q : Place k F) (_ : Q ≠ S), algebraMap B F x ∈ Q.toValuationSubring) →
      ∃ (f : B →+* A), algebraMap B F = (algebraMap A F).comp f

instance coeffRing_isCoeffRing : IsCoeffRing k S (coeffRing k S) where
  reg x Q h := x.prop Q h
  univ := fun B _ _ hB ↦ ⟨RingHom.codRestrict (algebraMap B F) (coeffRing k S) hB, rfl⟩

section IsCoeffRing

variable (A : Type u) [CommRing A] [Algebra A F] [FaithfulSMul A F]
  [hA : IsCoeffRing k S A] (a : A)

-- NOTE: `Type u` is required.
/-- Any coefficient ring `A` for `S` is canonically isomorphic to `coeffRing k S`, via the
codomain-restricted structure map `A → F`. -/
noncomputable def isCoeffRingEquivCoeffRing :
    A ≃+* (coeffRing k S) := by
  refine RingEquiv.ofBijective (RingHom.codRestrict (algebraMap A F) (coeffRing k S) hA.1) ?_
  obtain ⟨f, hf⟩ := (coeffRing_isCoeffRing k S).2 A hA.1
  obtain ⟨g, hg⟩ := hA.2 _ (coeffRing_isCoeffRing k S).1
  have hf_eq : f = (RingHom.codRestrict (algebraMap A F) (coeffRing k S) hA.1) := by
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
      nth_rewrite 1 [hf, RingHom.comp_assoc, ← RingHom.comp_id (algebraMap (coeffRing k S) F)] at hg
      exact ((RingHom.Injective.right_cancellable (FaithfulSMul.algebraMap_injective ..)).mp hg)
    rw [Function.rightInverse_iff_comp]
    simp only [RingHom.ext_iff, RingHom.id_apply, RingHom.coe_comp, comp_apply] at this
    ext x
    simpa only [comp_apply, id_eq, SetLike.coe_eq_coe] using (this x).symm

lemma isCoeffRingEquivCoeffRing_apply :
    isCoeffRingEquivCoeffRing k S A a =
      RingHom.codRestrict (algebraMap A F) (coeffRing k S) hA.1 a := rfl

lemma algebraMap_isCoeffRingEquivCoeffRing :
    algebraMap (coeffRing k S) F (isCoeffRingEquivCoeffRing k S A a) = algebraMap A F a := rfl

lemma algebraMap_isCoeffRingEquivCoeffRing_symm (c : coeffRing k S) :
    algebraMap A F ((isCoeffRingEquivCoeffRing k S A).symm c) = algebraMap (coeffRing k S) F c := by
  have hc : c = isCoeffRingEquivCoeffRing k S A ((isCoeffRingEquivCoeffRing k S A).symm c) := by
    simp
  nth_rw 2 [hc]
  rw [algebraMap_isCoeffRingEquivCoeffRing k S A]

end IsCoeffRing

section pole

variable (A : Type u) [CommRing A] [Algebra A F]

variable {k} in
/-- A pole of `S` in `A` is an element of `A` whose image in `F` is not in `S`. -/
class ValuationSubring.ExistsPole where
  /-- The chosen pole: an element of `A`. -/
  pole : A
  /-- The image of the pole in `F` does not lie in the valuation subring of `S`. -/
  algebraMap_pole_notMem : algebraMap A F pole ∉ S

section coeffRing

variable [p : S.ExistsPole (coeffRing k S)]

/-- A chosen pole of `S` inside `coeffRing k R`. -/
noncomputable abbrev coeffRing.pole := p.pole

lemma coeffRing.pole_spec : algebraMap _ F (coeffRing.pole k S) ∉ S :=
  p.algebraMap_pole_notMem

/-- The valuation-flavoured version of `coeffRing.pole_spec`: the pole has valuation `> 1`. -/
lemma coeffRing.one_lt_valuation_pole :
    1 < S.valuation (algebraMap _ F (coeffRing.pole k S)) := by
  rw [← not_le, S.valuation_le_one_iff]
  exact coeffRing.pole_spec k S

theorem coeffRing.pole_ne_zero : (coeffRing.pole k S) ≠ 0 := by
  intro h
  apply coeffRing.pole_spec k S
  simp [h]

variable {k}

theorem coeffRing.pole_ne_algebraMap [S.valuation.IsTrivialOn k] (a : k) :
    (coeffRing.pole k S) ≠ algebraMap k _ a := by
  intro h
  apply coeffRing.pole_spec k S
  rw [h, ← IsScalarTower.algebraMap_apply]
  exact S.algebraMap_mem_of_isTrivialOn a

-- This seems too specific, I would remove it.
theorem coeffRing.pole_add_algebraMap_ne_zero [S.valuation.IsTrivialOn k] (a : k) :
    (coeffRing.pole k S) + algebraMap k _ a ≠ 0 := by
  rw [← sub_neg_eq_add, ne_eq, sub_eq_zero, ← _root_.map_neg]
  exact coeffRing.pole_ne_algebraMap S _

variable (k)

-- X : Why is this not an instance?
/-- A pole of `S` in `coeffRing k R` transports to a pole in any coefficient ring `A`, via the
isomorphism `isCoeffRingEquivCoeffRing`. -/
@[reducible] noncomputable def IsCoeffRing.existsPole [FaithfulSMul A F] [hcr : IsCoeffRing k S A] :
    S.ExistsPole A where
  pole := (isCoeffRingEquivCoeffRing k S A).symm p.pole
  algebraMap_pole_notMem := by
    simp only [algebraMap_isCoeffRingEquivCoeffRing_symm]
    exact p.algebraMap_pole_notMem

end coeffRing

end pole

end CoeffRing
