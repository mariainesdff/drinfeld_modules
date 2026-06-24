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

/-- Triviality on `k` transfers from a valuation to the valuation of its valuation subring.
This is what lets `Place.ofValuationSubring` apply to `v.valuationSubring` for a valuation `v`
trivial on `k`. -/
instance Valuation.isTrivialOn_valuationSubring_valuation {Γ₀ B : Type*}
    [LinearOrderedCommGroupWithZero Γ₀] (A : Type*) [CommSemiring A] [Field B] [Algebra A B]
    (v : Valuation B Γ₀) [IsTrivialOn A v] : IsTrivialOn A v.valuationSubring.valuation :=
  (Valuation.isEquiv_valuation_valuationSubring v).isTrivialOn inferInstance

section CoeffRing

variable [Algebra k F] (P : Place k F)

/-- Given a place `P` of a field extension `F` of `k`, `coeffRing k R` is the `k`-subalgebra of
`F` of elements regular away from `P`, that is, consisting of elements `x : F` such that `x ∈ S`
for every place `S` of `F` over `k` with `Q ≠ R`. -/
def coeffRing : Subalgebra k F where
  carrier               := {x : F | ∀ (Q : Place k F) (_ : Q ≠ P), x ∈ Q.toValuationSubring}
  mul_mem' hx hy Q h    := mul_mem (hx Q h) (hy Q h)
  one_mem' Q _          := one_mem Q.toValuationSubring
  add_mem' ha hb Q h    := add_mem (ha Q h) (hb Q h)
  zero_mem' Q _         := zero_mem Q.toValuationSubring
  algebraMap_mem' c Q _ := Q.algebraMap_mem' c

variable {k R} in
theorem mem_coeffRing_iff {x : F} :
    x ∈ coeffRing k P ↔ ∀ (Q : Place k F) (_ : Q ≠ P), x ∈ Q.toValuationSubring :=
  Iff.rfl

theorem coeffRing_toSubring_eq_iInf :
    (coeffRing k P).toSubring =
      ⨅ (Q : {Q : Place k F // Q ≠ P}), Q.val.toValuationSubring.toSubring := by
  aesop (add norm [Subring.mem_iInf])

/-- `IsCoeffRing k P A` states that the `k`-algebra `A` is a coefficient ring for the place `P`:
its image in `F` is regular away from `P` (`reg`) and it is universal with this property
(`univ`). Equivalently, `A` is isomorphic to `coeffRing k R`. -/
class IsCoeffRing (A : Type*) [CommRing A] [Algebra A F] [FaithfulSMul A F] : Prop where
  /-- Regularity condition: every element of `A` is regular away from `P`. -/
  reg : ∀ (x : A) (Q : Place k F) (_ : Q ≠ P), algebraMap A F x ∈ Q.toValuationSubring
  /-- Universal condition: any algebra regular away from `P` factors through `A`. -/
  univ : ∀ (B : Type u) [CommRing B] [Algebra B F],
    (∀ (x : B) (Q : Place k F) (_ : Q ≠ P), algebraMap B F x ∈ Q.toValuationSubring) →
      ∃ (f : B →+* A), algebraMap B F = (algebraMap A F).comp f

instance coeffRing_isCoeffRing : IsCoeffRing k P (coeffRing k P) where
  reg x Q h := x.prop Q h
  univ := fun B _ _ hB ↦ ⟨RingHom.codRestrict (algebraMap B F) (coeffRing k P) hB, rfl⟩

section IsCoeffRing

variable (A : Type u) [CommRing A] [Algebra A F] [FaithfulSMul A F]
  [hA : IsCoeffRing k P A] (a : A)

-- NOTE: `Type u` is required.
/-- Any coefficient ring `A` for `P` is canonically isomorphic to `coeffRing k R`, via the
codomain-restricted structure map `A → F`. -/
noncomputable def isCoeffRingEquivCoeffRing :
    A ≃+* (coeffRing k P) := by
  refine RingEquiv.ofBijective (RingHom.codRestrict (algebraMap A F) (coeffRing k P) hA.1) ?_
  obtain ⟨f, hf⟩ := (coeffRing_isCoeffRing k P).2 A hA.1
  obtain ⟨g, hg⟩ := hA.2 _ (coeffRing_isCoeffRing k P).1
  have hf_eq : f = (RingHom.codRestrict (algebraMap A F) (coeffRing k P) hA.1) := by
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
      nth_rewrite 1 [hf, RingHom.comp_assoc, ← RingHom.comp_id (algebraMap (coeffRing k P) F)] at hg
      exact ((RingHom.Injective.right_cancellable (FaithfulSMul.algebraMap_injective ..)).mp hg)
    rw [Function.rightInverse_iff_comp]
    simp only [RingHom.ext_iff, RingHom.id_apply, RingHom.coe_comp, comp_apply] at this
    ext x
    simpa only [comp_apply, id_eq, SetLike.coe_eq_coe] using (this x).symm

lemma isCoeffRingEquivCoeffRing_apply :
    isCoeffRingEquivCoeffRing k P A a =
      RingHom.codRestrict (algebraMap A F) (coeffRing k P) hA.1 a := rfl

lemma algebraMap_isCoeffRingEquivCoeffRing :
    algebraMap (coeffRing k P) F (isCoeffRingEquivCoeffRing k P A a) = algebraMap A F a := rfl

lemma algebraMap_isCoeffRingEquivCoeffRing_symm (c : coeffRing k P) :
    algebraMap A F ((isCoeffRingEquivCoeffRing k P A).symm c) = algebraMap (coeffRing k P) F c := by
  have hc : c = isCoeffRingEquivCoeffRing k P A ((isCoeffRingEquivCoeffRing k P A).symm c) := by
    simp
  nth_rw 2 [hc]
  rw [algebraMap_isCoeffRingEquivCoeffRing k P A]

end IsCoeffRing

section pole

variable (A : Type u) [CommRing A] [Algebra A F]

variable {k} in
/-- A pole of `P` in `A` is an element of `A` whose image in `F` is not in `P`. -/
class Place.ExistsPole where
  /-- The chosen pole: an element of `A`. -/
  pole : A
  /-- The image of the pole in `F` does not lie in the valuation subring of `P`. -/
  algebraMap_pole_notMem : algebraMap A F pole ∉ P.toValuationSubring

section coeffRing

variable [p : P.ExistsPole (coeffRing k P)]

/-- A chosen pole of `P` inside `coeffRing k R`. -/
noncomputable abbrev coeffRing.pole := p.pole

lemma coeffRing.pole_spec : algebraMap _ F (coeffRing.pole k P) ∉ P.toValuationSubring :=
  p.algebraMap_pole_notMem

/-- The valuation-flavoured version of `coeffRing.pole_spec`: the pole has valuation `> 1`. -/
lemma coeffRing.one_lt_valuation_pole :
    1 < P.valuation (algebraMap _ F (coeffRing.pole k P)) := by
  rw [← not_le, P.toValuationSubring.valuation_le_one_iff]
  exact coeffRing.pole_spec k P

theorem coeffRing.pole_ne_zero : (coeffRing.pole k P) ≠ 0 := by
  intro h
  apply coeffRing.pole_spec k P
  simp [h]

variable {k}

theorem coeffRing.pole_ne_algebraMap (a : k) :
    (coeffRing.pole k P) ≠ algebraMap k _ a := by
  intro h
  apply coeffRing.pole_spec k P
  rw [h, ← IsScalarTower.algebraMap_apply]
  exact P.algebraMap_mem' a

-- This seems too specific, I would remove it.
theorem coeffRing.pole_add_algebraMap_ne_zero (a : k) :
    (coeffRing.pole k P) + algebraMap k _ a ≠ 0 := by
  rw [← sub_neg_eq_add, ne_eq, sub_eq_zero, ← _root_.map_neg]
  exact coeffRing.pole_ne_algebraMap P _

variable (k)

-- X : Why is this not an instance?
/-- A pole of `P` in `coeffRing k R` transports to a pole in any coefficient ring `A`, via the
isomorphism `isCoeffRingEquivCoeffRing`. -/
@[reducible] noncomputable def IsCoeffRing.existsPole [FaithfulSMul A F] [hcr : IsCoeffRing k P A] :
    Place.ExistsPole P A where
  pole := (isCoeffRingEquivCoeffRing k P A).symm p.pole
  algebraMap_pole_notMem := by
    simp only [algebraMap_isCoeffRingEquivCoeffRing_symm]
    exact p.algebraMap_pole_notMem

end coeffRing

end pole

end CoeffRing
