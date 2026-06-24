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

variable [Algebra k F] (R : Place k F)

/-- Given a place `R` of a field extension `F` of `k`, `coeffRing k R` is the `k`-subalgebra of
`F` of elements regular away from `R`, that is, consisting of elements `x : F` such that `x ∈ S`
for every place `S` of `F` over `k` with `S ≠ R`. -/
def coeffRing : Subalgebra k F where
  carrier               := {x : F | ∀ (S : Place k F) (_ : S ≠ R), x ∈ S.toValuationSubring}
  mul_mem' hx hy S h    := mul_mem (hx S h) (hy S h)
  one_mem' S _          := one_mem S.toValuationSubring
  add_mem' ha hb S h    := add_mem (ha S h) (hb S h)
  zero_mem' S _         := zero_mem S.toValuationSubring
  algebraMap_mem' c S _ := S.algebraMap_mem' c

variable {k R} in
theorem mem_coeffRing_iff {x : F} :
    x ∈ coeffRing k R ↔ ∀ (S : Place k F), S ≠ R → x ∈ S.toValuationSubring :=
  Iff.rfl

theorem coeffRing_toSubring_eq_iInf :
    (coeffRing k R).toSubring =
      ⨅ (S : {S : Place k F // S ≠ R}), S.val.toValuationSubring.toSubring := by
  aesop (add norm [Subring.mem_iInf])

/-- `IsCoeffRing k R A` states that the `k`-algebra `A` is a coefficient ring for the place `R`:
its image in `F` is regular away from `R` (`reg`) and it is universal with this property
(`univ`). Equivalently, `A` is isomorphic to `coeffRing k R`. -/
class IsCoeffRing (A : Type*) [CommRing A] [Algebra A F] [FaithfulSMul A F] : Prop where
  /-- Regularity condition: every element of `A` is regular away from `R`. -/
  reg : ∀ (x : A) (S : Place k F) (_ : S ≠ R), algebraMap A F x ∈ S.toValuationSubring
  /-- Universal condition: any algebra regular away from `R` factors through `A`. -/
  univ : ∀ (B : Type u) [CommRing B] [Algebra B F],
    (∀ (x : B) (S : Place k F) (_ : S ≠ R), algebraMap B F x ∈ S.toValuationSubring) →
      ∃ (f : B →+* A), algebraMap B F = (algebraMap A F).comp f

instance coeffRing_isCoeffRing : IsCoeffRing k R (coeffRing k R) where
  reg x S h := x.prop S h
  univ := fun B _ _ hB ↦ ⟨RingHom.codRestrict (algebraMap B F) (coeffRing k R) hB, rfl⟩

section IsCoeffRing

variable (A : Type u) [CommRing A] [Algebra A F] [FaithfulSMul A F]
  [hA : IsCoeffRing k R A] (a : A)

-- NOTE: `Type u` is required.
/-- Any coefficient ring `A` for `R` is canonically isomorphic to `coeffRing k R`, via the
codomain-restricted structure map `A → F`. -/
noncomputable def isCoeffRingEquivCoeffRing :
    A ≃+* (coeffRing k R) := by
  refine RingEquiv.ofBijective (RingHom.codRestrict (algebraMap A F) (coeffRing k R) hA.1) ?_
  obtain ⟨f, hf⟩ := (coeffRing_isCoeffRing k R).2 A hA.1
  obtain ⟨g, hg⟩ := hA.2 _ (coeffRing_isCoeffRing k R).1
  have hf_eq : f = (RingHom.codRestrict (algebraMap A F) (coeffRing k R) hA.1) := by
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
      nth_rewrite 1 [hf, RingHom.comp_assoc, ← RingHom.comp_id (algebraMap (coeffRing k R) F)] at hg
      exact ((RingHom.Injective.right_cancellable (FaithfulSMul.algebraMap_injective ..)).mp hg)
    rw [Function.rightInverse_iff_comp]
    simp only [RingHom.ext_iff, RingHom.id_apply, RingHom.coe_comp, comp_apply] at this
    ext x
    simpa only [comp_apply, id_eq, SetLike.coe_eq_coe] using (this x).symm

lemma isCoeffRingEquivCoeffRing_apply :
    isCoeffRingEquivCoeffRing k R A a =
      RingHom.codRestrict (algebraMap A F) (coeffRing k R) hA.1 a := rfl

lemma algebraMap_isCoeffRingEquivCoeffRing :
    algebraMap (coeffRing k R) F (isCoeffRingEquivCoeffRing k R A a) = algebraMap A F a := rfl

lemma algebraMap_isCoeffRingEquivCoeffRing_symm (c : coeffRing k R) :
    algebraMap A F ((isCoeffRingEquivCoeffRing k R A).symm c) = algebraMap (coeffRing k R) F c := by
  have hc : c = isCoeffRingEquivCoeffRing k R A ((isCoeffRingEquivCoeffRing k R A).symm c) := by
    simp
  nth_rw 2 [hc]
  rw [algebraMap_isCoeffRingEquivCoeffRing k R A]

end IsCoeffRing

section pole

variable (A : Type u) [CommRing A] [Algebra A F]

variable {k} in
/-- A pole of `R` in `A` is an element of `A` whose image in `F` is not in `R`. -/
class Place.ExistsPole where
  /-- The chosen pole: an element of `A`. -/
  pole : A
  /-- The image of the pole in `F` does not lie in the valuation subring of `R`. -/
  algebraMap_pole_notMem : algebraMap A F pole ∉ R.toValuationSubring

section coeffRing

variable [p : R.ExistsPole (coeffRing k R)]

/-- A chosen pole of `R` inside `coeffRing k R`. -/
noncomputable abbrev coeffRing.pole := p.pole

lemma coeffRing.pole_spec : algebraMap _ F (coeffRing.pole k R) ∉ R.toValuationSubring :=
  p.algebraMap_pole_notMem

/-- The valuation-flavoured version of `coeffRing.pole_spec`: the pole has valuation `> 1`. -/
lemma coeffRing.one_lt_valuation_pole :
    1 < R.valuation (algebraMap _ F (coeffRing.pole k R)) := by
  rw [← not_le, R.toValuationSubring.valuation_le_one_iff]
  exact coeffRing.pole_spec k R

theorem coeffRing.pole_ne_zero : (coeffRing.pole k R) ≠ 0 := by
  intro h
  apply coeffRing.pole_spec k R
  simp [h]

variable {k}

theorem coeffRing.pole_ne_algebraMap (a : k) :
    (coeffRing.pole k R) ≠ algebraMap k _ a := by
  intro h
  apply coeffRing.pole_spec k R
  rw [h, ← IsScalarTower.algebraMap_apply]
  exact R.algebraMap_mem' a

-- This seems too specific, I would remove it.
theorem coeffRing.pole_add_algebraMap_ne_zero (a : k) :
    (coeffRing.pole k R) + algebraMap k _ a ≠ 0 := by
  rw [← sub_neg_eq_add, ne_eq, sub_eq_zero, ← _root_.map_neg]
  exact coeffRing.pole_ne_algebraMap R _

variable (k)

-- X : Why is this not an instance?
/-- A pole of `R` in `coeffRing k R` transports to a pole in any coefficient ring `A`, via the
isomorphism `isCoeffRingEquivCoeffRing`. -/
@[reducible] noncomputable def IsCoeffRing.existsPole [FaithfulSMul A F] [hcr : IsCoeffRing k R A] :
    Place.ExistsPole R A where
  pole := (isCoeffRingEquivCoeffRing k R A).symm p.pole
  algebraMap_pole_notMem := by
    simp only [algebraMap_isCoeffRingEquivCoeffRing_symm]
    exact p.algebraMap_pole_notMem

end coeffRing

end pole

end CoeffRing
