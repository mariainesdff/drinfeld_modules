/-
Copyright (c) 2026 María Inés de Frutos-Fernández, Xavier Généreux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: María Inés de Frutos-Fernández, Xavier Généreux
-/
import DrinfeldModules.ForMathlib.Algebra.Ring.Hom.Defs
import DrinfeldModules.ForMathlib.RingTheory.Valuation.Discrete.Basic
import DrinfeldModules.ForMathlib.RingTheory.Valuation.ValuationSubring.IsTrivialOn
import Mathlib.FieldTheory.Finite.Valuation

/-! # Coefficient rings of Drinfeld modules -/

universe u

open Polynomial WithZero

-- NOTE: `Type u` is required for universe reasons (see `IsCoeffRing`).
variable (k : Type*) [Field k] {F : Type u} [Field F] (R : ValuationSubring F)

open Function Multiplicative Set Valuation

/-- A valuation `v` on `F` is trivial on the subfield `k` iff the image of `k` is contained in
its valuation subring. -/
lemma Valuation.isTrivialOn_iff_mem_valuationSubring {Γ₀ B : Type*}
    [LinearOrderedCommGroupWithZero Γ₀] (A : Type*) [Field A] [Field B] [Algebra A B]
    (v : Valuation B Γ₀) :
    IsTrivialOn A v ↔ ∀ a : A, algebraMap A B a ∈ v.valuationSubring :=
  ⟨fun _ a ↦ (v.mem_valuationSubring_iff _).mpr (by simp),
    fun hA ↦ .of_le_one v fun a ↦ (v.mem_valuationSubring_iff _).mp (hA a)⟩

-- /-- If the valuation of `S` is trivial on the subfield `k`, then the image of `k` in `F` is
-- contained in `S`. -/
-- lemma ValuationSubring.algebraMap_mem_of_isTrivialOn {k F : Type*} [Field k] [Field F]
--     [Algebra k F] (S : ValuationSubring F) [h : IsTrivialOn k S.valuation] (c : k) :
--     algebraMap k F c ∈ S := by
--   have hc := (Valuation.isTrivialOn_iff_mem_valuationSubring k S.valuation).mp h c
--   rwa [S.valuationSubring_valuation] at hc

/-- Conversely, if the image of `k` in `F` is contained in `S`, then `S`'s valuation is trivial
on `k`. -/
lemma ValuationSubring.isTrivialOn_of_algebraMap_mem {k F : Type*} [Field k] [Field F]
    [Algebra k F] (S : ValuationSubring F) (h : ∀ c : k, algebraMap k F c ∈ S) :
    IsTrivialOn k S.valuation := by
  rw [Valuation.isTrivialOn_iff_mem_valuationSubring k S.valuation]
  simpa only [S.valuationSubring_valuation] using h

-- /-- Triviality on `k` transfers from a valuation to the valuation of its valuation subring. -/
-- instance Valuation.isTrivialOn_valuationSubring_valuation {Γ₀ B : Type*}
--     [LinearOrderedCommGroupWithZero Γ₀] (A : Type*) [CommSemiring A] [Field B] [Algebra A B]
--     (v : Valuation B Γ₀) [IsTrivialOn A v] : IsTrivialOn A v.valuationSubring.valuation :=
--   (Valuation.isEquiv_valuation_valuationSubring v).isTrivialOn inferInstance

section CoeffRing

/-- Given a valuation subring `R` of a field extension `F` of `k`, `coeffRing k R` is the
`k`-subalgebra of `F` of elements regular away from `R`, that is, consisting of elements `x : F`
such that `x ∈ S` for every valuation subring `S` of `F` whose valuation is trivial on `k`, such
that `S` is a discrete valuation ring and `S ≠ R`. -/
def coeffRing [Algebra k F] : Subalgebra k F where
  carrier   := {x : F | ∀ (S : ValuationSubring F) [IsTrivialOn k S.valuation]
      [IsDiscreteValuationRing S] (_ : S ≠ R), x ∈ S}
  mul_mem'  := fun hx hy S _ _ h ↦ mul_mem (hx S h) (hy S h)
  one_mem'  := fun _ _ _ _ ↦ one_mem _
  add_mem'  := fun ha hb S _ _ h ↦ add_mem (ha S h) (hb S h)
  zero_mem' := fun _ _ _ _ ↦ zero_mem _
  algebraMap_mem' := fun x S _ _ _ ↦ S.algebraMap_mem_of_isTrivialOn x

theorem coeffRing_toSubring_eq_iInf [Algebra k F] :
    (coeffRing k R).toSubring = ⨅ (S : {S : ValuationSubring F //
      IsTrivialOn k S.valuation ∧ IsDiscreteValuationRing S ∧ S ≠ R}),
        S.val.toSubring := by
  aesop (add norm [Subring.mem_iInf])

class IsCoeffRing (A : Type*) [CommRing A] [Algebra A F] [FaithfulSMul A F]
    [Algebra k F] : Prop where
  /- Regularity condition. -/
  reg : ∀ (x : A) (S : ValuationSubring F) [IsTrivialOn k S.valuation]
    [IsDiscreteValuationRing S] (_ : S ≠ R), algebraMap A F x ∈ S
  /- Universal condition. -/
  univ : ∀ (B : Type u) [CommRing B] [Algebra B F],
    (∀ (x : B) (S : ValuationSubring F) [IsTrivialOn k S.valuation]
      [IsDiscreteValuationRing S] (_ : S ≠ R), algebraMap B F x ∈ S) →
        ∃ (f : B →+* A), algebraMap B F = (algebraMap A F).comp f

instance coeffRing_isCoeffRing [Algebra k F] : IsCoeffRing k R (coeffRing k R) where
  reg x S _ _ h := x.prop S h
  univ := fun B _ _ hB ↦ ⟨RingHom.codRestrict (algebraMap B F) (coeffRing k R) hB, rfl⟩

section IsCoeffRing

variable [Algebra k F] (A : Type u) [CommRing A] [Algebra A F] [FaithfulSMul A F]
  [hA : IsCoeffRing k R A] (a : A)

-- NOTE: `Type u` is required.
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
      exact ((RingHom.cancel_left (FaithfulSMul.algebraMap_injective ..)).mp
        hf).symm
    rw [Function.leftInverse_iff_comp]
    simp only [RingHom.ext_iff, RingHom.coe_comp, comp_apply, RingHom.id_apply] at this
    ext x
    simpa only [comp_apply, id_eq] using this x
  · have : RingHom.id _ = f.comp g := by
      nth_rewrite 1 [hf, RingHom.comp_assoc, ← RingHom.comp_id (algebraMap (coeffRing k R) F)] at hg
      exact ((RingHom.cancel_left (FaithfulSMul.algebraMap_injective ..)).mp hg)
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

variable [Algebra k F] (A : Type u) [CommRing A] [Algebra A F]

/-- A pole of `R` in `A` is an element of `A` whose image in `F` is not in `R`. -/
class ValuationSubring.ExistsPole where
  pole : A
  algebraMap_pole_notMem : algebraMap A F pole ∉ R

section coeffRing

set_option backward.isDefEq.respectTransparency false

variable [p : R.ExistsPole (coeffRing k R)]

noncomputable abbrev coeffRing.pole := p.pole

lemma coeffRing.pole_spec : algebraMap _ F (coeffRing.pole k R) ∉ R := p.algebraMap_pole_notMem

/-- The valuation-flavoured version of `coeffRing.pole_spec`: the pole has valuation `> 1`. -/
lemma coeffRing.one_lt_valuation_pole :
    1 < R.valuation (algebraMap _ F (coeffRing.pole k R)) := by
  rw [← not_le, ← Valuation.mem_valuationSubring_iff, R.valuationSubring_valuation]
  exact coeffRing.pole_spec k R

theorem coeffRing.pole_ne_zero : (coeffRing.pole k R) ≠ 0 := by
  intro h
  apply coeffRing.pole_spec k R
  simp [h]

variable {k}

theorem coeffRing.pole_ne_algebraMap (a : k) [IsTrivialOn k R.valuation] :
    (coeffRing.pole k R) ≠ algebraMap k _ a := by
  intro h
  apply coeffRing.pole_spec k R
  rw [h]
  simp only [← IsScalarTower.algebraMap_apply]
  exact R.algebraMap_mem_of_isTrivialOn a

-- This seems too specific, I would remove it.
theorem coeffRing.pole_add_algebraMap_ne_zero (a : k) [IsTrivialOn k R.valuation] :
    (coeffRing.pole k R) + algebraMap k _ a ≠ 0 := by
  rw [← sub_neg_eq_add, ne_eq, sub_eq_zero, ← _root_.map_neg]
  exact coeffRing.pole_ne_algebraMap R _

variable (k)

@[reducible] noncomputable def IsCoeffRing.existsPole [FaithfulSMul A F] [hcr : IsCoeffRing k R A] :
    ValuationSubring.ExistsPole R A where
  pole := (isCoeffRingEquivCoeffRing k R A).symm p.pole
  algebraMap_pole_notMem := by
    simp only [algebraMap_isCoeffRingEquivCoeffRing_symm]
    exact p.algebraMap_pole_notMem

end coeffRing

end pole

end CoeffRing
