/-
Copyright (c) 2026 María Inés de Frutos-Fernández, Xavier Généreux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: María Inés de Frutos-Fernández, Xavier Généreux
-/
import DrinfeldModules.ForMathlib.Algebra.Ring.Hom.Defs
import DrinfeldModules.ForMathlib.RingTheory.Valuation.Discrete.Basic
import Mathlib.FieldTheory.Finite.Valuation

universe u

open Polynomial WithZero

variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]

instance Valuation.setoidIsEquiv {F : Type*} [Ring F] : Setoid (Valuation F Γ) where
  r := IsEquiv
  iseqv := ⟨fun _ ↦ IsEquiv.refl, (IsEquiv.symm ·), (IsEquiv.trans · ·)⟩

-- NOTE: `Type u` is required for universe reasons (see `IsCoeffRing`).
variable (k : Type*) [Field k] {F : Type u} [Field F] (v : Valuation F Γ)

open Function Multiplicative Set Valuation

section CoeffRing

/-- Given a valuation `v : Valuation F Γ` on a field extension of `k`, `coeffRing k v` is the
`k`-subalgebra of `F` of elements regular away from `v`, that is, consisting on elements `x : F`
such that `w x ≤ 1` for every discrete valuation on `F` which is trivial on constants and not
equivalent to `v`. -/
def coeffRing [Algebra k F] : Subalgebra k F where
  carrier   := {x : F | ∀ (w : Valuation F Γ) [IsTrivialOn k w] [w.IsRankOneDiscrete]
    (_ : ¬ w.IsEquiv v), w x ≤ 1}
  mul_mem'  := fun hx hy w hw htw hwv ↦ by
    simp only [mem_setOf_eq, _root_.map_mul] at hx hy ⊢
    exact mul_le_one₀ (hx w hwv) (zero_le) (hy w hwv)
  one_mem'  := by simp [mem_setOf_eq, _root_.map_one, implies_true]
  add_mem' ha hb w hw htw hwv := le_trans (w.map_add _ _) (max_le (ha w hwv) (hb w hwv))
  zero_mem' := by simp [mem_setOf_eq, _root_.map_zero, implies_true]
  algebraMap_mem' x w _ _ _ := by
    by_cases hx : x = 0
    · simp [hx]
    · exact le_of_eq (IsTrivialOn.eq_one _ hx)

theorem coeffRing_toSubring_eq_iInf [Algebra k F] (v : Valuation F Γ) :
    (coeffRing k v).toSubring = ⨅ (x : {w : Valuation F Γ //
      IsTrivialOn k w ∧ w.IsRankOneDiscrete ∧ ¬ w.IsEquiv v}),
        x.val.valuationSubring.toSubring := by
  aesop (add norm [Subring.mem_iInf])

theorem coeffRing_toSubring_eq_iInf_quotient [Algebra k F] (v : Valuation F ℤᵐ⁰) :
    (coeffRing k v).toSubring =
      ⨅ (x : {w : Quotient setoidIsEquiv // w.out.IsRankOneDiscrete ∧
        IsTrivialOn k w.out ∧ w ≠ ⟦v⟧}), x.val.out.valuationSubring.toSubring := by
  ext x
  constructor
  · aesop (add norm [Subring.mem_iInf, Quotient.eq_mk_iff_out])
  · intro hx
    rw [Subring.mem_iInf] at hx
    intro w ht hd hw
    have hEquiv : w.IsEquiv ⟦w⟧.out := Setoid.symm (Quotient.mk_out w)
    replace ht : IsTrivialOn k (⟦w⟧ : Quotient setoidIsEquiv).out :=
      hEquiv.isTrivialOn (by infer_instance)
    simpa [Valuation.IsEquiv.le_one_iff_le_one hEquiv] using hx
      ⟨⟦w⟧, isRankOneDiscrete_of_isEquiv hEquiv (hv := hd), ht, by simpa [Quotient.eq]⟩

theorem coeffRing_toSubring_eq_iInf_quotient_of_fintype [Finite k] [Algebra k F]
    (v : Valuation F ℤᵐ⁰) : (coeffRing k v).toSubring =
      ⨅ (x : {w : Quotient setoidIsEquiv // w.out.IsRankOneDiscrete ∧ w ≠ ⟦v⟧}),
    x.val.out.valuationSubring.toSubring := by
  rw [coeffRing_toSubring_eq_iInf_quotient]
  aesop (add norm [Subring.mem_iInf])

class IsCoeffRing (A : Type*) [CommRing A] [Algebra A F] [FaithfulSMul A F] [Algebra k F] :
    Prop where
  /- Regularity condition. -/
  reg : ∀ (x : A) (w : Valuation F Γ) [IsTrivialOn k w] [w.IsRankOneDiscrete]
    (_ : ¬ w.IsEquiv v), w (algebraMap A F x) ≤ 1
  /- Universal condition. -/
  univ : ∀ (B : Type u) [CommRing B] [Algebra B F],
    (∀ (x : B) (w : Valuation F Γ) [IsTrivialOn k w] [w.IsRankOneDiscrete]
      (_ : ¬ w.IsEquiv v), w (algebraMap B F x) ≤ 1) →
        ∃ (f : B →+* A), algebraMap B F = (algebraMap A F).comp f

set_option backward.isDefEq.respectTransparency false in
instance coeffRing_isCoeffRing [Algebra k F] : IsCoeffRing k v (coeffRing k v) where
  reg x w _ _ hwv := x.prop w hwv
  univ := fun B _ _ hB ↦ ⟨RingHom.codRestrict (algebraMap B F) (coeffRing k v) hB, rfl⟩

section IsCoeffRing

variable [Algebra k F] (A : Type u) [CommRing A] [Algebra A F] [FaithfulSMul A F]
  [hA : IsCoeffRing k v A] (a : A)

set_option backward.isDefEq.respectTransparency false in
-- NOTE: `Type u` is required.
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
      exact ((RingHom.cancel_left
        (FaithfulSMul.algebraMap_injective ..)).mp hf).symm
    rw [Function.leftInverse_iff_comp]
    simp only [RingHom.ext_iff, RingHom.coe_comp, comp_apply, RingHom.id_apply] at this
    ext x
    simpa only [comp_apply, id_eq] using this x
  · have : RingHom.id _ = f.comp g := by
      nth_rewrite 1 [hf, RingHom.comp_assoc, ← RingHom.comp_id (algebraMap (coeffRing k v) F)] at hg
      exact ((RingHom.cancel_left (FaithfulSMul.algebraMap_injective ..)).mp hg)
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

end IsCoeffRing

section pole

variable [Algebra k F] (A : Type u) [CommRing A] [Algebra A F]

class Valuation.ExistsPole where
  pole : A
  one_lt_valuation_pole : 1 < v (algebraMap A F pole)

section coeffRing

set_option backward.isDefEq.respectTransparency false

variable [p : v.ExistsPole (coeffRing k v)]

noncomputable abbrev coeffRing.pole := p.pole

lemma coeffRing.pole_spec : 1 < v (algebraMap _ F (coeffRing.pole k v)) := p.one_lt_valuation_pole

theorem coeffRing.pole_ne_zero : (coeffRing.pole k v) ≠ 0 := by
  have := coeffRing.pole_spec k v
  aesop

variable {k}

theorem coeffRing.pole_ne_algebraMap (a : k) [IsTrivialOn k v] :
    (coeffRing.pole k v) ≠ algebraMap k _ a := by
  intro h
  replace h := congr(v $h)
  simp [-map_eq_zero] at h
  by_cases h0 : a = 0
  · simp_all [coeffRing.pole_ne_zero]
  · simp [IsTrivialOn.eq_one _ h0] at h
    exact (coeffRing.pole_spec k v).ne h.symm

-- This seems too specific, I would remove it.
theorem coeffRing.pole_add_algebraMap_ne_zero (a : k) [IsTrivialOn k v] :
    (coeffRing.pole k v) + algebraMap k _ a ≠ 0 := by
  rw [← sub_neg_eq_add, ne_eq, sub_eq_zero, ← _root_.map_neg]
  exact coeffRing.pole_ne_algebraMap v _

variable (k)

@[implicit_reducible]
noncomputable def IsCoeffRing.existsPole [FaithfulSMul A F] [hcr : IsCoeffRing k v A] :
    Valuation.ExistsPole v A where
  pole := (isCoeffRingEquivCoeffRing k v A).symm p.pole
  one_lt_valuation_pole := by simp only [algebraMap_isCoeffRingEquivCoeffRing_symm,
    p.one_lt_valuation_pole]

end coeffRing

end pole

end CoeffRing
