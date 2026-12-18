/-
Copyright (c) 2026 María Inés de Frutos-Fernández, Xavier Généreux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: María Inés de Frutos-Fernández, Xavier Généreux
-/
import DrinfeldModules.Place.Basic

/-! # Coefficient rings of Drinfeld modules

We fix a field extension `F/k`, a `LinearOrderedCommGroupWithZero Γ` and a valuation
`v : Valuation F Γ`.

## Main definitions

* `Valuation.coeffRing`: given a valuation `v` on a field extension `F` of `k`, `v.coeffRing k` is
  the `k`-subalgebra of `F` consisting of elements `x : F` such that `x ∈ Q.toValuationSubring` for
  every place `Q` of `F` over `k` whose valuation is not equivalent to `v`.
* `Valuation.IsCoeffRing`: `v.IsCoeffRing k A` states that the `k`-algebra `A` is a coefficient
  ring for `v`, i.e., its image in `F` is regular away from `v` and it is universal among the rings
  with this property.
* `Valuation.isCoeffRingEquivCoeffRing`: a coefficient ring `A` for `v` is canonically isomorphic
  to `v.coeffRing k`, via the codomain-restricted structure map `A → F`.
* `Valuation.NonInteger`: an element of `A` is non-integral at `v` if its image in `F` has valuation
  greater than `1`.

## Main results

* `Valuation.coeffRing_toSubring_eq_iInf`: the coefficient ring of `v` is equal to the intersection
  of the valuation subrings of all places not equivalent to `v`.
* `Valuation.coeffRing_isCoeffRing`: `v.coeffRing k` is a coefficient ring for `v`.

## Tags

valuation, coeffRing, nonInteger

-/

universe u

open IsDedekindDomain.HeightOneSpectrum Polynomial WithZero

-- NOTE: `F : Type u` is required (see `IsCoeffRing`).
variable (k : Type*) [Field k] {F : Type u} [Field F]

open Function Multiplicative Set

namespace Valuation

section CoeffRing

variable [Algebra k F] {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ)

/-- Given a valuation `v` on a field extension `F` of `k`, `v.coeffRing k` is the
  `k`-subalgebra of `F` consisting of elements regular away from `v`, that is, of those `x : F`
  such that `x ∈ Q.toValuationSubring` for every place `Q` of `F` over `k` whose valuation is not
  equivalent to `v`. -/
def coeffRing : Subalgebra k F where
  carrier :=
    {x : F | ∀ (Q : Place k F) (_ : ¬ Q.valuation.IsEquiv v), x ∈ Q.toValuationSubring}
  mul_mem' hx hy Q h    := mul_mem (hx Q h) (hy Q h)
  one_mem' Q _          := one_mem Q.toValuationSubring
  add_mem' ha hb Q h    := add_mem (ha Q h) (hb Q h)
  zero_mem' Q _         := zero_mem Q.toValuationSubring
  algebraMap_mem' c Q _ := Q.algebraMap_mem' c

variable {k R} in
theorem mem_coeffRing_iff {x : F} :
    x ∈ v.coeffRing k ↔ ∀ (Q : Place k F) (_ : ¬ Q.valuation.IsEquiv v), x ∈ Q.toValuationSubring :=
  Iff.rfl

variable {k R v} in
theorem coeffRing_eq_of_isEquiv {Γ' : Type*} [LinearOrderedCommGroupWithZero Γ']
    {w : Valuation F Γ'} (h : v.IsEquiv w) :
    v.coeffRing k = w.coeffRing k := by
  have heq (Q : Place k F) : Q.valuation.IsEquiv v ↔ Q.valuation.IsEquiv w :=
    ⟨fun hv ↦ hv.trans h, fun hw ↦ hw.trans h.symm⟩
  ext x
  simp [mem_coeffRing_iff, heq]

/-- The coefficient ring of `v` is equal to the intersection of the valuation subrings of all
  places not equivalent to `v`. -/
theorem coeffRing_toSubring_eq_iInf :
    (v.coeffRing k).toSubring =
      ⨅ (Q : {Q : Place k F // ¬ Q.valuation.IsEquiv v}), Q.val.toValuationSubring.toSubring := by
  aesop (add norm [Subring.mem_iInf])

/-- `v.IsCoeffRing k A` states that the `k`-algebra `A` is a coefficient ring for `v`: its image in
  `F` is regular away from `v` (`reg`) and it is universal among the rings with this property
  (`univ`). Equivalently, `A` is isomorphic to `v.coeffRing k` (see `isCoeffRing_of_ringEquiv` and
  `isCoeffRingEquivCoeffRing`).

  NOTE: We need to impose a universe constraint: `F : Type u` and the universal quantifier in the
  `univ` fields runs over all commutative rings of `Type u`. Without this restriction, Lean would
  not be able to infer the correct universe levels in declarations using `IsCoeffRing`. -/
class IsCoeffRing (A : Type*) [CommRing A] [Algebra A F] [FaithfulSMul A F] : Prop where
  /-- Regularity condition: every element of `A` is regular away from `v`. -/
  reg : ∀ (x : A), algebraMap A F x ∈ v.coeffRing k
  /-- Universal property: any algebra regular away from `v` factors through `A`. -/
  univ : ∀ (B : Type u) [CommRing B] [Algebra B F], (∀ (x : B), algebraMap B F x ∈ v.coeffRing k) →
    ∃ (f : B →+* A), algebraMap B F = (algebraMap A F).comp f

lemma isCoeffRing_of_ringEquiv {A : Type*} [CommRing A] [Algebra A F] [FaithfulSMul A F]
    (f : A ≃+* v.coeffRing k) (hf : (algebraMap A F).comp f.symm = algebraMap (v.coeffRing k) F) :
    v.IsCoeffRing k A where
  reg a P hP := by
    simp only [RingHom.ext_iff, RingHom.coe_comp, RingHom.coe_coe, comp_apply,
      Subalgebra.algebraMap_apply, Subtype.forall] at hf
    rw [← f.symm_apply_apply a, hf (f a)]
    exact v.mem_coeffRing_iff.mp (f a).property P hP
  univ B _ _ hB := by
    let g : B →+* v.coeffRing k := {
      toFun b      := ⟨algebraMap B F b, hB b⟩
      map_one'     := by ext; simp
      map_mul' b c := by ext; simp
      map_zero'    := by ext; simp
      map_add' b c := by ext; simp }
    have hBx (x : B) : algebraMap B F x ∈ v.coeffRing k := hB x
    use f.symm.toRingHom.comp g
    simp only [RingHom.ext_iff, RingHom.coe_comp, RingHom.coe_coe, comp_apply,
      Subalgebra.algebraMap_apply, Subtype.forall] at hf
    ext b
    simp [hf, g]

instance coeffRing_isCoeffRing : v.IsCoeffRing k (v.coeffRing k) where
  reg x Q h := x.prop Q h
  univ := fun B _ _ hB ↦ ⟨RingHom.codRestrict (algebraMap B F) (v.coeffRing k) hB, rfl⟩

section IsCoeffRing

-- NOTE: `A : Type u` is required to apply `IsCoeffRing.univ` below.
variable (A : Type u) [CommRing A] [Algebra A F] [FaithfulSMul A F] [hA : v.IsCoeffRing k A] (a : A)

/-- Any coefficient ring `A` for `v` is canonically isomorphic to `v.coeffRing k`, via the
codomain-restricted structure map `A → F`. -/
noncomputable def isCoeffRingEquivCoeffRing :
    A ≃+* v.coeffRing k :=
  RingEquiv.ofBijective (RingHom.codRestrict (algebraMap A F) (v.coeffRing k) hA.reg) (by
    obtain ⟨f, hf⟩ := (v.coeffRing_isCoeffRing k).univ A hA.reg
    obtain ⟨g, hg⟩ := hA.univ _ (v.coeffRing_isCoeffRing k).reg
    have hf_eq : f = (RingHom.codRestrict (algebraMap A F) (v.coeffRing k) hA.reg) := by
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
        nth_rw 1 [hf, RingHom.comp_assoc, ← RingHom.comp_id (algebraMap (v.coeffRing k) F)] at hg
        exact ((RingHom.cancel_left (FaithfulSMul.algebraMap_injective ..)).mp hg)
      rw [Function.rightInverse_iff_comp]
      simp only [RingHom.ext_iff, RingHom.id_apply, RingHom.coe_comp, comp_apply] at this
      ext x
      simpa only [comp_apply, id_eq, SetLike.coe_eq_coe] using (this x).symm)

lemma isCoeffRingEquivCoeffRing_apply :
    v.isCoeffRingEquivCoeffRing k A a =
      RingHom.codRestrict (algebraMap A F) (v.coeffRing k) hA.reg a := rfl

lemma algebraMap_isCoeffRingEquivCoeffRing :
    algebraMap (v.coeffRing k) F (v.isCoeffRingEquivCoeffRing k A a) = algebraMap A F a := rfl

lemma algebraMap_isCoeffRingEquivCoeffRing_symm (c : v.coeffRing k) :
    algebraMap A F ((v.isCoeffRingEquivCoeffRing k A).symm c) = algebraMap (v.coeffRing k) F c := by
  have hc : c = v.isCoeffRingEquivCoeffRing k A ((v.isCoeffRingEquivCoeffRing k A).symm c) := by
    simp
  nth_rw 2 [hc]
  rw [v.algebraMap_isCoeffRingEquivCoeffRing k A]

namespace IsCoeffRing

/-- A coefficient ring `A` is canonically a `k`-algebra: it contains `k` for the same reason
`v.coeffRing k` is a `k`-subalgebra of `F`. -/
@[reducible]
noncomputable def algebra : Algebra k A :=
  ((v.isCoeffRingEquivCoeffRing k A).symm.toRingHom.comp (algebraMap k (v.coeffRing k))).toAlgebra

theorem isScalarTower :
    let := IsCoeffRing.algebra k v A
    IsScalarTower k A F :=
  let := IsCoeffRing.algebra k v A
  IsScalarTower.of_algebraMap_eq fun x ↦ by
    have hx : algebraMap k A x =
        (v.isCoeffRingEquivCoeffRing k A).symm (algebraMap k (v.coeffRing k) x) := rfl
    rw [hx, algebraMap_isCoeffRingEquivCoeffRing_symm, ← IsScalarTower.algebraMap_apply]

variable {k v A} in
/-- If `A` is a coefficient ring for a discrete valuation `v` which is trivial on `k` and
  `P : Place k F` is a place such that `1 < P.valuation (algebraMap A F a)` for some `a : A`,
  then `P` is the place associated to `v`. -/
lemma place_eq_ofValuation_of_one_lt_valuation (a : A) [v.IsRankOneDiscrete] [v.IsTrivialOn k]
    {P : Place k F} (hP : 1 < P.valuation (algebraMap A F a)) :
    P = Place.ofValuation k v := by
  apply Place.eq_ofValuation_of_isEquiv (v := v)
  by_contra hne
  exact absurd ((P.valuation_le_one_iff _).mpr (IsCoeffRing.reg a P hne)) (not_le.mpr hP)

end IsCoeffRing

end IsCoeffRing

section nonInteger

variable (A : Type u) [CommRing A] [Algebra A F]

variable {k} in
/-- An element of `A` is non-integral at `v` if its image in `F` has valuation greater than `1`. -/
class NonInteger where
  /-- An element `val` of `A`. -/
  val : A
  /-- The image of the point `val` in `F` has valuation strictly greater than `1`. -/
  one_lt_valuation_val : 1 < v (algebraMap A F val)

section coeffRing

variable [p : v.NonInteger (v.coeffRing k)]

/-- A chosen element of `v.coeffRing k` that is non-integral at `v`. -/
noncomputable abbrev coeffRing.nonInteger := p.val

/-- `coeffRing.nonInteger` has valuation `> 1`. -/
lemma coeffRing.one_lt_valuation_nonInteger :
    1 < v (algebraMap _ F (coeffRing.nonInteger k v)) :=
  p.one_lt_valuation_val

lemma coeffRing.nonInteger_spec :
    algebraMap _ F (coeffRing.nonInteger k v) ∉ v.valuationSubring := by
  rw [Valuation.mem_valuationSubring_iff, not_le]
  exact coeffRing.one_lt_valuation_nonInteger k v

theorem coeffRing.nonInteger_ne_zero : (coeffRing.nonInteger k v) ≠ 0 :=
  fun h ↦ coeffRing.nonInteger_spec k v (by simp [h])

variable {k}

theorem coeffRing.nonInteger_ne_algebraMap [v.IsTrivialOn k] (a : k) :
    (coeffRing.nonInteger k v) ≠ algebraMap k _ a := by
  intro h
  apply coeffRing.nonInteger_spec k v
  rw [h, ← IsScalarTower.algebraMap_apply, Valuation.mem_valuationSubring_iff]
  exact Valuation.IsTrivialOn.valuation_algebraMap_le_one v a

variable (k) in
/-- An element of `v.coeffRing k` that is non-integral at `v` transports to an element of a
coefficient ring `A` that is non-integral at `v`, via the inverse of the isomorphism
`isCoeffRingEquivCoeffRing`. -/
@[reducible] noncomputable def IsCoeffRing.nonInteger [FaithfulSMul A F] [hcr : v.IsCoeffRing k A] :
    v.NonInteger A where
  val := (v.isCoeffRingEquivCoeffRing k A).symm p.val
  one_lt_valuation_val := by
    rw [algebraMap_isCoeffRingEquivCoeffRing_symm]
    exact p.one_lt_valuation_val

theorem IsCoeffRing.forall_mem_valuationSubring_iff [FaithfulSMul A F] [v.IsCoeffRing k A]
    (Q : Place k F) :
    (∀ a : A, algebraMap A F a ∈ Q.toValuationSubring) ↔ ¬ Q.valuation.IsEquiv v := by
  refine ⟨fun h hQ ↦ ?_, fun hQ a ↦ IsCoeffRing.reg a Q hQ⟩
  let ni : v.NonInteger A := IsCoeffRing.nonInteger k v A
  exact absurd (hQ.le_one_iff_le_one.mp ((Q.valuation_le_one_iff _).mpr (h ni.val)))
    (not_le.mpr ni.one_lt_valuation_val)

end coeffRing

/-- Given a coefficient ring `A` for `v` and `p : A` that is non-integral at `v`, we obtain
an element in `v.coeffRing k` which is non-integral at `v`, via the isomorphism
`isCoeffRingEquivCoeffRing`. -/
@[reducible] noncomputable def IsCoeffRing.nonIntegerCoeffRing [FaithfulSMul A F]
    [v.IsCoeffRing k A] [p : v.NonInteger A] : v.NonInteger (v.coeffRing k) where
  val := v.isCoeffRingEquivCoeffRing k A p.val
  one_lt_valuation_val := by
    rw [algebraMap_isCoeffRingEquivCoeffRing]
    exact p.one_lt_valuation_val

end nonInteger

end CoeffRing

end Valuation
