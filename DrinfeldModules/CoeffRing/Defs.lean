import DrinfeldModules.ForMathlib.Algebra.Ring.Hom.Defs
import DrinfeldModules.ForMathlib.RingTheory.Valuation.Discrete.Basic

set_option autoImplicit false -- DO NOT DELETE BEFORE PRing

universe u

open IsDedekindDomain.HeightOneSpectrum Polynomial WithZero

variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]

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
    exact mul_le_one₀ (hx w hwv) (zero_le') (hy w hwv)
  one_mem'  := by simp [mem_setOf_eq, _root_.map_one, le_refl, implies_true]
  add_mem' ha hb w hw htw hwv := le_trans (w.map_add _ _) (max_le (ha w hwv) (hb w hwv))
  zero_mem' := by simp [mem_setOf_eq, _root_.map_zero, zero_le', implies_true]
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
      hEquiv.isTrivialOn k (by infer_instance)
    simpa [Valuation.IsEquiv.le_one_iff_le_one hEquiv] using hx
      ⟨⟦w⟧, hEquiv.isRankOneDiscrete hd, ht, by simpa [Quotient.eq]⟩

theorem coeffRing_toSubring_eq_iInf_valuativeRel [Algebra k F] (v : Valuation F ℤᵐ⁰) :
    (coeffRing k v).toSubring =
    ⨅ (x : {w : ValuativeRel F // w.valuation.IsRankOneDiscrete ∧
      IsTrivialOn k w.valuation ∧ ¬ w.valuation.IsEquiv v }), x.val.valuation.valuationSubring.toSubring := by
  ext x
  constructor
  · sorry --aesop (add norm [Subring.mem_iInf, Quotient.eq_mk_iff_out])
  · intro hx
    rw [Subring.mem_iInf] at hx
    intro w ht hd hw
    simp only [ValuationSubring.mem_toSubring, mem_valuationSubring_iff, Subtype.forall,
      forall_and_index] at hx
    specialize hx (ValuativeRel.ofValuation w)
    have heq : (ValuativeRel.ofValuation w).valuation.IsEquiv w := by
      letI := ValuativeRel.ofValuation w
      have : w.Compatible := Valuation.Compatible.ofValuation _
      apply ValuativeRel.isEquiv
    rw [← heq.le_one_iff_le_one]
    apply hx
    · --have := @isRankOneDiscrete_ofIsEquiv _ _ _ _ heq.symm hd
      sorry
    · sorry
    · sorry
    /- have hEquiv : w.IsEquiv ⟦w⟧.out := Setoid.symm (Quotient.mk_out w)
    replace ht : IsTrivialOn k (⟦w⟧ : Quotient setoidIsEquiv).out :=
      isTrivialOn_ofIsEquiv k hEquiv
    simpa [Valuation.IsEquiv.le_one_iff_le_one hEquiv] using hx
      ⟨⟦w⟧, isRankOneDiscrete_ofIsEquiv hEquiv, ht, by simpa [Quotient.eq]⟩ -/

theorem coeffRing_toSubring_eq_iInf_quotient_of_Fintype [Fintype k] [Algebra k F] (v : Valuation F ℤᵐ⁰) :
    (coeffRing k v).toSubring = ⨅ (x : {w : Quotient setoidIsEquiv // w.out.IsRankOneDiscrete ∧ w ≠ ⟦v⟧}),
    x.val.out.valuationSubring.toSubring := by
  rw [coeffRing_toSubring_eq_iInf_quotient]
  aesop (add norm [Subring.mem_iInf])

class IsCoeffRing (A : Type*) [CommRing A] [Algebra A F] [FaithfulSMul A F]
    [Algebra k F] : Prop where
  /- Regularity condition. -/
  reg : ∀ (x : A) (w : Valuation F Γ) [IsTrivialOn k w] [w.IsRankOneDiscrete]
    (_ : ¬ w.IsEquiv v), w (algebraMap A F x) ≤ 1
  /- Universal condition. -/
  univ : ∀ (B : Type u) [CommRing B] [Algebra B F],
    (∀ (x : B) (w : Valuation F Γ) [IsTrivialOn k w] [w.IsRankOneDiscrete]
      (_ : ¬ w.IsEquiv v), w (algebraMap B F x) ≤ 1) →
        ∃ (f : B →+* A), algebraMap B F = (algebraMap A F).comp f

instance coeffRing_isCoeffRing [Algebra k F] : IsCoeffRing k v (coeffRing k v) where
  reg x w _ _ hwv := x.prop w hwv
  univ := fun B _ _ hB ↦ ⟨RingHom.codRestrict (algebraMap B F) (coeffRing k v) hB, rfl⟩

-- TODO: check that this can be removed.
/- variable (F) in
lemma IsCoeffRing.nontrivial (A : Type u) [CommRing A] [NeZero (1 : A)]:
    Nontrivial A := by
  use 0, 1
  refine zero_ne_one' A -/

section ClassGroup

variable [Algebra k F]

-- NOTE: I have changed `Type*` to `Type u` because of problems with universes (TODO: revert)
noncomputable def isCoeffRingEquivCoeffRing (A : Type u) [CommRing A] [Algebra A F]
    [FaithfulSMul A F] [hA : IsCoeffRing k v A] : A ≃+* (coeffRing k v) := by
  refine RingEquiv.ofBijective (RingHom.codRestrict (algebraMap A F) (coeffRing k v) hA.1) ?_
  obtain ⟨f, hf⟩ := (coeffRing_isCoeffRing k v).2 A hA.1
  obtain ⟨g, hg⟩ := hA.2 _ (coeffRing_isCoeffRing k v).1
  have hf_eq : f = (RingHom.codRestrict (algebraMap A F) (coeffRing k v) hA.1) := by
    ext; simp only [hf, RingHom.codRestrict_apply, RingHom.coe_comp, comp_apply]; rfl
  rw [← hf_eq]
  refine bijective_iff_has_inverse.mpr ⟨g, ?_, ?_⟩
  · have : g.comp f = RingHom.id _ := by
      nth_rewrite 1 [hg, RingHom.comp_assoc, ← RingHom.comp_id (algebraMap A F)] at hf
      symm
      exact ((RingHom.Injective.right_cancellable (FaithfulSMul.algebraMap_injective ..)).mp hf)
    rw [Function.leftInverse_iff_comp]
    simp only [RingHom.ext_iff, RingHom.coe_comp, comp_apply, RingHom.id_apply] at this
    ext x
    simpa only [comp_apply, id_eq] using this x
  · have : RingHom.id _ = f.comp g := by
      nth_rewrite 1 [hf, RingHom.comp_assoc,
        ← RingHom.comp_id (algebraMap (coeffRing k v) F)] at hg
      exact ((RingHom.Injective.right_cancellable (FaithfulSMul.algebraMap_injective ..)).mp hg)
    rw [Function.rightInverse_iff_comp]
    simp only [RingHom.ext_iff, RingHom.id_apply, RingHom.coe_comp, comp_apply] at this
    ext x
    simpa only [comp_apply, id_eq, SetLike.coe_eq_coe] using (this x).symm

lemma isCoeffRingEquivCoeffRing_apply (A : Type u) [CommRing A] [Algebra A F] [FaithfulSMul A F]
    [hA : IsCoeffRing k v A] (a : A) :
    isCoeffRingEquivCoeffRing k v A a =
      RingHom.codRestrict (algebraMap A F) (coeffRing k v) hA.1 a := rfl

lemma algebraMap_isCoeffRingEquivCoeffRing (A : Type u) [CommRing A] [Algebra A F]
    [FaithfulSMul A F] [hA : IsCoeffRing k v A] (a : A) :
    algebraMap (coeffRing k v) F (isCoeffRingEquivCoeffRing k v A a) =
      algebraMap A F a := rfl

lemma algebraMap_isCoeffRingEquivCoeffRing_symm (A : Type u) [CommRing A] [Algebra A F]
    [FaithfulSMul A F] [hA : IsCoeffRing k v A] (c : coeffRing k v) :
    algebraMap A F ((isCoeffRingEquivCoeffRing k v A).symm c) =
      algebraMap (coeffRing k v) F c := by
  have hc : c = isCoeffRingEquivCoeffRing k v A ((isCoeffRingEquivCoeffRing k v A).symm c) := by
    simp
  nth_rw 2 [hc]
  rw [algebraMap_isCoeffRingEquivCoeffRing k v A]

section pole

variable (A : Type u) [CommRing A] [Algebra A F] [FaithfulSMul A F]

/-  Should we use [IsNontrivial v] or (hv : ∃ x : F, v x ≠ 0 ∧ v x ≠ 1) instead
of IsRankOneDiscrete? -/
class IsCoeffRing.ExistsPole where
  pole : A
  spec : v (algebraMap A F pole) > 1
  -- pole : ∃ a : A, v (algebraMap A F a) > 1

open IsCoeffRing.ExistsPole

-- TODO Show this instance for concrete examples. `k[X]` and other easy examples?

section IsCoeffRing

variable [p : IsCoeffRing.ExistsPole v A]

noncomputable abbrev IsCoeffRing.pole := p.pole
noncomputable abbrev IsCoeffRing.pole_spec:= p.spec

end IsCoeffRing

section coeffRing

-- TODO: discuss next week

variable [p : IsCoeffRing.ExistsPole v (coeffRing k v)]

noncomputable abbrev coeffRing.pole := p.pole
noncomputable abbrev coeffRing.pole_spec := p.spec

theorem coeffRing.pole_ne_zero : (coeffRing.pole k v) ≠ 0 := by
  have := coeffRing.pole_spec k v
  aesop

theorem coeffRing.pole_add_cst_ne_zero (a : k) [IsTrivialOn k v] :
    (coeffRing.pole k v) + algebraMap k _ a ≠ 0 := by
  intro h
  replace h := congr(v $h)
  simp [-map_eq_zero] at h
  rw [map_add_eq_of_lt_left v (by
    by_cases h0 : a = 0
    · simp_all [coeffRing.pole_ne_zero]
    · simp [IsTrivialOn.eq_one _ h0]
      apply (coeffRing.pole_spec k v))] at h
  simp at h
  apply coeffRing.pole_ne_zero _ _ h

noncomputable def IsCoeffRing.exists_pole [hcr : IsCoeffRing k v A] :
    IsCoeffRing.ExistsPole v A where
  pole := (isCoeffRingEquivCoeffRing k v A).symm p.pole
  spec := by simp only [algebraMap_isCoeffRingEquivCoeffRing_symm, p.spec]

end coeffRing

end pole

--#lint
