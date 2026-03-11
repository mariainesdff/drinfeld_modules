import Mathlib.RingTheory.ClassGroup

-- In #35535

instance RingHomInvPair.ofRingEquiv {R S : Type*} [CommSemiring R] [CommSemiring S] (f : R ≃+* S) :
    RingHomInvPair f.toRingHom f.symm.toRingHom where
  comp_eq := by simp
  comp_eq₂ := by simp_all

namespace IsFractionRing

variable {A B : Type*} (K L : Type*) [CommRing A] [CommRing B] [CommRing K] [CommRing L]
    [Algebra A K] [IsFractionRing A K] [Algebra B L] [IsFractionRing B L] (f : A ≃+* B)

/-- Given rings `A, B` and localization maps to their fraction rings
`f : A →+* K, g : B →+* L`, an isomorphism `h : A ≃+* B` induces a semilinear equivalence
fraction rings `K ≃ₛₗ[f.toRingHom] L`. -/
noncomputable def semilinearEquivOfRingEquiv : K ≃ₛₗ[f.toRingHom] L :=
{ ringEquivOfRingEquiv f with
  map_smul' r x := by simp [Algebra.smul_def] }

lemma semilinearEquivOfRingEquiv_apply (x : K) :
    (semilinearEquivOfRingEquiv K L f) x = (ringEquivOfRingEquiv f) x := rfl

set_option backward.isDefEq.respectTransparency false in
@[simp]
lemma semilinearEquivOfRingEquiv_algebraMap (a : A) :
    semilinearEquivOfRingEquiv K L f (algebraMap A K a) = algebraMap B L (f a) := by
  simp [semilinearEquivOfRingEquiv, ringEquivOfRingEquiv]

lemma semilinearEquivOfRingEquiv_symm_apply (x : L) :
    (semilinearEquivOfRingEquiv K L f).symm x = (ringEquivOfRingEquiv f).symm x := rfl

end IsFractionRing

namespace FractionalIdeal

-- Mathlib.RingTheory.FractionalIdeal.Basic

variable {R S : Type*} (K L : Type*) [CommRing R] [IsDomain R] [CommRing S] [IsDomain S]
  [CommRing K] [CommRing L] [Algebra R K] [Algebra S L] [IsFractionRing R K] [IsFractionRing S L]
  (f : R ≃+* S)

theorem IsFractional.map' [RingHomSurjective f.toRingHom]
    {I : Submodule R K} (hI : IsFractional (nonZeroDivisors R) I) :
    IsFractional (nonZeroDivisors S)
      (Submodule.map (IsFractionRing.semilinearEquivOfRingEquiv K L f).toLinearMap I) := by
  simp only [IsFractional, mem_nonZeroDivisors_iff_ne_zero, ne_eq,
    RingEquiv.toRingHom_eq_coe, Submodule.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂] at hI ⊢
  obtain ⟨r, hr0, hr⟩ := hI
  use f r
  refine ⟨by simp [hr0], ?_⟩
  intro x hx
  specialize hr x hx
  simp only [IsLocalization.IsInteger, RingHom.mem_rangeS] at hr ⊢
  obtain ⟨r', hr'⟩ := hr
  use f r'
  simp only [IsFractionRing.semilinearEquivOfRingEquiv, RingEquiv.toRingHom_eq_coe,
    RingEquiv.toEquiv_eq_coe, Equiv.toFun_as_coe, EquivLike.coe_coe, Equiv.invFun_as_coe,
    LinearMap.coe_mk, AddHom.coe_mk]
  rw [Algebra.smul_def, ← IsFractionRing.ringEquivOfRingEquiv_algebraMap f (K := K) (L := L) r,
    ← map_mul, ← Algebra.smul_def, ← hr', IsFractionRing.ringEquivOfRingEquiv_algebraMap]

set_option backward.isDefEq.respectTransparency false in
/-- The map `FractionalIdeal (nonZeroDivisors R) K →+* FractionalIdeal (nonZeroDivisors S) L`
  induced by a ring isomorphism `f : R ≃+* S`. -/
noncomputable def ringHomOfRingEquiv (f : R ≃+* S) :
    FractionalIdeal (nonZeroDivisors R) K →+* FractionalIdeal (nonZeroDivisors S) L where
  toFun I := ⟨Submodule.map (IsFractionRing.semilinearEquivOfRingEquiv _ _ f).toLinearMap I.val,
      IsFractional.map' K L f I.prop⟩
  map_one' := by
    rw [Subtype.ext_iff]
    ext x
    simp only [RingEquiv.toRingHom_eq_coe, val_eq_coe, coe_one, Submodule.mem_map_equiv,
      Submodule.mem_one]
    refine ⟨fun ⟨r, hr⟩ ↦ ⟨f r, ?_⟩, fun ⟨s, hs⟩ ↦ ⟨f.symm s, ?_⟩⟩
    · simp only [← (LinearEquiv.injective (IsFractionRing.semilinearEquivOfRingEquiv K L f)).eq_iff,
        RingEquiv.toRingHom_eq_coe, LinearEquiv.apply_symm_apply] at hr
      simp [← hr, IsFractionRing.semilinearEquivOfRingEquiv]
    · rw [← hs, IsFractionRing.semilinearEquivOfRingEquiv_symm_apply]; simp
  map_zero' := by
    simp only [RingEquiv.toRingHom_eq_coe, val_eq_coe, coe_zero, Submodule.map_bot]
    exact coeToSubmodule_eq_bot.mp rfl
  map_add' I J := by
    rw [Subtype.ext_iff]
    simp
  map_mul' I J := by
    rw [Subtype.ext_iff]
    simp only [RingEquiv.toRingHom_eq_coe, val_eq_coe, coe_mul, coe_mk]
    set g := (IsFractionRing.semilinearEquivOfRingEquiv K L f) with hg
    calc Submodule.map g.toLinearMap (↑I * ↑J)
      _ = ⨆ i : I.val, (J.val.map (LinearMap.mul R K i)).map g.toLinearMap := by
        rw [Submodule.mul_eq_map₂]; apply Submodule.map_iSup
      _ = Submodule.map g.toLinearMap ↑I * Submodule.map g.toLinearMap ↑J := by
        rw [Submodule.mul_eq_map₂]
        apply congr_arg sSup
        ext S
        constructor <;> rintro ⟨y, hy⟩
        · refine ⟨⟨g y, Submodule.mem_map.mpr ⟨y.1, y.2, rfl⟩⟩, Eq.trans ?_ hy⟩
          ext x
          simp only [RingEquiv.toRingHom_eq_coe, val_eq_coe, Submodule.mem_map, mem_coe,
            LinearMap.mul_apply_apply]
          refine ⟨fun  ⟨w, ⟨z, hzJ, hzy⟩, hw⟩ ↦ ⟨g.symm x, ⟨z, hzJ, ?_⟩, by simp⟩,
            fun ⟨w, ⟨⟨z, hzJ, hzw⟩, hw⟩⟩ ↦ ⟨g z, ⟨z, hzJ, rfl⟩, ?_⟩⟩
          · simp [← (LinearEquiv.injective g).eq_iff, ← hw, ← hzy,
                hg, IsFractionRing.semilinearEquivOfRingEquiv]
          · simp [← hw, ← hzw, hg, IsFractionRing.semilinearEquivOfRingEquiv]
        · obtain ⟨y', hy', fy_eq⟩ := Submodule.mem_map.mp y.2
          refine ⟨⟨y', hy'⟩, Eq.trans ?_ hy⟩
          ext x
          simp only [RingEquiv.toRingHom_eq_coe, val_eq_coe, Submodule.mem_map, mem_coe,
            LinearMap.mul_apply_apply, ← fy_eq, LinearEquiv.coe_coe]
          refine ⟨fun ⟨w, ⟨z, hzJ, hzy⟩, hw⟩ ↦ ⟨g z, ⟨z, hzJ, rfl⟩, ?_⟩,
            fun ⟨y, ⟨⟨z, hzJ, hzy⟩, hy⟩⟩ ↦ ⟨g.symm x, ⟨z, hzJ, ?_⟩, by simp⟩⟩
          · simp [hg, IsFractionRing.semilinearEquivOfRingEquiv, ← hw, ← hzy]
          · simp [← (LinearEquiv.injective g).eq_iff, hg,
              IsFractionRing.semilinearEquivOfRingEquiv, ← hzy, ← hy]

set_option backward.isDefEq.respectTransparency false in
/-- The equiv `FractionalIdeal (nonZeroDivisors R) K ≃+* FractionalIdeal (nonZeroDivisors S) L`
  induced by a ring isomorphism `f : R ≃+* S`. -/
noncomputable def ringEquivOfRingEquiv :
    FractionalIdeal (nonZeroDivisors R) K ≃+* FractionalIdeal (nonZeroDivisors S) L :=
  { FractionalIdeal.ringHomOfRingEquiv K L f with
    invFun := FractionalIdeal.ringHomOfRingEquiv L K f.symm
    left_inv I := by
      have : RingHomCompTriple (f : R →+* S) (f.symm : S →+* R) (RingHom.id R) := ⟨by simp⟩
      rw [Subtype.ext_iff]
      simp only [ringHomOfRingEquiv, RingEquiv.toRingHom_eq_coe, RingEquiv.symm_symm, val_eq_coe,
        RingHom.toMonoidHom_eq_coe, RingHom.coe_monoidHom_mk, OneHom.toFun_eq_coe, OneHom.coe_mk,
        RingHom.coe_mk, MonoidHom.coe_mk, coe_mk, ← Submodule.map_comp (σ₁₃ := RingHom.id R)]
      convert Submodule.map_id _
      ext x
      simp only [LinearEquiv.comp_coe, LinearEquiv.coe_coe, LinearEquiv.trans_apply,
        LinearMap.id_coe, id_eq]
      exact (LinearEquiv.eq_symm_apply
        (IsFractionRing.semilinearEquivOfRingEquiv _ _ f.symm)).mp rfl
    right_inv I := by
      have : RingHomCompTriple (f.symm : S →+* R) (f : R →+* S) (RingHom.id S) := ⟨by simp⟩
      rw [Subtype.ext_iff]
      simp only [ringHomOfRingEquiv, RingEquiv.toRingHom_eq_coe, RingEquiv.symm_symm, val_eq_coe,
        RingHom.toMonoidHom_eq_coe, RingHom.coe_monoidHom_mk, OneHom.toFun_eq_coe, OneHom.coe_mk,
        RingHom.coe_mk, MonoidHom.coe_mk, coe_mk, ← Submodule.map_comp (σ₁₃ := RingHom.id S)]
      convert Submodule.map_id _
      ext x
      simp only [LinearEquiv.comp_coe, LinearEquiv.coe_coe, LinearEquiv.trans_apply,
        LinearMap.id_coe, id_eq]
      exact (LinearEquiv.eq_symm_apply
        (IsFractionRing.semilinearEquivOfRingEquiv _ _ f)).mp rfl }

set_option backward.isDefEq.respectTransparency false in
lemma ringEquivOfRingEquiv_spanSingleton (x : K) :
    FractionalIdeal.ringEquivOfRingEquiv K L f (spanSingleton (nonZeroDivisors R) x) =
      spanSingleton (nonZeroDivisors S) (IsFractionRing.ringEquivOfRingEquiv (L := L) f x) := by
  simp only [ringEquivOfRingEquiv, ringHomOfRingEquiv, RingEquiv.toRingHom_eq_coe, val_eq_coe,
    RingHom.toMonoidHom_eq_coe, RingHom.coe_monoidHom_mk, OneHom.toFun_eq_coe, OneHom.coe_mk,
    RingEquiv.symm_symm, RingHom.coe_mk, MonoidHom.coe_mk, RingEquiv.coe_mk, Equiv.coe_fn_mk,
    coe_spanSingleton]
  rw [Subtype.ext_iff]
  simp only [val_eq_coe, coe_spanSingleton]
  ext I
  simp only [Submodule.mem_map_equiv, Submodule.mem_span_singleton]
  refine ⟨fun ⟨r, hr⟩ ↦ ?_, fun ⟨s, hs⟩ ↦ ?_⟩
  · use f r
    rw [← (IsFractionRing.semilinearEquivOfRingEquiv K L f).injective.eq_iff] at hr
    simp only [RingEquiv.toRingHom_eq_coe, LinearEquiv.apply_symm_apply] at hr
    simp only [IsFractionRing.ringEquivOfRingEquiv, IsLocalization.ringEquivOfRingEquiv_apply, ← hr]
    exact Eq.symm (map_smulₛₗ _ r x)
  · use f.symm s
    simp only [Algebra.smul_def, ← hs]
    rw [IsFractionRing.semilinearEquivOfRingEquiv_symm_apply]
    simp only [ map_mul, RingEquiv.symm_apply_apply]
    simp [IsFractionRing.ringEquivOfRingEquiv_symm,
      IsFractionRing.ringEquivOfRingEquiv_algebraMap]

lemma ringEquivOfRingEquiv_symm_eq :
    (FractionalIdeal.ringEquivOfRingEquiv K L f).symm =
      FractionalIdeal.ringEquivOfRingEquiv L K f.symm := by
  exact (RingEquiv.coe_nonUnitalRingHom_inj_iff (ringEquivOfRingEquiv K L f).symm
          (ringEquivOfRingEquiv L K f.symm)).mpr rfl

theorem map_ringEquivOfRingEquiv_toPrincipalIdeal (K L : Type*) [Field K] [Field L]
  [Algebra R K] [Algebra S L] [IsFractionRing R K] [IsFractionRing S L] :
  Subgroup.map ((Units.mapEquiv (ringEquivOfRingEquiv K L f))).toMonoidHom
    (toPrincipalIdeal R K).range = (toPrincipalIdeal S L).range := by
  ext I
  simp only [MulEquiv.toMonoidHom_eq_coe, Subgroup.mem_map, MonoidHom.mem_range,
    toPrincipalIdeal_eq_iff, MonoidHom.coe_coe]
  refine ⟨fun ⟨u, ⟨v, huv⟩, hu⟩ ↦ ?_, fun ⟨u, hu⟩ ↦ ?_⟩
  · use Units.map (IsFractionRing.ringEquivOfRingEquiv f (K := K)
      (L := L)).toRingHom v
    rw [← hu]
    simp only [RingEquiv.toRingHom_eq_coe, Units.coe_map, MonoidHom.coe_coe, RingHom.coe_coe,
      Units.coe_mapEquiv, ← huv, RingEquiv.coe_toMulEquiv]
    rw [FractionalIdeal.ringEquivOfRingEquiv_spanSingleton]
  · use Units.mapEquiv (FractionalIdeal.ringEquivOfRingEquiv _ _ f).symm.toMulEquiv I
    refine ⟨?_, by simp [← Units.val_inj]⟩
    · use Units.map (IsFractionRing.ringEquivOfRingEquiv f (K := K)
        (L := L)).symm.toRingHom u
      simp only [IsFractionRing.ringEquivOfRingEquiv_symm, RingEquiv.toRingHom_eq_coe,
        Units.coe_map, MonoidHom.coe_coe, RingHom.coe_coe, RingEquiv.toMulEquiv_eq_coe,
        RingEquiv.coe_toMulEquiv_symm, Units.coe_mapEquiv]
      rw [← FractionalIdeal.ringEquivOfRingEquiv_spanSingleton,
        ← FractionalIdeal.ringEquivOfRingEquiv_symm_eq, hu]
      rfl

end FractionalIdeal

/-- A ring isomorphism `P ≃+* P'` induces an isomorphism on their class groups. -/
noncomputable def RingEquiv.classGroupEquiv {P P' : Type*} [CommRing P] [IsDomain P] [CommRing P']
    [IsDomain P'] (g : P ≃+* P') : ClassGroup P ≃* ClassGroup P' :=
  (ClassGroup.equiv (R := P) (FractionRing P)).trans
    ((QuotientGroup.congr (toPrincipalIdeal P (FractionRing P)).range
        (toPrincipalIdeal P' (FractionRing P')).range
        (Units.mapEquiv (FractionalIdeal.ringEquivOfRingEquiv (FractionRing P) (FractionRing P') g))
        (FractionalIdeal.map_ringEquivOfRingEquiv_toPrincipalIdeal g
          (FractionRing P) (FractionRing P'))).trans
      (ClassGroup.equiv (R := P') (FractionRing P')))
