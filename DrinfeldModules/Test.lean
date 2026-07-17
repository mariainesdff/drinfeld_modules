import Mathlib

universe u

open IntermediateField Polynomial

variable (k : Type*) [Field k] (F : Type u) [Field F] [DecidableEq (RatFunc k)] [Algebra k F]
  [Algebra (RatFunc k) F] [FunctionField k F] [IsScalarTower k (RatFunc k) F]
  [Algebra k[X] F] [IsScalarTower k[X] (RatFunc k) F] {x : F} [ht : Fact (Transcendental k x)]

example [Algebra.IsSeparable (RatFunc k) F] : Algebra.IsSeparable k⟮x⟯ F := by 
  have heq : (algebraMap (↥k⟮x⟯) F).comp (RatFunc.algEquivOfTranscendental x ht.out).toRingEquiv =
    ((RingEquiv.refl F).toRingHom).comp (algebraMap (RatFunc k) F) := by 
    ext f
    simp only [AlgEquiv.toRingEquiv_toRingHom, RingEquiv.toRingHom_eq_coe,
      RingEquiv.coe_ringHom_refl, RingHomCompTriple.comp_eq]
    simp only [RingHom.coe_comp, RingHom.coe_coe, Function.comp_apply,
      IntermediateField.algebraMap_apply, RatFunc.algEquivOfTranscendental_apply]
    sorry
  apply Algebra.IsSeparable.of_equiv_equiv (A₁ := RatFunc k) (A₂ := k⟮x⟯) (B₁ := F) (B₂ := F)
    (RatFunc.algEquivOfTranscendental x ht.out) (RingEquiv.refl F) heq