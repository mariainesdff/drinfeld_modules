import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra

-- file with content of PR #33016
-- That is the maps:
-- `A[a] → A[↑a]`
-- `A(a) → A(↑a)`
-- `A[a] → A(↑a)`

section CommRing

variable {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
variable [Algebra A B] [Algebra B C] [Algebra A C] [IsScalarTower A B C] (a : B)

open Algebra Polynomial Function

def RingHom.ofAlgebra.adjoin_algebraMap :
    Algebra.adjoin A {a} →+* Algebra.adjoin A {(algebraMap B C) a} :=
  RingHom.codRestrict (((Algebra.ofId B C).restrictScalars A).comp
    (Subalgebra.val (Algebra.adjoin A {a}))) _
    (fun x ↦ by induction x using adjoin_singleton_induction with
      | f p => aesop (add norm [adjoin_singleton_eq_range_aeval, aeval_algebraMap_apply]))

@[simp]
theorem RingHom.ofAlgebra.adjoin_algebraMap_apply (x : Algebra.adjoin A {a}) :
    (RingHom.ofAlgebra.adjoin_algebraMap a x (C := C) : C) = algebraMap B C x := rfl

theorem RingHom.ofAlgebra.adjoin_algebraMap_surjective :
    Surjective (RingHom.ofAlgebra.adjoin_algebraMap (A := A) a (C := C)) := by
  intro b
  obtain ⟨p, hp⟩ := adjoin_eq_exists_aeval A (algebraMap B C a) b
  aesop (add safe ((aeval_algebraMap_apply C a p).symm))

instance : Algebra (Algebra.adjoin A {a}) (Algebra.adjoin A {(algebraMap B C) a}) :=
  RingHom.toAlgebra (RingHom.ofAlgebra.adjoin_algebraMap a)

instance : IsScalarTower (Algebra.adjoin A {a}) (Algebra.adjoin A {(algebraMap B C) a}) C :=
  IsScalarTower.of_algebraMap_eq' (by rfl)

variable (C) in
noncomputable def RingHom.adjoin_algebraMapEquiv [FaithfulSMul B C] :
    Algebra.adjoin A {a} ≃+* Algebra.adjoin A {(algebraMap B C) a} := by
  apply RingEquiv.ofBijective (RingHom.ofAlgebra.adjoin_algebraMap a)
     ((Function.bijective_iff_existsUnique (ofAlgebra.adjoin_algebraMap a)).mpr (fun y ↦ ?_))
  induction y using Algebra.adjoin_singleton_induction with | f p =>
  use ⟨p.aeval a, by simp⟩
  aesop (add norm [Polynomial.aeval_algebraMap_apply, Subtype.eq_iff])

namespace IntermediateField

variable {A B C : Type*} [Field A] [Field B] [Field C] [Algebra A B] [Algebra B C] [Algebra A C]

variable [IsScalarTower A B C] (a : B)

-- def RingHom.adjoinAlgebraMap : A⟮a⟯ →+* A⟮((algebraMap B C) a)⟯ :=
--   RingHom.codRestrict (((Algebra.ofId B C).restrictScalars A).comp (IntermediateField.val A⟮a⟯)) _
--    (fun x ↦ by
--     rw [show (algebraMap B C) a = (Algebra.ofId B C).restrictScalars A a by rfl,
--       ← Set.image_singleton, ← IntermediateField.adjoin_map A {a}]
--     use x
--     simp)

instance instAlgebraAdjoin_algebraMap : Algebra A⟮a⟯ A⟮(algebraMap B C) a⟯ :=
  RingHom.toAlgebra (RingHom.adjoinAlgebraMap _)

instance instIsScalarTowerAdjoin_algebraMap : IsScalarTower A⟮a⟯ A⟮(algebraMap B C) a⟯ C :=
  IsScalarTower.of_algebraMap_eq' (by rfl)

section CommRing

variable {A B C : Type*} [Field A] [CommRing B] [Field C] [Algebra A B] [Algebra B C] [Algebra A C]

variable [IsScalarTower A B C] (a : B)

open RingHom

def RingHom.algebraAdjoinAdjoinAlgebraMap :
    Algebra.adjoin A {a} →+* A⟮((algebraMap B C) a)⟯ :=
  RingHom.comp (Subalgebra.inclusion <|
    algebra_adjoin_le_adjoin A {((algebraMap B C) a)}).toRingHom
      (RingHom.ofAlgebra.adjoin_algebraMap a)

instance algebraAdjoinAdjoin.algebraMap : Algebra (Algebra.adjoin A {a}) A⟮(algebraMap B C) a⟯ :=
  RingHom.toAlgebra (RingHom.algebraAdjoinAdjoinAlgebraMap _)

instance : SMul (Algebra.adjoin A {a}) A⟮(algebraMap B C) a⟯ :=
  (algebraAdjoinAdjoin.algebraMap _).toSMul

instance : IsScalarTower (Algebra.adjoin A {a}) A⟮(algebraMap B C) a⟯ C :=
  IsScalarTower.of_algebraMap_eq' rfl

end CommRing

end IntermediateField
