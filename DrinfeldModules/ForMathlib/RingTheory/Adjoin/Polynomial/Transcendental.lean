/-
Copyright (c) 2026 Xavier Généreux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xavier Généreux, María Inés de Frutos Fernández
-/
import Mathlib.RingTheory.Adjoin.Polynomial.Transcendental
import DrinfeldModules.ForMathlib.RingTheory.RingHom
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra

/-! # Adjoining transcendental elements -/

open Algebra

variable {F S K : Type*} [Field F]

section EuclideanDomain

open Ideal

variable [Ring S] [Algebra F S] (s : S)

theorem Algebra.adjoin_transcendental_self_isPrime [ht : Fact (Transcendental F s)] :
    (span {(s : F[s])}).IsPrime := by
  refine (span_singleton_prime (by simpa [Subtype.ext_iff] using ht.out.ne_zero)).mpr ?_
  simp [← MulEquiv.prime_iff (Polynomial.algEquivOfTranscendental F s ht.out).symm,
    Polynomial.prime_X]

end EuclideanDomain

noncomputable section RingEquiv

open Ideal Polynomial

variable {A B : Type*} [CommRing A] [CommRing B] {y : B} [Algebra A B]

/-- The natural `A`-algebra isomorphism between `A[X]/(X)` and `A`. -/
def quotientSpanXAlgEquiv : (A[X] ⧸ span {(X : A[X])}) ≃ₐ[A] A :=
  (quotientEquivAlg _ _ (AlgEquiv.refl) (by simp)).trans (quotientSpanXSubCAlgEquiv (0 : A))

@[simp]
theorem quotientSpanXAlgEquiv_mk (p : A[X]) :
    quotientSpanXAlgEquiv (Ideal.Quotient.mk (span {(X : A[X])}) p) = p.eval 0 :=
  rfl

/-- The natural `A`-algebra isomorphism between `A[X]/(X)` and `A[y]/(y)`, where
`y : B` is a transcendental element. -/
def algEquivQuotientXOfTranscendental (ht : Transcendental A y) :
    (A[X] ⧸ span {(X : A[X])}) ≃ₐ[A] A[y] ⧸ span {(y : A[y])} :=
  quotientEquivAlg _ _ (algEquivOfTranscendental A y ht)
  (by simp [map_span])

/-- The natural `A`-algebra isomorphism between `A[y]/(y)` and `A`, where
`y : B` is a transcendental element. -/
def _root_.Algebra.algEquivAdjoinQuotientSelf (ht : Transcendental A y) :
    (A[y] ⧸ span {(y : A[y])}) ≃ₐ[A] A :=
  (algEquivQuotientXOfTranscendental ht).symm.trans (quotientSpanXAlgEquiv)

end RingEquiv
