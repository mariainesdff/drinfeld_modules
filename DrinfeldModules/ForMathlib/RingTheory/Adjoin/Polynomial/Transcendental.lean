/-
Copyright (c) 2026 Xavier Généreux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xavier Généreux, María Inés de Frutos Fernández
-/

import Mathlib.RingTheory.Algebraic.Basic
import DrinfeldModules.ForMathlib.RingTheory.RingHom
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import DrinfeldModules.ForMathlib.RingTheory.Algebraic.Basic

open Algebra

variable {F S K : Type*} [Field F]

section EuclideanDomain

variable [Ring S] [Algebra F S] (s : S)

noncomputable instance [Fact (Transcendental F s)] : EuclideanDomain F[s] :=
  (Polynomial.algEquivOfTranscendental F s Fact.out).symm.euclideanDomain

theorem Algebra.adjoin_transcendental_self_isPrime [ht : Fact (Transcendental F s)] :
    (Ideal.span {(⟨s, self_mem_adjoin_singleton F s⟩ : F[s])}).IsPrime := by
  refine (Ideal.span_singleton_prime (by simpa [Subtype.ext_iff] using ht.out.ne_zero)).mpr ?_
  simp [← MulEquiv.prime_iff (Polynomial.algEquivOfTranscendental F s ht.out).symm,
    Polynomial.prime_X]

end EuclideanDomain

section IntegralClosure

variable [Field K] [Algebra F K] (x : K)

open IntermediateField algebraAdjoinAdjoin

-- Note : Maybe this needs to be moved to `FunctionField` because of `FiniteDimensional F⟮x⟯ K`...
instance [Algebra.IsSeparable F⟮x⟯ K] [FiniteDimensional F⟮x⟯ K] [Fact (Transcendental F x)] :
    IsDedekindDomain (integralClosure F[x] K) :=
  integralClosure.isDedekindDomain F[x] F⟮x⟯ K

end IntegralClosure
