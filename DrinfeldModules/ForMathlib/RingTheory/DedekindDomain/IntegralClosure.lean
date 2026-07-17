/-
Copyright (c) 2026 María Inés de Frutos-Fernández, Xavier Généreux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: María Inés de Frutos-Fernández, Xavier Généreux
-/
import Mathlib.RingTheory.Adjoin.Singleton
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.DedekindDomain.IntegralClosure

/-! # Integral closure of Dedekind domains-/

section IsDedekindDomain

variable (A K L C : Type*) [CommRing A] [Field K] [Algebra A K] [IsFractionRing A K]
   [Field L] [CommRing C] [Algebra K L] [Algebra A L] [IsScalarTower A K L] [Algebra C L]
   [IsIntegralClosure C A L] [Algebra A C] [IsScalarTower A C L] [FiniteDimensional K L]
   [Module.Finite A C] [IsDomain C] [IsDedekindDomain A]

include A K L in
theorem IsDedekindDomain.of_finite : IsDedekindDomain C :=
  have : IsFractionRing C L := IsIntegralClosure.isFractionRing_of_finite_extension A K L C
  have : Algebra.IsIntegral A C := IsIntegralClosure.isIntegral_algebra A L
  { IsNoetherianRing.of_finite A C,
    Ring.DimensionLEOne.of_isIntegral A C,
    (isIntegrallyClosed_iff L).mpr fun {x} hx =>
      ⟨IsIntegralClosure.mk' C x (isIntegral_trans (R := A) _ hx),
        IsIntegralClosure.algebraMap_mk' _ _ _⟩ with : IsDedekindDomain C }

end IsDedekindDomain

section Wrappers

variable (A K L : Type*) [CommRing A] [Field K] [Field L] [Algebra A K] [IsFractionRing A K]
  [Algebra K L] [Algebra A L] [IsScalarTower A K L] [FiniteDimensional K L] [IsDedekindDomain A]

include K in
theorem integralClosure.isDedekindDomain_of_finite
    [Module.Finite A (integralClosure A L)] : IsDedekindDomain (integralClosure A L) :=
  IsDedekindDomain.of_finite A K L (integralClosure A L)

end Wrappers

section FiniteIntegralClosures

open Algebra

theorem Module.Finite.integralClosure_adjoin {A B C : Type*} [CommRing A] [CommRing B]
    [CommRing C] [Algebra A B] [Algebra B C] [Algebra A C] [IsScalarTower A B C] (b : B)
    [Module.Finite A[(algebraMap B C) b] (integralClosure A[(algebraMap B C) b] C)] :
    Module.Finite A[b] (integralClosure A[b] C) := by
  have hsurj := RingHom.adjoinAlgebraMap_surjective (A := A) b (C := C)
  have h1 : Module.Finite A[b] A[(algebraMap B C) b] :=
    .of_surjective (Algebra.linearMap _ _) hsurj
  have h2 : Module.Finite A[b] (integralClosure A[(algebraMap B C) b] C) :=
    Module.Finite.trans A[(algebraMap B C) b] _
  have h3 : integralClosure A[b] C =
      (integralClosure A[(algebraMap B C) b] C).restrictScalars A[b] := by
    ext y
    simp only [Subalgebra.mem_restrictScalars, mem_integralClosure_iff]
    exact ⟨fun hy ↦ hy.tower_top, (isIntegral_trans _ ·)⟩
  rwa [h3]

end FiniteIntegralClosures
