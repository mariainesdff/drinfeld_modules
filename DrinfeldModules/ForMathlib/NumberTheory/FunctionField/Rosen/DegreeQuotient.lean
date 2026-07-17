/-
Copyright (c) 2026 María Inés de Frutos-Fernández, Xavier Généreux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: María Inés de Frutos-Fernández, Xavier Généreux
-/
import DrinfeldModules.ForMathlib.NumberTheory.FunctionField.Rosen.PrimeDegreeFinite
import DrinfeldModules.ForMathlib.RingTheory.DedekindDomain.ComapMaximalIdeal
import DrinfeldModules.ForMathlib.RingTheory.DedekindDomain.Factorization
import DrinfeldModules.ForMathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.Ideal.Quotient.Index
--import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Trace.Quotient --TODO: replace by the above.

/-! # Finrank of a quotient ring -/
noncomputable section

open IsDedekindDomain HeightOneSpectrum

section FinrankQuotient

variable {A Fq : Type*} [CommRing A] [Field Fq] [Algebra Fq A] [IsDedekindDomain A]

-- TODO: use Submodule.cardQuot to define degree?
lemma finrank_quotient_pow [Finite Fq] {P : Ideal A} [P.IsMaximal] (hP : P ≠ ⊥) [Finite (A ⧸ P)]
    (n : ℕ) :
    Module.finrank Fq (A ⧸ P ^ n) = n * (Module.finrank Fq (A ⧸ P)) := by
  have := natCard_quotient_pow_of_prime hP n
  have hfin' : Module.Finite Fq (A ⧸ P ^ n) :=
    Module.finite_iff_finite.mpr <|
      Ideal.finite_quotient_pow P.fg_of_isNoetherianRing _
  rwa [← Nat.pow_right_inj (Finite.one_lt_card (α := Fq)), ← Module.natCard_eq_pow_finrank,
    pow_mul', ← Module.natCard_eq_pow_finrank]

-- TODO : Generalize to `[Module.Finite Fq (A ⧸ P.asIdeal)]`? (I think it's a fair amount of work)
-- This would simplify all juggling between `Module.Finite` and `Finite` in the file.
lemma finrank_quotient_eq_sum_factors [Finite Fq]
    (hfin : ∀ P : HeightOneSpectrum A, Finite (A ⧸ P.asIdeal)) {I : Ideal A} (hI : I ≠ 0) :
    Module.finrank Fq (A ⧸ I) =
      ∑ P ∈ (Ideal.finite_factors hI).toFinset,
        (Associates.mk P.asIdeal).count (Associates.mk I).factors
          * Module.finrank Fq (A ⧸ P.asIdeal) := by
  classical
  set S := (Ideal.finite_factors hI).toFinset with hS
  have e : (A ⧸ I) ≃ₗ[Fq] (∀ P : S, A ⧸ (P : HeightOneSpectrum A).maxPowDividing I) :=
    (AlgEquiv.ofRingEquiv (R := Fq) (f := quotientEquivPiMaxPowDividing hI)
      (fun _ ↦ rfl)).toLinearEquiv
  have hfinP (P : S) : Module.Finite Fq (A ⧸ (P : HeightOneSpectrum A).maxPowDividing I) :=
    Module.finite_iff_finite.mpr <|
      Ideal.finite_quotient_pow P.1.asIdeal.fg_of_isNoetherianRing _
  rw [e.finrank_eq, Module.finrank_pi_fintype Fq, ← Finset.sum_coe_sort S]
  refine Finset.sum_congr rfl fun ⟨P, _⟩ _ => finrank_quotient_pow P.ne_bot _

end FinrankQuotient

section FinrankQuotientDegree

open IsDedekindDomain.HeightOneSpectrum FunctionField

variable {A Fq F : Type*} [CommRing A] [IsDedekindDomain A] [Field Fq] [Field F]
  [Algebra Fq F] [Algebra A F] [IsFractionRing A F]

attribute [local instance] instAlgebraValuationSubring instIsScalarTowerValuationSubring
  isLocalization_valuationSubring

lemma finrank_quotient_eq_degree [Algebra Fq A] [IsScalarTower Fq A F] [Finite Fq]
    (P : HeightOneSpectrum A) :
    Module.finrank Fq (A ⧸ P.asIdeal) = (P.valuation F).degree Fq := by
  let w : Place Fq F := P.toPlace Fq
  have : IsScalarTower Fq A w.toValuationSubring :=
    IsScalarTower.of_algebraMap_eq fun y => by
      apply FaithfulSMul.algebraMap_injective w.toValuationSubring F
      simp only [← IsScalarTower.algebraMap_apply]
  -- TODO : Golf when #39287 is available.
  let := IsLocalization.AtPrime.equivQuotMaximalIdealPow P.asIdeal w 1
  rw [pow_one, pow_one] at this
  exact (this.restrictScalars Fq).toLinearEquiv.finrank_eq

-- The residue-field finiteness below comes from `F` being a function field over `Fq`.
variable [Algebra (RatFunc Fq) F] [FunctionField Fq F] [IsScalarTower Fq (RatFunc Fq) F]

include F in
lemma finite_quotient_heightOne [Finite Fq] (P : HeightOneSpectrum A) :
    Finite (A ⧸ P.asIdeal) := by
  let w : Place Fq F := P.toPlace Fq
  have : Finite (w ⧸ IsLocalRing.maximalIdeal w) :=
    ((Module.finite_iff_finite (M := IsLocalRing.ResidueField w)).mp
      (residueField_finite w))
  exact .of_equiv _ (IsLocalization.AtPrime.equivQuotMaximalIdeal P.asIdeal w).toEquiv.symm

lemma finrank_quotient_pow_eq_mul_degree [Algebra Fq A] [IsScalarTower Fq A F] [Finite Fq]
    (P : HeightOneSpectrum A) (n : ℕ) :
    Module.finrank Fq (A ⧸ P.asIdeal ^ n) = n * (P.valuation F).degree Fq := by
  have : P.asIdeal.IsMaximal := P.isMaximal
  have : Finite (A ⧸ P.asIdeal) := finite_quotient_heightOne (Fq := Fq) (F := F) P
  rw [finrank_quotient_pow P.ne_bot, finrank_quotient_eq_degree (F := F)]

lemma natCard_quotient_eq_pow_degree [Algebra Fq A] [IsScalarTower Fq A F] [Finite Fq]
    (P : HeightOneSpectrum A) :
    Nat.card (A ⧸ P.asIdeal) = Nat.card Fq ^ (P.valuation F).degree Fq := by
  have : Finite (A ⧸ P.asIdeal) := finite_quotient_heightOne (Fq := Fq) (F := F) P
  have : Module.Finite Fq (A ⧸ P.asIdeal) := Module.finite_iff_finite.mpr this
  rw [Module.natCard_eq_pow_finrank (K := Fq), finrank_quotient_eq_degree (F := F)]

lemma finrank_quotient_eq_sum_degree [Algebra Fq A] [IsScalarTower Fq A F] [Finite Fq]
    {I : Ideal A} (hI : I ≠ 0) :
    Module.finrank Fq (A ⧸ I) =
      ∑ P ∈ (Ideal.finite_factors hI).toFinset,
        (Associates.mk P.asIdeal).count (Associates.mk I).factors * (P.valuation F).degree Fq := by
  rw [finrank_quotient_eq_sum_factors (Fq := Fq)
    (fun P : HeightOneSpectrum A => finite_quotient_heightOne (Fq := Fq) (F := F) P) hI]
  exact Finset.sum_congr rfl fun P _ => by rw [finrank_quotient_eq_degree (F := F) P]

end FinrankQuotientDegree
