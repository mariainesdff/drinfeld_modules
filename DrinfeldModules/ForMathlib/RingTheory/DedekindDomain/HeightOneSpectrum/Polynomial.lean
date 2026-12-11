/-
Copyright (c) 2026 María Inés de Frutos-Fernández, Xavier Généreux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: María Inés de Frutos-Fernández, Xavier Généreux
-/
import DrinfeldModules.ForMathlib.NumberTheory.FunctionField.DegreeQuotient
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
import Mathlib.RingTheory.PrincipalIdealDomain

/-! # The monic generator of a height-one prime of `k[X]`

Let `k` be a field and `P` be a height-one prime of `k[X]`.
The polynomial `P.monicGenerator` is the monic polynomial generating `P`.

TODO: Generalize to any PID? -/

open Polynomial Ideal

namespace IsDedekindDomain.HeightOneSpectrum

variable {k : Type*} [Field k]

lemma generator_ne_zero (P : HeightOneSpectrum k[X]) :
    Submodule.IsPrincipal.generator P.asIdeal ≠ 0 := by
  simpa [Submodule.IsPrincipal.eq_bot_iff_generator_eq_zero] using P.ne_bot

variable [DecidableEq k]

/-- The monic generator of a height-one prime of `k[X]`. -/
noncomputable def monicGenerator (P : HeightOneSpectrum k[X]) : k[X] :=
  normalize (Submodule.IsPrincipal.generator P.asIdeal)

lemma monic_monicGenerator (P : HeightOneSpectrum k[X]) : P.monicGenerator.Monic :=
  monic_normalize P.generator_ne_zero

lemma irreducible_monicGenerator (P : HeightOneSpectrum k[X]) : Irreducible P.monicGenerator :=
  (normalize_associated _).symm.irreducible
    (Submodule.IsPrincipal.prime_generator_of_isPrime _ P.ne_bot).irreducible

lemma monicGenerator_ne_zero (P : HeightOneSpectrum k[X]) : P.monicGenerator ≠ 0 :=
  P.irreducible_monicGenerator.ne_zero

lemma span_monicGenerator (P : HeightOneSpectrum k[X]) :
    span {P.monicGenerator} = P.asIdeal := by
  rw [monicGenerator, span_singleton_eq_span_singleton.mpr (normalize_associated _),
    span_singleton_generator]

/-- The monic generator is the unique monic polynomial generating `P`. -/
lemma monicGenerator_eq_of_span_eq {P : HeightOneSpectrum k[X]} {f : k[X]} (hf : f.Monic)
    (h : span {f} = P.asIdeal) : P.monicGenerator = f :=
  eq_of_monic_of_associated P.monic_monicGenerator hf
    (span_singleton_eq_span_singleton.mp (by rw [span_monicGenerator, h]))

instance (P : HeightOneSpectrum k[X]) : Fact (Irreducible P.monicGenerator) :=
  ⟨P.irreducible_monicGenerator⟩

/-- The degree of the place `P = (f)` of `k(X)` is `deg f`. -/
lemma degree_eq_natDegree_monicGenerator (P : HeightOneSpectrum k[X]) :
    (P.valuation (RatFunc k)).degree k = P.monicGenerator.natDegree := by
  rw [← finrank_quotient_eq_degree, ← span_monicGenerator, finrank_quotient_span_eq_natDegree]

end IsDedekindDomain.HeightOneSpectrum
