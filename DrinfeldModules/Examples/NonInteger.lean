/-
Copyright (c) 2026 María Inés de Frutos-Fernández, Xavier Généreux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: María Inés de Frutos-Fernández, Xavier Généreux
-/
import DrinfeldModules.Examples.CoeffRing.EllipticCurve
import DrinfeldModules.Examples.CoeffRing.Polynomial
import DrinfeldModules.ForMathlib.RingTheory.DedekindDomain.HeightOneSpectrum.Polynomial

/-! # Examples of non-integers

In this file we provide examples of non-integers for several coefficient rings of Drinfeld modules.

## Main results

* `inftyValuationNonInteger` : `X` is non-integral at the valuation at infinity on `k⟮X⟯`.
* `adicValuationNonInteger` : `1 / P.monicGenerator` is non-integral at the `P`-adic valuation.
* `Examples.EllipticCurve.nonInteger` : a non-integer at the valuation at infinity on the function
  field of the elliptic curve `y ^ 2 + y = x ^ 3 + x + 1` over `𝔽₂`.
-/

noncomputable section

open RatFunc Polynomial Valuation
section Polynomial

variable {k Γ : Type*} [Field k] [DecidableEq k⟮X⟯]

/-- `X` is non-integral at the valuation at infinity on `k⟮X⟯`. -/
instance inftyValuationNonInteger : (inftyValuation k).NonInteger k[X] where
  val := X
  one_lt_valuation_val := by
    simp only [algebraMap_X, inftyValuation.X]
    decide

instance coeffRingInftyValuationNonInteger :
    (inftyValuation k).NonInteger (coeffRing k (inftyValuation k)) :=
  have := isCoeffRing_inftyValuation_polynomial k
  IsCoeffRing.nonIntegerCoeffRing k (inftyValuation k) k[X]

end Polynomial

section AdicValuation

open IsDedekindDomain HeightOneSpectrum Polynomial RatFunc Valuation WithZero Ideal

namespace IsDedekindDomain.HeightOneSpectrum

variable {k : Type*} [Field k] (P : HeightOneSpectrum k[X]) {f : k[X]}

lemma ne_zero_of_span_eq_asIdeal (hf : span {f} = P.asIdeal) : f ≠ 0 :=
  fun h ↦ P.ne_bot (by simp_all)

lemma inv_algebraMap_mem_coeffRing_adicValuation (hf : span {f} = P.asIdeal) :
    (algebraMap k[X] k⟮X⟯ f)⁻¹ ∈ coeffRing k (P.valuation k⟮X⟯) := by
  classical
  have hf0 : f ≠ 0 := P.ne_zero_of_span_eq_asIdeal hf
  intro Q hQP
  rw [← Q.toValuationSubring.valuation_le_one_iff]
  by_cases hQ : Q.valuation.IsEquiv (inftyValuation k)
  · rw [hQ.le_one_iff_le_one]
    simp [inftyValuation_apply, RatFunc.inftyValuation.polynomial k hf0, ← exp_zero]
  · obtain ⟨u, hu, -⟩ := valuation_isEquiv_adic_of_not_isEquiv_infty hQ
    rw [hu.le_one_iff_le_one, map_inv₀, valuation_of_algebraMap,
      intValuation_eq_one_of_ne hf fun h ↦ hQP (h ▸ hu), inv_one]

lemma adicValuation_algebraMap (hf : span {f} = P.asIdeal) :
    P.valuation k⟮X⟯ (algebraMap k[X] k⟮X⟯ f) = exp (-1) := by
  simp [valuation_of_algebraMap, P.intValuation_singleton (P.ne_zero_of_span_eq_asIdeal hf) hf.symm]

variable [DecidableEq k]

@[simp] lemma adicValuation_algebraMap_monicGenerator :
    P.valuation k⟮X⟯ (algebraMap k[X] k⟮X⟯ P.monicGenerator) = exp (-1) :=
  P.adicValuation_algebraMap P.span_monicGenerator

/-- The non-integer `1 / P.monicGenerator` at the place `P`, as an element of its
  coefficient ring. -/
noncomputable def adicNonInteger : coeffRing k (P.valuation k⟮X⟯) :=
  ⟨(algebraMap k[X] k⟮X⟯ P.monicGenerator)⁻¹,
    P.inv_algebraMap_mem_coeffRing_adicValuation P.span_monicGenerator⟩

@[simp]
lemma algebraMap_adicNonInteger :
    algebraMap _ k⟮X⟯ P.adicNonInteger = (algebraMap k[X] k⟮X⟯ P.monicGenerator)⁻¹ :=
  rfl

@[simp]
lemma coe_adicNonInteger : P.adicNonInteger = (algebraMap k[X] k⟮X⟯ P.monicGenerator)⁻¹ :=
  rfl

lemma adicNonInteger_ne_zero : P.adicNonInteger ≠ 0 := by
  simp [adicNonInteger, Subtype.ext_iff, P.monicGenerator_ne_zero]

/-- The non-integer `1 / P.monicGenerator` at the `P`-adic valuation. -/
noncomputable instance adicValuationNonInteger :
    (P.valuation k⟮X⟯).NonInteger (coeffRing k (P.valuation k⟮X⟯)) where
  val := P.adicNonInteger
  one_lt_valuation_val := by simp [← exp_zero]

end IsDedekindDomain.HeightOneSpectrum

end AdicValuation

namespace Examples

namespace EllipticCurve

variable [DecidableEq k⟮X⟯]

/-- A non-integer on `A` at the valuation at infinity on the function field of the elliptic curve
`y ^ 2 + y = x ^ 3 + x + 1` over `𝔽₂`. -/
instance nonInteger : v.NonInteger A where
  val := x
  one_lt_valuation_val := by
    convert one_lt_v_x'; simp [x'_eq_x]

/-- A non-integer at the valuation at infinity on the function field of the elliptic curve
`y ^ 2 + y = x ^ 3 + x + 1` over `𝔽₂`, as an element of `coeffRing k v`. -/
instance coeffRingNonInteger : v.NonInteger (coeffRing k v) :=
  have := isCoeffRing_inftyValuation_polynomial k
  IsCoeffRing.nonIntegerCoeffRing k v A

end EllipticCurve

end Examples
