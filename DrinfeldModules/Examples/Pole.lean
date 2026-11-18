/-
Copyright (c) 2026 María Inés de Frutos-Fernández, Xavier Généreux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: María Inés de Frutos-Fernández, Xavier Généreux
-/
import DrinfeldModules.Examples.CoeffRing.EllipticCurve
import DrinfeldModules.Examples.CoeffRing.Polynomial
import DrinfeldModules.ForMathlib.RingTheory.DedekindDomain.HeightOneSpectrum.Polynomial

/-! # Examples of poles

In this file we provide examples of poles for several coefficient rings of Drinfeld modules.

## Main results

* `inftyValuationPole` : `X` is a pole for the valuation at infinity on `k⟮X⟯`.
* `adicValuationPole` : `1 / P.monicGenerator` is a pole for the `P`-adic valuation.
* `Examples.EllipticCurve.pole` : a pole for the valuation at infinity on the function field of
  the elliptic curve `y ^ 2 + y = x ^ 3 + x + 1` over `𝔽₂`.
-/

noncomputable section

open RatFunc Polynomial Valuation
section Polynomial

variable {k Γ : Type*} [Field k] [DecidableEq k⟮X⟯]

/-- `X` is a pole for the valuation at infinity on `k⟮X⟯`. -/
instance inftyValuationPole : (inftyValuation k).Pole k[X] where
  pole := X
  one_lt_valuation_pole := by
    simp only [algebraMap_X, inftyValuation.X]
    decide

instance coeffRingInftyValuationPole :
    (inftyValuation k).Pole (coeffRing k (inftyValuation k)) :=
  have := isCoeffRing_inftyValuation_polynomial k
  IsCoeffRing.poleCoeffRing k (inftyValuation k) k[X]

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

/-- The pole `1 / P.monicGenerator` of the place `P`, as an element of its coefficient ring. -/
noncomputable def adicPole : coeffRing k (P.valuation k⟮X⟯) :=
  ⟨(algebraMap k[X] k⟮X⟯ P.monicGenerator)⁻¹,
    P.inv_algebraMap_mem_coeffRing_adicValuation P.span_monicGenerator⟩

@[simp]
lemma algebraMap_adicPole :
    algebraMap _ k⟮X⟯ P.adicPole = (algebraMap k[X] k⟮X⟯ P.monicGenerator)⁻¹ :=
  rfl

@[simp]
lemma coe_adicPole : P.adicPole = (algebraMap k[X] k⟮X⟯ P.monicGenerator)⁻¹ :=
  rfl

lemma adicPole_ne_zero : P.adicPole ≠ 0 := by
  simp [adicPole, Subtype.ext_iff, P.monicGenerator_ne_zero]

/-- The pole `1 / P.monicGenerator` for the `P`-adic valuation. -/
noncomputable instance adicValuationPole :
    (P.valuation k⟮X⟯).Pole (coeffRing k (P.valuation k⟮X⟯)) where
  pole := P.adicPole
  one_lt_valuation_pole := by simp [← exp_zero]

end IsDedekindDomain.HeightOneSpectrum

end AdicValuation

namespace Examples

namespace EllipticCurve

variable [DecidableEq k⟮X⟯]

/-- A pole for the valuation at infinity on the function field of the elliptic curve
`y ^ 2 + y = x ^ 3 + x + 1` over `𝔽₂`. -/
instance pole : v.Pole A where
  pole := x
  one_lt_valuation_pole := by
    convert one_lt_v_x'; simp [x'_eq_x]

/-- A pole for the valuation at infinity on the function field of the elliptic curve
`y ^ 2 + y = x ^ 3 + x + 1` over `𝔽₂`, as an element of `coeffRing k v`. -/
instance coeffRingPole : v.Pole (coeffRing k v) :=
  have := isCoeffRing_inftyValuation_polynomial k
  IsCoeffRing.poleCoeffRing k v A

end EllipticCurve

end Examples
