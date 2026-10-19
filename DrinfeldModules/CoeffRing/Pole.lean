/-
Copyright (c) 2026 María Inés de Frutos-Fernández, Xavier Généreux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: María Inés de Frutos-Fernández, Xavier Généreux
-/
import DrinfeldModules.CoeffRing.Examples

/-! # Examples of poles

In this file we provide examples of poles for several coefficient rings of Drinfeld modules.

## Main results

* `inftyValuationPole` : `X` is a pole for the valuation at infinity on `k⟮X⟯`.
* `adicValuationPole` : if `P` is the place of `k⟮X⟯` induced by the irreducible polynomial `f`,
  then `f⁻¹` is a pole for the `P`-adic valuation. TODO: concrete example is sorried.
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
  have := isCoeffRing_polynomial k
  IsCoeffRing.poleCoeffRing k (inftyValuation k) k[X]

end Polynomial

section AdicValuation

open IsDedekindDomain HeightOneSpectrum Polynomial RatFunc Valuation WithZero Ideal

variable {k : Type*} [Field k] (P : HeightOneSpectrum k[X]) {f : k[X]}

lemma ne_zero_of_span_eq_asIdeal (hf : span {f} = P.asIdeal) : f ≠ 0 :=
  fun h ↦ P.ne_bot (by simp_all)

lemma inv_algebraMap_mem_coeffRing_adicValuation (hf : span {f} = P.asIdeal) :
    (algebraMap k[X] k⟮X⟯ f)⁻¹ ∈ coeffRing k (P.valuation k⟮X⟯) := by
  classical
  have hf0 : f ≠ 0 := ne_zero_of_span_eq_asIdeal P hf
  intro Q hQP
  rw [← Q.toValuationSubring.valuation_le_one_iff]
  by_cases hQ : Q.valuation.IsEquiv (inftyValuation k)
  · rw [hQ.le_one_iff_le_one]
    simp [inftyValuation_apply, RatFunc.inftyValuation.polynomial k hf0, ← exp_zero]
  · obtain ⟨u, hu, -⟩ := valuation_isEquiv_adic_of_not_isEquiv_infty hQ
    have hval : u.valuation k⟮X⟯ (algebraMap k[X] k⟮X⟯ f) = 1 := by
      rw [valuation_of_algebraMap, intValuation_eq_one_iff_mem_primeCompl]
      exact fun hmem ↦ hQP ((HeightOneSpectrum.ext (P.isMaximal.eq_of_le u.isPrime.ne_top
        (hf ▸ (u.asIdeal.span_singleton_le_iff_mem).mpr hmem))).symm ▸ hu)
    rw [hu.le_one_iff_le_one, map_inv₀, hval, inv_one]

lemma adicValuation_inv_algebraMap (hf : span {f} = P.asIdeal) :
    P.valuation k⟮X⟯ (algebraMap k[X] k⟮X⟯ f)⁻¹ = exp 1 := by
  simp [valuation_of_algebraMap, P.intValuation_singleton (ne_zero_of_span_eq_asIdeal P hf) hf.symm]

lemma one_lt_adicValuation_inv_algebraMap (hf : span {f} = P.asIdeal) :
    1 < P.valuation k⟮X⟯ (algebraMap k[X] k⟮X⟯ f)⁻¹ := by
  simp [adicValuation_inv_algebraMap P hf, ← exp_zero]

/-- `X` is a pole for the valuation at infinity on `k⟮X⟯`. -/
noncomputable def adicPole (hf : span {f} = P.asIdeal) :
    coeffRing k (P.valuation k⟮X⟯) :=
  ⟨(algebraMap k[X] k⟮X⟯ f)⁻¹, inv_algebraMap_mem_coeffRing_adicValuation P hf⟩

@[simp]
lemma algebraMap_adicPole (hf : span {f} = P.asIdeal) :
    algebraMap _ k⟮X⟯ (adicPole P hf) = (algebraMap k[X] k⟮X⟯ f)⁻¹ :=
rfl

@[simp]
lemma coe_adicPole (hf : span {f} = P.asIdeal) :
    adicPole P hf = (algebraMap k[X] k⟮X⟯ f)⁻¹ :=
rfl

lemma adicPole_ne_zero (hf : span {f} = P.asIdeal) : adicPole P hf ≠ 0 := by
  simp [adicPole, Subtype.ext_iff, inv_eq_zero, ne_zero_of_span_eq_asIdeal P hf]

/-- If `P` is the place of `k⟮X⟯` induced by the irreducible polynomial `f`, then `f⁻¹` is a
pole for the `P`-adic valuation. -/
noncomputable instance adicValuationPole :
    (P.valuation k⟮X⟯).Pole (coeffRing k (P.valuation k⟮X⟯)) where
  pole := adicPole P (span_singleton_generator _)
  one_lt_valuation_pole :=
    one_lt_adicValuation_inv_algebraMap P (span_singleton_generator _)

namespace DrinfeldModule.Example

-- TODO: missing documentation

abbrev F3 := ZMod 3

def poly : F3[X] := Polynomial.X ^ 2 + 1

abbrev polyInv : F3⟮X⟯ := ((X : F3[X]) ^ 2 + 1 : F3⟮X⟯)⁻¹

lemma irred_poly : Irreducible poly := sorry

def p := (ofPrime (prime_span_singleton_iff.mpr irred_poly.prime))

def A := Algebra.adjoin F3 {((X : F3[X]) ^ 2 + 1 : F3⟮X⟯)⁻¹}

instance : IsCoeffRing F3 (p.valuation F3⟮X⟯) A where
  reg a v hv    := by sorry
  univ B _ _ hB := by sorry

instance : (p.valuation F3⟮X⟯).Pole A :=
  IsCoeffRing.pole F3 (p.valuation (F3⟮X⟯)) A

end DrinfeldModule.Example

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
  have := isCoeffRing_polynomial k
  IsCoeffRing.poleCoeffRing k v A

end EllipticCurve

end Examples
