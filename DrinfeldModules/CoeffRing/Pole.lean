/-
Copyright (c) 2026 María Inés de Frutos-Fernández, Xavier Généreux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: María Inés de Frutos-Fernández, Xavier Généreux
-/
import DrinfeldModules.CoeffRing.Examples

/-! # Examples of poles -/

noncomputable section

open RatFunc Polynomial
section Polynomial

variable {k Γ : Type*} [Field k] [DecidableEq k⟮X⟯]

instance inftyValuation_pole : (inftyValuation k).ExistsPole k[X] where
  pole := X
  one_lt_valuation_pole := by
    simp only [algebraMap_X, inftyValuation.X]
    decide

instance coeffRing_inftyValuation_existsPole :
    (inftyValuation k).ExistsPole (coeffRing k (inftyValuation k)) :=
  have := polynomial_isCoeffRing k
  IsCoeffRing.existsPole_coeffRing k (inftyValuation k) k[X]

end Polynomial

section AdicValuation

open IsDedekindDomain HeightOneSpectrum Polynomial RatFunc Valuation WithZero Ideal

/-
Question X:
Here I model the height one prime with
`(P : HeightOneSpectrum k[X]) {f : k[X]} (hf : span {f} = P.asIdeal)`.

Alternatively, we could make a def
`HeightOneSpectrum.ofIrr (f : k[X]) (hf : Irreducible f) : HeightOneSpectrum k[X]`,
carry the hypotheses `(f : k[X]) (hf : Irreducible f)` around and
use `HeightOneSpectrum.ofIrr f hf` instead of `P`.
-/

variable {k : Type*} [Field k] (P : HeightOneSpectrum k[X]) {f : k[X]}

-- def IsDedekindDomain.HeightOneSpectrum.ofIrreducible {f : k[X]} (hf : Irreducible f) :
--     HeightOneSpectrum k[X] :=
--   ofPrime (prime_span_singleton_iff.mpr hf.prime)

lemma ne_zero_of_span_eq_asIdeal (hf : span {f} = P.asIdeal) : f ≠ 0 :=
  fun h ↦ P.ne_bot (by simp_all)

lemma inv_algebraMap_mem_coeffRing_adicValuation (hf : span {f} = P.asIdeal) :
    (algebraMap k[X] (RatFunc k) f)⁻¹ ∈ coeffRing k (P.valuation (RatFunc k)) := by
  classical
  have hf0 : f ≠ 0 := ne_zero_of_span_eq_asIdeal P hf
  intro Q hQP
  rw [← Q.toValuationSubring.valuation_le_one_iff]
  by_cases hQ : Q.valuation.IsEquiv (inftyValuation k)
  · rw [hQ.le_one_iff_le_one]
    simp [inftyValuation_apply, RatFunc.inftyValuation.polynomial k hf0, ← exp_neg, ← exp_zero]
  · obtain ⟨u, hu, -⟩ := valuation_isEquiv_adic_of_not_isEquiv_infty hQ
    have hval : u.valuation (RatFunc k) (algebraMap k[X] (RatFunc k) f) = 1 := by
      rw [valuation_of_algebraMap, intValuation_eq_one_iff_mem_primeCompl]
      exact fun hmem ↦ hQP ((HeightOneSpectrum.ext (P.isMaximal.eq_of_le u.isPrime.ne_top
        (hf ▸ (u.asIdeal.span_singleton_le_iff_mem).mpr hmem))).symm ▸ hu)
    rw [hu.le_one_iff_le_one, map_inv₀, hval, inv_one]

lemma adicValuation_inv_algebraMap (hf : span {f} = P.asIdeal) :
    P.valuation (RatFunc k) (algebraMap k[X] (RatFunc k) f)⁻¹ = exp 1 := by
  simp [valuation_of_algebraMap, P.intValuation_singleton (ne_zero_of_span_eq_asIdeal P hf) hf.symm]

lemma one_lt_adicValuation_inv_algebraMap (hf : span {f} = P.asIdeal) :
    1 < P.valuation (RatFunc k) (algebraMap k[X] (RatFunc k) f)⁻¹ := by
  simp [adicValuation_inv_algebraMap P hf, ← exp_zero]

noncomputable def adicPole (hf : span {f} = P.asIdeal) :
    coeffRing k (P.valuation (RatFunc k)) :=
  ⟨(algebraMap k[X] (RatFunc k) f)⁻¹, inv_algebraMap_mem_coeffRing_adicValuation P hf⟩

@[simp]
lemma algebraMap_adicPole (hf : span {f} = P.asIdeal) :
    algebraMap _ (RatFunc k) (adicPole P hf) = (algebraMap k[X] (RatFunc k) f)⁻¹ :=
rfl

@[simp]
lemma coe_adicPole (hf : span {f} = P.asIdeal) :
    adicPole P hf = (algebraMap k[X] (RatFunc k) f)⁻¹ :=
rfl

lemma adicPole_ne_zero (hf : span {f} = P.asIdeal) : adicPole P hf ≠ 0 := by
  simp [adicPole, Subtype.ext_iff, inv_eq_zero, ne_zero_of_span_eq_asIdeal P hf]

noncomputable instance adicValuation_existsPole :
    (P.valuation (RatFunc k)).ExistsPole (coeffRing k (P.valuation (RatFunc k))) where
  pole := adicPole P (span_singleton_generator _)
  one_lt_valuation_pole :=
    one_lt_adicValuation_inv_algebraMap P (span_singleton_generator _)

namespace DrinfeldModule.Example

abbrev F3 := ZMod 3

def poly : F3[X] := Polynomial.X ^ 2 + 1

abbrev poly_inv : RatFunc F3 := ((X : F3[X]) ^ 2 + 1 : RatFunc F3)⁻¹

lemma irred_poly : Irreducible poly := sorry

def p := (ofPrime (prime_span_singleton_iff.mpr irred_poly.prime))

def A := Algebra.adjoin F3 {((X : F3[X]) ^ 2 + 1 : RatFunc F3)⁻¹}

instance : IsCoeffRing F3 (p.valuation F3⟮X⟯) A where
  reg a v hv    := by sorry
  univ B _ _ hB := by sorry

instance : (p.valuation F3⟮X⟯).ExistsPole A :=
  IsCoeffRing.existsPole F3 (p.valuation (RatFunc F3)) A

end DrinfeldModule.Example

end AdicValuation

section EllipticCurve

variable [DecidableEq k⟮X⟯]

instance v_pole : v.ExistsPole A where
  pole := x
  one_lt_valuation_pole := by
    convert one_lt_v_x'; simp [x'_eq_x]

instance coeffRing_v_existsPole : v.ExistsPole (coeffRing k v) :=
  have := polynomial_isCoeffRing k
  IsCoeffRing.existsPole_coeffRing k v A

end EllipticCurve
