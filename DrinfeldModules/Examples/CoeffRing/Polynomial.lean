/-
Copyright (c) 2026 María Inés de Frutos-Fernández, Xavier Généreux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: María Inés de Frutos-Fernández, Xavier Généreux
-/
import DrinfeldModules.CoeffRing.Defs
import DrinfeldModules.ForMathlib.FieldTheory.RatFunc.Basic
import DrinfeldModules.ForMathlib.RingTheory.DedekindDomain.ComapMaximalIdeal
import Mathlib.NumberTheory.RatFunc.Ostrowski

/-! # The coefficient ring for the valuation at infinity on `Fq(t)`.

## Main results

* `Valuation.isCoeffRing_inftyValuation_polynomial` : the polynomial ring `k[X]` is a coefficient
  ring for the valuation at infinity on `k⟮X⟯`.

-/

noncomputable section

open RatFunc Polynomial Valuation

section Polynomial

open IsDedekindDomain.HeightOneSpectrum Polynomial WithZero RatFunc

variable {k F : Type*} [Field k] [Field F] [DecidableEq k⟮X⟯]

lemma RatFunc.denom_eq_one_of_mem_coeffRing {B : Type*} [CommRing B] [Algebra B k⟮X⟯] {b : B}
    (hb : algebraMap _ _ b ∈ coeffRing k (inftyValuation k)) :
    (algebraMap B k⟮X⟯ b).denom = 1 := by
  simp only [mem_coeffRing_iff] at hb
  contrapose! hb
  have hb0 : (algebraMap B k⟮X⟯ b).denom ≠ 0 := denom_ne_zero (algebraMap B k⟮X⟯ b)
  obtain ⟨p, hp_irred, hp_dvd⟩ : ∃ p, Irreducible p ∧ p ∣ (algebraMap B k⟮X⟯ b).denom := by
    apply WfDvdMonoid.exists_irreducible_factor _ hb0
    rwa [(monic_denom _).isUnit_iff]
  set mp : IsDedekindDomain.HeightOneSpectrum k[X] :=
    ofPrime (Ideal.prime_span_singleton_iff.mpr hp_irred.prime)
  have hmp : mp.asIdeal = Ideal.span {p} := rfl
  use mp.toPlace k
  refine ⟨?_, ?_⟩
  · exact fun h ↦ adicValuation_not_isEquiv_infty_valuation mp
      ((Valuation.isEquiv_valuation_valuationSubring _).trans h)
  · rw [Place.ofValuationSubring_valuationSubring, mem_valuationSubring_iff, not_le,
      ← num_div_denom (algebraMap B k⟮X⟯ b), div_eq_mul_inv]
    have hnum : 1 ≤ mp.valuation _ (algebraMap _ k⟮X⟯ (algebraMap B k⟮X⟯ b).num) := by
      rw [← not_lt, valuation_lt_one_iff_dvd, hmp, Ideal.span_singleton_dvd_span_singleton_iff_dvd]
      exact fun this ↦ Irreducible.not_isUnit hp_irred
        (IsCoprime.isUnit_of_dvd' (isCoprime_num_denom _) this hp_dvd)
    simp only [map_mul, map_inv₀]
    rw [eq_of_le_of_ge (valuation_le_one mp _) hnum, one_mul,
      one_lt_inv₀ (by simp [pos_iff, hb0]), valuation_lt_one_iff_dvd, hmp,
      Ideal.span_singleton_dvd_span_singleton_iff_dvd]
    exact hp_dvd

variable (k)

theorem Valuation.isCoeffRing_inftyValuation_polynomial :
    IsCoeffRing k (inftyValuation k) k[X] where
  reg p S hne := by
    obtain ⟨u, hu, _⟩ := valuation_isEquiv_adic_of_not_isEquiv_infty hne
    rw [← S.valuation_le_one_iff, IsEquiv.le_one_iff_le_one hu]
    exact valuation_le_one u p
  univ B _ _ hB := by
    have hdenom (x : B) : (algebraMap B k⟮X⟯ x).denom = 1 :=
      denom_eq_one_of_mem_coeffRing (hB x)
    have hnum (x : B) : (algebraMap B k⟮X⟯ x).num = algebraMap B k⟮X⟯ x := by
      conv_rhs => rw [← num_div_denom (algebraMap B k⟮X⟯ x)]
      simp [hdenom]
    set f : B →+* k[X] := {
      toFun x       := (algebraMap B k⟮X⟯ x).num
      map_one'      := by simp
      map_mul' x y  := by simpa using num_mul_of_denom_eq_one (hdenom x) (hdenom y)
      map_zero'     := by simp
      map_add' x y  := by simpa using num_add_of_denom_eq_one (hdenom x) (hdenom y)
    } with hf
    use f
    ext x
    simp only [hf, RingHom.coe_comp, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
      Function.comp_apply]
    rw [← coePolynomial, hnum x]

end Polynomial
