/-
Copyright (c) 2026 María Inés de Frutos-Fernández, Xavier Généreux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: María Inés de Frutos-Fernández, Xavier Généreux
-/
import DrinfeldModules.CoeffRing.Equiv
import DrinfeldModules.CoeffRing.Pole
import DrinfeldModules.ForMathlib.FieldTheory.RatFunc.Valuation
import DrinfeldModules.ForMathlib.RingTheory.DedekindDomain.HeightOneSpectrum
import DrinfeldModules.Infrastructure.ValuationGrind

/-!
# The coefficient ring of a finite place of `k(X)`

Let `P = (f)` be a height-one prime of `k[X]` and `v_P` its associated valuation.
The coefficient ring `coeffRing k v_P` can be written as the set `{g / f ^ n | deg g ≤ n · deg f}`.

## Main results

* `mem_coeffRing_adicValuation_iff`, `mem_coeffRing_inftyValuation_iff`: membership in a
  coefficient ring of `k(X)` in terms of the adic valuations and the valuation at infinity.
* `exists_eq_algebraMap_div_pow_of_mem_coeffRing`: every element of `coeffRing k v_P` is
  `g / f ^ n` with `deg g ≤ n · deg f`.
-/

open Polynomial IsDedekindDomain HeightOneSpectrum WithZero RatFunc Valuation

namespace RatFunc

variable {k : Type*} [Field k] {P : HeightOneSpectrum k[X]}

section membership

variable [DecidableEq k⟮X⟯]

/-- A rational function is regular away from `P` iff it is integral at infinity and at every
other finite place. -/
lemma mem_coeffRing_adicValuation_iff {z : k⟮X⟯} : z ∈ coeffRing k (P.valuation k⟮X⟯) ↔
    inftyValuation k z ≤ 1 ∧ ∀ Q : HeightOneSpectrum k[X], Q ≠ P → Q.valuation k⟮X⟯ z ≤ 1 := by
  rw [mem_coeffRing_iff_valuation]
  refine ⟨fun hz ↦ ⟨hz _ fun h ↦ adicValuation_not_isEquiv_infty_valuation P h.symm,
    fun Q hQ ↦ hz _ fun h ↦ hQ (eq_of_valuation_isEquiv_valuation h)⟩,
    fun ⟨hinf, hQ⟩ w _ _ hw ↦ ?_⟩
  rcases (valuation_isEquiv_infty_or_adic (v := w)).or with h | ⟨Q, hQw, -⟩
  · exact h.le_one_iff_le_one.mpr hinf
  · exact hQw.le_one_iff_le_one.mpr (hQ Q fun hQP ↦ hw (hQP ▸ hQw))

/-- A rational function is regular away from infinity iff it is integral at every finite place. -/
lemma mem_coeffRing_inftyValuation_iff {z : k⟮X⟯} : z ∈ coeffRing k (inftyValuation k) ↔
    ∀ Q : HeightOneSpectrum k[X], Q.valuation k⟮X⟯ z ≤ 1 := by
  rw [mem_coeffRing_iff_valuation]
  refine ⟨fun hz Q ↦ hz _ (adicValuation_not_isEquiv_infty_valuation Q), fun h w _ _ hw ↦ ?_⟩
  obtain ⟨Q, hQw, -⟩ := valuation_isEquiv_adic_of_not_isEquiv_infty hw
  exact hQw.le_one_iff_le_one.mpr (h Q)

lemma exists_algebraMap_eq_of_mem_coeffRing_inftyValuation {z : k⟮X⟯}
    (hz : z ∈ coeffRing k (inftyValuation k)) : ∃ g : k[X], algebraMap k[X] k⟮X⟯ g = z :=
  mem_integers_of_valuation_le_one k⟮X⟯ z (mem_coeffRing_inftyValuation_iff.mp hz)

end membership

lemma intDegree_nonpos_of_mem_coeffRing {z : k⟮X⟯} (hz : z ∈ coeffRing k (P.valuation k⟮X⟯)) :
    z.intDegree ≤ 0 := by
  classical
  exact inftyValuation.mem_valuationSubring_iff.mp
    (mem_coeffRing_adicValuation_iff.mp hz).1

variable [DecidableEq k]

/-- `g / f` is regular away from `P = (f)` when `deg g ≤ deg f`. -/
lemma algebraMap_div_mem_coeffRing {g : k[X]} (hg : g.natDegree ≤ P.monicGenerator.natDegree) :
    algebraMap _ k⟮X⟯ g / algebraMap _ k⟮X⟯ P.monicGenerator ∈ coeffRing k (P.valuation k⟮X⟯) := by
  classical
  rw [mem_coeffRing_adicValuation_iff]
  refine ⟨?_, fun Q hQ ↦ ?_⟩
  · by_cases hg0 : g = 0
    · simp [hg0]
    · grind [inftyValuation_apply, inftyValuation.polynomial, P.monicGenerator_ne_zero]
  · rw [map_div₀, valuation_of_algebraMap, valuation_of_algebraMap,
      intValuation_eq_one_of_ne (span_monicGenerator P) hQ, div_one]
    exact intValuation_le_one Q g

lemma mul_pow_mem_coeffRing_inftyValuation [DecidableEq k⟮X⟯] {z : k⟮X⟯} {n : ℕ}
    (hz : z ∈ coeffRing k (P.valuation k⟮X⟯)) (hn : P.valuation k⟮X⟯ z ≤ exp (n : ℤ)) :
    z * algebraMap k[X] k⟮X⟯ P.monicGenerator ^ n ∈ coeffRing k (inftyValuation k) := by
  rw [mem_coeffRing_inftyValuation_iff]
  intro Q
  rw [map_mul, map_pow]
  by_cases hQ : Q = P
  · subst hQ
    calc Q.valuation k⟮X⟯ z * Q.valuation k⟮X⟯ (algebraMap k[X] k⟮X⟯ Q.monicGenerator) ^ n
            ≤ exp (n : ℤ) * exp (-1) ^ n := by
              rw [adicValuation_algebraMap_monicGenerator]; gcongr
          _ = 1 := by simp [← exp_add]
  · exact mul_le_one' ((mem_coeffRing_adicValuation_iff.mp hz).2 Q hQ)
      (pow_le_one₀ zero_le (Q.valuation_le_one _))

/-- Every element of `coeffRing k v_P` is `g / f ^ n` with `deg g ≤ n · deg f`, `P = (f)`. -/
lemma exists_eq_algebraMap_div_pow_of_mem_coeffRing {z : k⟮X⟯}
    (hz : z ∈ coeffRing k (P.valuation k⟮X⟯)) :
    ∃ (n : ℕ) (g : k[X]), g.natDegree ≤ n * P.monicGenerator.natDegree ∧
      z = algebraMap k[X] k⟮X⟯ g / algebraMap k[X] k⟮X⟯ P.monicGenerator ^ n := by
  classical
  have hf0 (n : ℕ) := pow_ne_zero n (algebraMap_ne_zero P.monicGenerator_ne_zero)
  by_cases hz0 : z = 0
  · exact ⟨0, 0, by simp, by simp_all⟩
  -- `z f ^ n` has no pole once `n ≥ log (v_P z)`
  · obtain ⟨n, hn⟩ : ∃ n : ℕ, P.valuation k⟮X⟯ z ≤ exp (n : ℤ) :=
      ⟨(log (P.valuation k⟮X⟯ z)).toNat, by grind⟩
    obtain ⟨g, hg⟩ := exists_algebraMap_eq_of_mem_coeffRing_inftyValuation
      (mul_pow_mem_coeffRing_inftyValuation hz hn)
    refine ⟨n, g, ?_, by rw [hg, mul_div_cancel_right₀ _ (hf0 _)]⟩
    have h2 := congrArg intDegree hg
    rw [intDegree_polynomial, intDegree_mul hz0 (hf0 _), ← map_pow,
      intDegree_polynomial, natDegree_pow] at h2
    grind [intDegree_nonpos_of_mem_coeffRing]

end RatFunc
