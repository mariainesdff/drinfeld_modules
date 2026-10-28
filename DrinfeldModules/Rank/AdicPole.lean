/-
Copyright (c) 2026 María Inés de Frutos-Fernández, Xavier Généreux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: María Inés de Frutos-Fernández, Xavier Généreux
-/
import DrinfeldModules.CoeffRing.Pole
import DrinfeldModules.Rank

/-!
# The rank at the pole of a finite place of `k(X)`

Let `P = (f)` be a height-one prime of `Fq[X]` and let `ϕ` be a Drinfeld module for
the coefficient ring `coeffRing Fq v_P`.
Then, the `τ`-degree of the image of the pole `1 / f` is `rank ϕ · deg f`.
-/

universe u

open Polynomial RatFunc Valuation Algebra IsDedekindDomain HeightOneSpectrum WithZero

section AdicPlaceRank

variable {R Fq : Type u} {p k : ℕ} [CommRing R] [RingFrobData R p k]
  [CharP R p] [Fact (Nat.Prime p)] [Field Fq] [Finite Fq] [h_card : Fact (Nat.card Fq = p ^ k)]
  [Algebra Fq R] [DecidableEq R] [IsDomain R] [DecidableEq Fq]

variable [∀ x : Fq⟮X⟯, Module.Finite Fq[x] (integralClosure Fq[x] Fq⟮X⟯)]

variable (P : HeightOneSpectrum Fq[X]) [Algebra (coeffRing Fq (P.valuation Fq⟮X⟯)) R]
  [Module.Finite Fq[coeffRing.pole Fq (P.valuation Fq⟮X⟯)]
    (integralClosure Fq[coeffRing.pole Fq (P.valuation Fq⟮X⟯)] Fq⟮X⟯)] -- TODO: keep consistent
  (ϕ : DrinfeldModule (coeffRing Fq (P.valuation Fq⟮X⟯)) R Fq (P.valuation Fq⟮X⟯))

/-- Let `P = (f)` be a finite place of `Fq(X)`. A Drinfeld module `ϕ` on `coeffRing Fq v_P`
satisfies `(ϕ (1 / f)).natDegree = ϕ.rank * deg P`. Analogous to `rank_eq_natDegree` for `v_∞`. -/
lemma DrinfeldModule.natDegree_apply_adicPole :
    (ϕ P.adicPole).natDegree = ϕ.rank * (P.valuation Fq⟮X⟯).degree Fq := by
  have h := ϕ.deg_tau_valuation_eq_valuation_pow_rank P.adicPole
  have hne : ϕ P.adicPole ≠ 0 := fun h0 ↦ P.adicPole_ne_zero (ϕ.injective (by rw [h0, map_zero]))
  simp_all
  norm_cast at h

/-- `(ϕ (1 / f)).natDegree = ϕ.rank * deg f` for the monic generator `f` of `P`. -/
lemma DrinfeldModule.natDegree_apply_adicPole_monicGenerator :
    (ϕ P.adicPole).natDegree = ϕ.rank * P.monicGenerator.natDegree := by
  rw [natDegree_apply_adicPole, degree_eq_natDegree_monicGenerator]

end AdicPlaceRank
