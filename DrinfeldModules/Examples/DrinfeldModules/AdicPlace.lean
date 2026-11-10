/-
Copyright (c) 2026 María Inés de Frutos-Fernández, Xavier Généreux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: María Inés de Frutos-Fernández, Xavier Généreux
-/
import DrinfeldModules.Examples.Pole
import DrinfeldModules.Rank

/-!
# The rank of a Drinfeld module over the coefficient ring associated to an adic place of `k(X)`

Let `P = (m)` be a height-one prime of `Fq[X]`, let `A` be a coefficient ring for the `P`-adic
valuation `v_P` and let `ϕ` be a Drinfeld `A`-module. If `a : A` is the pole `1 / m`, then the
`τ`-degree of `ϕ a` is `rank ϕ · deg m`.
For `A = coeffRing Fq v_P` this element `a` is `P.adicPole`.
-/

universe u

open Polynomial RatFunc Valuation Algebra IsDedekindDomain HeightOneSpectrum WithZero

section AdicPlaceRank

variable {R Fq : Type u} {p k : ℕ} [CommRing R] [RingFrobData R p k]
  [CharP R p] [Fact (Nat.Prime p)] [Field Fq] [Finite Fq] [h_card : Fact (Nat.card Fq = p ^ k)]
  [Algebra Fq R] [DecidableEq R] [IsDomain R] [DecidableEq Fq]

variable [∀ x : Fq⟮X⟯, Module.Finite Fq[x] (integralClosure Fq[x] Fq⟮X⟯)]

variable (P : HeightOneSpectrum Fq[X])
  [Module.Finite Fq[coeffRing.pole Fq (P.valuation Fq⟮X⟯)]
    (integralClosure Fq[coeffRing.pole Fq (P.valuation Fq⟮X⟯)] Fq⟮X⟯)] -- TODO: keep consistent

variable {A : Type u} [CommRing A] [Algebra A R] [Algebra Fq A] [Algebra A Fq⟮X⟯]
  [FaithfulSMul A Fq⟮X⟯] [IsScalarTower Fq A Fq⟮X⟯] [IsCoeffRing Fq (P.valuation Fq⟮X⟯) A]
  (ϕ : DrinfeldModule A R Fq (P.valuation Fq⟮X⟯)) {a : A}

/-- Let `P = (m)` be a finite place of `Fq(X)` and `A` a coefficient ring for `v_P`. If `a : A` is
the pole `1 / m`, a Drinfeld `A`-module `ϕ` satisfies `(ϕ a).natDegree = ϕ.rank * deg P`.
Analogous to `rank_eq_natDegree` for `v_∞`. -/
lemma DrinfeldModule.natDegree_apply_eq_rank_mul_degree
    (ha : algebraMap A Fq⟮X⟯ a = (algebraMap Fq[X] Fq⟮X⟯ P.monicGenerator)⁻¹) :
    (ϕ a).natDegree = ϕ.rank * (P.valuation Fq⟮X⟯).degree Fq := by
  have h := ϕ.deg_tau_valuation_eq_valuation_pow_rank a
  have hne : ϕ a ≠ 0 := (map_ne_zero_iff _ ϕ.injective).mpr (fun ha0 ↦ by
      simpa [ha0, P.monicGenerator_ne_zero] using ha.symm)
  simp_all
  norm_cast at h

/-- `(ϕ a).natDegree = ϕ.rank * deg m` for the monic generator `m` of `P` and `a = 1 / m`. -/
lemma DrinfeldModule.natDegree_apply_eq_rank_mul_natDegree
    (ha : algebraMap A Fq⟮X⟯ a = (algebraMap Fq[X] Fq⟮X⟯ P.monicGenerator)⁻¹) :
    (ϕ a).natDegree = ϕ.rank * P.monicGenerator.natDegree := by
  rw [natDegree_apply_eq_rank_mul_degree P ϕ ha, degree_eq_natDegree_monicGenerator]

end AdicPlaceRank
