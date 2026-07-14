import DrinfeldModules.CoeffRing.Pole
import DrinfeldModules.ForMathlib.Algebra.SkewPolynomial.AlgebraMap
import DrinfeldModules.ForMathlib.Algebra.SkewPolynomial.Degree.Aeval
import DrinfeldModules.Rank

namespace DrinfeldModule

universe u

open Polynomial RatFunc

section RatFunc

variable {F : Type*} [Field F] [DecidableEq (RatFunc F)]

--TODO: PR?
lemma RatFunc.inftyValuation.mem_valuationSubring_iff {f : RatFunc F} :
    f ∈ (inftyValuation F).valuationSubring ↔ f.intDegree ≤ 0 := by
  rw [Valuation.mem_valuationSubring_iff]
  by_cases hf : f = 0
  · simp_all
  · rw [inftyValuation_apply, inftyValuation_of_nonzero F hf, ← WithZero.exp_zero,
      WithZero.exp_le_exp]

/-
Note:

At the moment we are using the product formula to get this pretty much for free.
TODO also consider:

1. A direct proof using `finrank_eq_one_iff'`.
2. We could use the machinery we have with the center of a `ValuationSubring` in a Dedekind domain
   and get the degree from the isomorphic residue fields in Dedekind domain.
   The advantage is that this strategy also work for finding the degree of the
   other places of Fq(X).

-/

open Algebra Valuation in
lemma degree_inftyValuation_eq_one [Finite F]
    [∀ y : F⟮X⟯, Module.Finite ↥F[y] ↥(integralClosure (↥F[y]) F⟮X⟯)] :
    (Place.ofValuation F (inftyValuation F)).degree = 1 := by
  have hcr : IsCoeffRing F (inftyValuation F) F[X] := polynomial_isCoeffRing F
  have htr : Fact (Transcendental F (algebraMap F[X] F⟮X⟯ X)) :=
    ⟨(transcendental_algebraMap_iff (IsFractionRing.injective F[X] F⟮X⟯)).mpr
      (transcendental_X F)⟩
  have h := IsCoeffRing.log_normalized_mul_degree_eq_finrank_quotient
    (Fq := F) (v := inftyValuation F) (X : F[X])
  -- Maybe it would be worth it to specialize `Polynomial.quotientSpanXSubCAlgEquiv` to `x = 0`
  -- after all?
  rw [show Ideal.span {(X : F[X])} = Ideal.span {Polynomial.X - Polynomial.C 0} by simp,
    (Polynomial.quotientSpanXSubCAlgEquiv (0 : F)).toLinearEquiv.finrank_eq,
    Module.finrank_self] at h
  aesop

end RatFunc

variable (R Fq : Type u) (p k : ℕ) [CommRing R] [RingFrobData R p k]
  [CharP R p] [Fact (Nat.Prime p)] [Field Fq] [Finite Fq] [h_card : Fact (Nat.card Fq = p ^ k)]
  [Algebra Fq R] [Algebra Fq[X] R] [IsScalarTower Fq Fq[X] R] [DecidableEq (RatFunc Fq)]

-- TODO: could p, k be implicit in `DrinfeldModule`?

instance : IsCoeffRing Fq (inftyValuation Fq) Fq[X] := polynomial_isCoeffRing Fq

noncomputable abbrev x := SkewPolynomial.C (algebraMap Fq[X] R Polynomial.X)

noncomputable def carlitz [Nontrivial R] : DrinfeldModule Fq[X] R p k Fq (inftyValuation Fq) where
  toAlgHom := Polynomial.aeval (R := Fq) (A := SkewPolynomial R) (SkewPolynomial.X + (x R Fq))
  coeff_zero' := by
    ext p
    induction p using Polynomial.induction_on with
    | C =>
      simp_all [C_eq_algebraMap, ← IsScalarTower.algebraMap_apply]
    | add p q hp hq => simp [← hp, ← hq]
    | monomial n a h =>
        simp_all [pow_succ, ← mul_assoc]
  nontrivial  := by
    have hX : ¬ (aeval (SkewPolynomial.X + x R Fq)) (X : Fq[X]) =
        (SkewPolynomial.C ∘ (algebraMap Fq[X] R)) X := by
      simp [x, SkewPolynomial.X_ne_zero]
    rw [Ne, funext_iff]
    contrapose! hX
    aesop

@[simp]
theorem carlitz_apply [Nontrivial R] (f : Fq[X]) : (carlitz R Fq p k) f =
    Polynomial.aeval (R := Fq) (A := SkewPolynomial R) (SkewPolynomial.X + (x R Fq)) f :=
  rfl

open Algebra

lemma carlitz_natDegree [Nontrivial R] [NoZeroDivisors R] (f : Fq[X]) :
    (carlitz R Fq p k f).natDegree = f.natDegree := by
  simp

variable [∀ x : Fq⟮X⟯, Module.Finite ↥Fq[x] ↥(integralClosure (↥Fq[x]) Fq⟮X⟯)]

-- TODO: fix instance warning
lemma rank_carlitz_eq_one [DecidableEq (SkewPolynomial R)] [NoZeroDivisors R] [IsDomain R] :
    (carlitz R Fq p k).rank = 1 := by
  classical
  have h := (carlitz R Fq p k).deg_tau_valuation_eq_valuation_pow_rank
  -- `inftyValuation` is surjective, so it is its own normalization.
  have hnorm : (inftyValuation Fq).normalized = inftyValuation Fq :=
    Valuation.normalized_eq_self ⟨(algebraMap Fq[X] (RatFunc Fq) X)⁻¹, by simp⟩
  simp only [hnorm] at h
  have hne : (inftyValuation Fq).degree Fq ≠ 0 :=
    Nat.ne_zero_of_lt ((inftyValuation Fq).degree_pos Fq)
  have h' : ∀ (a : Fq[X]),(carlitz R Fq p k).deg_tau_valuation' a =
    (inftyValuation Fq) ((algebraMap Fq[X] (RatFunc Fq)) a) ^
      (1 * (inftyValuation Fq).degree Fq) := by
    intro f
    simp only [deg_tau_valuation', Valuation.coe_mk, MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk,
      one_mul]
    split_ifs with h0
    · have hf : f = 0 := by
        have h0' : (carlitz R Fq p k) 0 = 0 := by simp
        rw [← h0'] at h0
        exact (carlitz R Fq p k).injective h0
      simp [hf, zero_pow hne]
    · have hf : ((algebraMap Fq[X] Fq⟮X⟯) f) ≠ 0 := by
        apply RatFunc.algebraMap_ne_zero
        rintro rfl
        exact h0 (by simp)
      rw [← Place.degree_ofValuation, inftyValuation_apply, inftyValuation_of_nonzero Fq hf,
        degree_inftyValuation_eq_one, pow_one]
      congr
      simp only [intDegree_polynomial, Nat.cast_inj]
      exact carlitz_natDegree R Fq p k f
  specialize h' X
  have h1 : (inftyValuation Fq) ((algebraMap Fq[X] (RatFunc Fq)) X) ≠ 1 := by simp
  simpa only [h, pow_right_inj₀ (by simp) h1, mul_eq_mul_right_iff, hne, or_false] using h'

end DrinfeldModule
