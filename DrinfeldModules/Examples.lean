import DrinfeldModules.CoeffRing.Pole
import DrinfeldModules.ForMathlib.Algebra.SkewPolynomial.AlgebraMap
import DrinfeldModules.Rank

namespace DrinfeldModule

universe u

open Polynomial RatFunc

section RatFunc

variable {F : Type*} [Field F] [DecidableEq (RatFunc F)]

lemma RatFunc.inftyValuation.valuationSubring :
   (inftyValuation F).valuationSubring = (algebraMap F[X] (RatFunc F)) '' Set.univ := sorry

lemma RatFunc.inftyValuation.mem_valuationSubring_iff {f : RatFunc F} :
  f ∈ (inftyValuation F).valuationSubring ↔ ∃ (P : F[X]), algebraMap F[X] (RatFunc F) P = f := sorry

lemma degree_inftyValuation_eq_one :
    (Place.ofValuation F (inftyValuation F)).degree = 1 := by
  simp only [Place.degree]
  rw [finrank_eq_one_iff']
  refine ⟨1, one_ne_zero, ?_⟩
  rintro ⟨x, hx⟩
  obtain ⟨P, hP⟩ := RatFunc.inftyValuation.mem_valuationSubring_iff.mp hx
  use P.constantCoeff
  simp only [constantCoeff_apply, Algebra.smul_def, mul_one, ← hP]

  sorry


end RatFunc


variable (R Fq : Type u) (p k : ℕ) [CommRing R] [RingFrobData R p k]
  [CharP R p] [Fact (Nat.Prime p)] [Field Fq] [Finite Fq] [h_card : Fact (Nat.card Fq = p ^ k)]
  [Algebra Fq R] [Algebra Fq[X] R] [IsScalarTower Fq Fq[X] R] [DecidableEq (RatFunc Fq)]
  --[SMulCommClass (Multiplicative ℕ) Fq[X] R]

-- TODO: replace `Fintype` by `Finite` wherever possible in the project.
-- TODO: could p, k be implicit in `DrinfeldModule`?

set_option linter.unusedFintypeInType false in
instance : IsCoeffRing Fq (inftyValuation Fq) Fq[X] := polynomial_isCoeffRing Fq

noncomputable abbrev x := SkewPolynomial.C (algebraMap Fq[X] R Polynomial.X)

@[simps!]
noncomputable def carlitz [Nontrivial R] : DrinfeldModule Fq[X] R p k Fq (inftyValuation Fq) :=
  { Polynomial.aeval (R := Fq) (A := SkewPolynomial R) (SkewPolynomial.X + (x R Fq)) with
    coeff_zero' := by
      ext p
      induction p using Polynomial.induction_on with
      | C =>
        simp only [AlgHom.toRingHom_eq_coe, RingHom.toMonoidHom_eq_coe,
          AlgHom.toRingHom_toMonoidHom, OneHom.toFun_eq_coe, MonoidHom.toOneHom_coe,
          MonoidHom.coe_coe, Function.comp_apply, aeval_C, SkewMonoidAlgebra.coe_algebraMap]
        simp [SkewPolynomial.coeff, SkewMonoidAlgebra.coeff_single, C_eq_algebraMap,
          IsScalarTower.algebraMap_apply Fq Fq[X] R]
      | add p q hp hq => simp [← hp, ← hq]
      | monomial n a h =>
        simp only [AlgHom.toRingHom_eq_coe, RingHom.toMonoidHom_eq_coe,
          AlgHom.toRingHom_toMonoidHom, OneHom.toFun_eq_coe, MonoidHom.toOneHom_coe,
          MonoidHom.coe_coe, Function.comp_apply, map_mul, aeval_C,
          SkewMonoidAlgebra.coe_algebraMap, map_pow, aeval_X, SkewPolynomial.mul_coeff_zero,
          pow_add, pow_one, SkewPolynomial.coeff_add, SkewPolynomial.coeff_X_zero, zero_add,
          ← mul_assoc] at h ⊢
        rw [h]
        simp [x]
    nontrivial  := by
      simp only [AlgHom.toRingHom_eq_coe, RingHom.toMonoidHom_eq_coe, AlgHom.toRingHom_toMonoidHom,
        OneHom.toFun_eq_coe, MonoidHom.toOneHom_coe, MonoidHom.coe_coe, AddMonoidHom.coe_comp,
        AddMonoidHom.coe_coe, ne_eq]
      intro h
      have hX : ¬ (aeval (SkewPolynomial.X + x R Fq)) (X : Fq[X]) =
          (⇑SkewPolynomial.C ∘ ⇑(algebraMap Fq[X] R)) X := by
        simp [x, SkewPolynomial.X_ne_zero]
      rw [h] at hX
      simp at hX }

instance : (inftyValuation Fq).ExistsPole ↥(coeffRing Fq (inftyValuation Fq)) := sorry


open Algebra

instance (x : Fq⟮X⟯) : Algebra (FractionRing ↥Fq[x]) Fq⟮X⟯ := sorry
instance (x : Fq⟮X⟯) : IsScalarTower (↥Fq[x]) (FractionRing ↥Fq[x]) Fq⟮X⟯ := sorry
instance (x : Fq⟮X⟯) : FiniteDimensional (FractionRing ↥Fq[x]) Fq⟮X⟯ := sorry


instance (x : Fq⟮X⟯) : Module.Finite ↥Fq[x] ↥(integralClosure (↥Fq[x]) Fq⟮X⟯) := by
  sorry
  -- exact IsIntegralClosure.finite (↥Fq[x]) (FractionRing ↥Fq[x]) Fq⟮X⟯ (integralClosure (↥Fq[x]) Fq⟮X⟯)

-- instance : Algebra.IsSeparable (↥(fieldAdjoinPole Fq (inftyValuation Fq))) (RatFunc Fq) := by
--   let halg : Algebra Fq[X] (fieldAdjoinPole Fq (inftyValuation Fq)) := sorry
--   have htow : IsScalarTower Fq[X] ((fieldAdjoinPole Fq (inftyValuation Fq))) Fq⟮X⟯ := sorry
--   have hsep : Algebra.IsSeparable Fq[X] Fq⟮X⟯ := sorry
--   refine @Algebra.isSeparable_tower_top_of_isSeparable Fq[X]
--     (↥(fieldAdjoinPole Fq (inftyValuation Fq))) _ Fq⟮X⟯ _ _ halg _ _ ?_ hsep
--   sorry

lemma carlitz_natDegree [Nontrivial R] [NoZeroDivisors R] (f : Fq[X]) :
    ((carlitz R Fq p k) f).natDegree = f.natDegree := by
  simp only [carlitz_toFun, eval₂, SkewPolynomial.algebraMap_apply]
  -- conv_rhs => rw [← Polynomial.sum_monomial_eq f]

  sorry

-- lemma carlitz_natDegree' [NoZeroDivisors R] (f : Fq[X]) :
--     ((carlitz R Fq p k) f).natDegree = f.natDegree := by
--   induction f using Polynomial.induction_on with
--   | C a => simp
--   | add a b ha hb =>
--     simp? [carlitz_toFun] at ha hb ⊢
--     sorry
--   | monomial n a h =>
--     simp only [carlitz_toFun, eval₂_mul', eval₂_C, SkewPolynomial.algebraMap_apply, eval₂_X_pow,
--       pow_add, pow_one, ← mul_assoc, eval₂_mul_X] at h ⊢
--     by_cases ha : a = 0
--     · simp [ha]
--     rw [natDegree_mul, SkewPolynomial.natDegree_mul]
--     · simp only [natDegree_X, h]
--       sorry
--     · apply mul_ne_zero
--       --apply SkewPolynomial.C_ne_zero missing?
--       · sorry
--       sorry
--     · sorry
--     · apply mul_ne_zero (C_ne_zero.mpr ha) (pow_ne_zero n X_ne_zero)

--     · exact X_ne_zero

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
    · have hf : ((algebraMap Fq[X] Fq⟮X⟯) f) ≠ 0 := sorry
      rw [← Place.degree_ofValuation, inftyValuation_apply, inftyValuation_of_nonzero Fq hf, degree_inftyValuation_eq_one,
        pow_one]
      congr
      simp only [intDegree_polynomial, Nat.cast_inj]
      sorry
  specialize h' X
  have h1 : (inftyValuation Fq) ((algebraMap Fq[X] (RatFunc Fq)) X) ≠ 1 := by simp
  simpa only [h, pow_right_inj₀ (by simp) h1, mul_eq_mul_right_iff, hne, or_false] using h'

end DrinfeldModule
