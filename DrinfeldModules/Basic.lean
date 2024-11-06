import Mathlib.Algebra.CharP.ExpChar
import Mathlib.NumberTheory.FunctionField
import Mathlib.FieldTheory.Finite.Basic
import DrinfeldModules.ForMathlib.Algebra.SkewPolynomial.Basic
import DrinfeldModules.FromMathlib.DiscreteValuation
import DrinfeldModules.ForMathlib.NumberTheory.FunctionField.Ostrowski

set_option autoImplicit false -- DO NOT DELETE BEFORE PRing

noncomputable section

section MulSemiringAction

open Multiplicative

--#find_home! RingHom.toMulSemiringAction

end MulSemiringAction

open Multiplicative Set Valuation

section CoeffRing

variable (Fq : Type) [Field Fq] [Fintype Fq] (F : Type) [Field F] [Algebra (RatFunc Fq) F]
  [FunctionField Fq F] (v : Valuation F ℤₘ₀)

def coeffRing [IsDiscrete v] : Subring F where
  carrier   := {x : F | ∀ (w : Valuation F ℤₘ₀) (_ : w.IsDiscrete) (_ : w ≠ v), w x ≤ 1}
  mul_mem'  := fun hx hy ↦ by
    simp only [ne_eq, mem_setOf_eq, _root_.map_mul] at hx hy ⊢
    exact fun w hwdis hwv ↦ mul_le_one₀ (hx w hwdis hwv) (WithZero.zero_le _) (hy w hwdis hwv)
  one_mem'  := by simp only [ne_eq, mem_setOf_eq, _root_.map_one, le_refl, implies_true]
  add_mem'  := fun ha hb w hw hwv ↦ le_trans (map_add w _ _) (max_le (ha w hw hwv) (hb w hw hwv))
  zero_mem' := by simp only [ne_eq, mem_setOf_eq, _root_.map_zero, zero_le', implies_true]
  neg_mem'  := by simp only [ne_eq, mem_setOf_eq, Valuation.map_neg, imp_self, implies_true]

-- Q : Is this the right universal property?
class IsCoeffRing [IsDiscrete v] (A : Type*) [CommRing A] [Algebra A F] : Prop where
  /- Regularity condition. -/
  reg : ∀ (x : A) (w : Valuation F ℤₘ₀) (_ : w.IsDiscrete) (_ : w ≠ v), w (algebraMap A F x) ≤ 1
  /- Universal condition. -/
  univ : ∀ (B : Type*) [CommRing B] [Algebra B F],
    (∀ (x : B) (w : Valuation F ℤₘ₀) (_ : w.IsDiscrete) (_ : w ≠ v), w (algebraMap B F x) ≤ 1) →
    ∃ (f : B →+* A), algebraMap B F = (algebraMap A F).comp f

lemma coeffRing_isCoeffRing [IsDiscrete v] : IsCoeffRing F v (coeffRing F v) where
  reg  := by
    rintro ⟨x, hx⟩ w hw hwv
    simp only [coeffRing, ne_eq, ← Subring.mem_carrier, mem_setOf_eq] at hx
    exact hx w hw hwv
  univ := fun B _ _ hB ↦ by
    use RingHom.codRestrict (algebraMap B F) (coeffRing F v) hB; rfl

instance [DecidableEq (RatFunc Fq)] : IsDiscrete (FunctionField.inftyValuation Fq) where
/- TODO : Can we optimize this?-/
  surj := by
    rw [Function.Surjective]
    rintro (- | m)
    · use 0
      simp only [FunctionField.inftyValuation_apply, FunctionField.inftyValuationDef,
      ↓reduceIte]
      rfl
    use (RatFunc.X^(toAdd m : ℤ) : RatFunc Fq)
    rw [FunctionField.inftyValuation_apply, FunctionField.inftyValuation.X_pow Fq (toAdd m)]
    rfl

open Polynomial

lemma polynomialRing_isCoeffRing [DecidableEq (RatFunc Fq)] :
  IsCoeffRing (RatFunc Fq) (FunctionField.inftyValuation Fq) (Polynomial Fq) where
  reg  := fun p w hw hwv ↦ by
    obtain ⟨u, hu⟩  := OstrowskiFqT_regular hwv
    rw [hu]
    exact IsDedekindDomain.HeightOneSpectrum.valuation_le_one u p
  univ := fun B _ _ hB ↦ by
     --TODO: extract as lemmas (again, need Ostrowski)
    have hdenom : ∀ (x : B), (algebraMap B (RatFunc Fq) x).denom = 1 := by
        --intro x
        revert hB
        contrapose!
        rintro ⟨b, hb⟩
        have hb' : ¬ IsUnit (((algebraMap B (RatFunc Fq)) b).denom) := sorry
        have hb0 : ((algebraMap B (RatFunc Fq)) b).denom ≠ 0 :=
          RatFunc.denom_ne_zero ((algebraMap B (RatFunc Fq)) b)
        use b
        obtain ⟨p, hpi, hpdvd⟩ := WfDvdMonoid.exists_irreducible_factor hb' hb0
        -- TODO: extract as definition (ideally in a general Dedekind domain)
        set mp : IsDedekindDomain.HeightOneSpectrum Fq[X] := {
          asIdeal := Ideal.span {p}
          isPrime := sorry
          ne_bot  := sorry
        }
        use mp.valuation
        refine ⟨?_, ?_, ?_⟩
        · sorry -- This is done in local fields, I am pretty sure
        · sorry -- TODO: add in Ostrowski
        · rw [← RatFunc.num_div_denom ((algebraMap B (RatFunc Fq)) b), Valuation.map_div]
          -- span_singleton_dvd_span_singleton_iff_dvd
          -- IsDedekindDomain.HeightOneSpectrum.valuation_lt_one_iff_dvd
          -- IsDedekindDomain.HeightOneSpectrum.valuation_le_one
          sorry
    have hnum : ∀ (x : B), (algebraMap B (RatFunc Fq) x).num = (algebraMap B (RatFunc Fq) x) := by
      intro x
      conv_rhs => rw [← RatFunc.num_div_denom (algebraMap B (RatFunc Fq) x)]
      simp only [hdenom, _root_.map_one, div_one]
      rfl
    have hmul : ∀ (x y : B), (algebraMap B (RatFunc Fq) (x * y)).num =
        (algebraMap B (RatFunc Fq) x).num * (algebraMap B (RatFunc Fq) y).num := by
          sorry
    have hadd : ∀ (x y : B), (algebraMap B (RatFunc Fq) (x + y)).num =
        (algebraMap B (RatFunc Fq) x).num + (algebraMap B (RatFunc Fq) y).num := sorry
    set f : B →+* Polynomial Fq := {
      toFun     := fun x ↦ (algebraMap B (RatFunc Fq) x).num
      map_one'  := by simp only [_root_.map_one, RatFunc.num_one]
      map_mul'  := fun x y ↦ by simp only [hmul]
      map_zero' := by simp only [_root_.map_zero, RatFunc.num_zero]
      map_add'  := fun x y ↦ by simp only [hadd]
    } with hf
    use f
    ext x
    simp only [hf, RingHom.coe_comp, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
      Function.comp_apply]
    have : (algebraMap (Polynomial Fq) (RatFunc Fq)) ((algebraMap B (RatFunc Fq)) x).num =
        ((algebraMap B (RatFunc Fq)) x).num := rfl
    rw [this, hnum] -- TODO: golf

end CoeffRing

section SkewPolynomial

open Multiplicative Valuation

class RingFrobData (R : Type*) (p k : outParam ℕ) where

-- The fact that `Fq` and `F` live in `Type` is forced by Mathlib
variable (R : Type*) (p k : ℕ) [CommRing R] [RingFrobData R p k] [CharP R p] [Fact (Nat.Prime p)]
  (Fq : Type) [Field Fq] [Fintype Fq] [h_card : Fact (Fintype.card Fq = p^k)]
  (F : Type) [Field F] [Algebra (RatFunc Fq) F] [FunctionField Fq F]
  (v : Valuation F ℤₘ₀) [IsDiscrete v] /- (hv : ∃ r : F, v r ≠ 0 ∧ v r ≠ 1) -/
  [Algebra Fq R]

-- Q: it might be worth it to define a qth power Frobenius. TODO: discuss with authors.

instance iterateFrobenius.MulSemiringAction [RingFrobData R p k] :
    MulSemiringAction (Multiplicative ℕ) R :=
  MulSemiringAction.compHom _ (powersHom _ (iterateFrobenius R p k))

lemma iterateFrobenius_smul_def (m : Multiplicative ℕ) (b : R) :
    m • b = (iterateFrobenius R p k)^[toAdd m] b := rfl

instance : SMulCommClass (Multiplicative ℕ) Fq R where
  smul_comm m a r := by
    simp_all only [Algebra.smul_def, smul_mul', iterateFrobenius_smul_def, RingHom.coe_mk]
    congr
    rw [← iterateFrobenius_mul_apply, iterateFrobenius_def, ← RingHom.map_pow]
    congr
    rw [pow_mul]
    convert FiniteField.pow_card_pow (Multiplicative.toAdd m) a
    simp [h_card.out]

instance : Semiring (SkewPolynomial R) := SkewPolynomial.semiring

instance : Ring (SkewPolynomial R) := SkewPolynomial.ring

instance : Algebra Fq (SkewPolynomial R) := SkewPolynomial.algebra

end SkewPolynomial

section DrinfeldModule

open SkewPolynomial

variable (R : Type*) (p k : ℕ) [CommRing R] [RingFrobData R p k] [CharP R p] [Fact (Nat.Prime p)]
  (Fq : Type) [Field Fq] [Fintype Fq] [h_card : Fact (Fintype.card Fq = p^k)]
  (F : Type) [Field F] [Algebra (RatFunc Fq) F] [FunctionField Fq F]
  (v : Valuation F ℤₘ₀) [IsDiscrete v] [Algebra Fq R]

/- structure DrinfeldModule (γ : (coeffRing F v) →+* R) extends
    (coeffRing F v) →+* (SkewPolynomial R) where
  derivative := (coeff · 0).comp toFun = γ
  nontrivial := toFun ≠ C.comp γ -/

structure DrinfeldModule {A : Type*} [CommRing A] [Algebra A F] [IsCoeffRing F v A]
    (γ : A →+* R) extends A →+* (SkewPolynomial R) where
  derivative := (coeff · 0).comp toFun = γ
  nontrivial := toFun ≠ C.comp γ

end DrinfeldModule
