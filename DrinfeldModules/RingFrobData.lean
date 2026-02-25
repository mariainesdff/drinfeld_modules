import Mathlib.FieldTheory.Finite.Basic
import DrinfeldModules.ForMathlib.Algebra.Group.Submonoid.Basic
import DrinfeldModules.ForMathlib.Algebra.SkewPolynomial.Degree.Units
import DrinfeldModules.ForMathlib.Algebra.SkewPolynomial.Degree.Support
import DrinfeldModules.ForMathlib.Algebra.SkewPolynomial.Eval.Defs
import DrinfeldModules.ForMathlib.RingTheory.Valuation.Discrete.Equiv
import Mathlib.RingTheory.Valuation.Extension

/-
TODO:
  - Split this between general (in SkewPolynomial) and more specific to Frob (in DrinfeldModule)
-/

universe u

noncomputable section

open Function Multiplicative Set Valuation WithZero

/-- An auxiliary class packing together a type `R` and two natural numbers `p` and `k`, which
allows a ring `R` to be endowed with a `MulSemiringAction` instance induced by the `k`th iterated
Frobenius map (see `RingFrobData.mulSemiringAction`). -/
class RingFrobData (R : Type*) (p k : outParam ℕ) where

namespace RingFrobData

variable (R : Type*) (p k : ℕ) [CommRing R] [RingFrobData R p k] [CharP R p] [Fact (Nat.Prime p)]
  (Fq : Type*) [Field Fq] [Fintype Fq] [h_card : Fact (Fintype.card Fq = p ^ k)] [Algebra Fq R]

/-- The `MulSemiringAction` of `Multiplicative ℕ` on `R` induced by the `k`th iterated
  Frobenius map. -/
@[nolint unusedArguments]
instance mulSemiringAction [RingFrobData R p k] :
    MulSemiringAction (Multiplicative ℕ) R :=
  MulSemiringAction.compHom _ (powersHom _ (iterateFrobenius R p k))

lemma smul_def {c : Multiplicative ℕ} {x : R} :
    c • x = (iterateFrobenius R p k)^[toAdd c] x := rfl

lemma smul_apply {c : Multiplicative ℕ} {x : R} :
    c • x = x ^ (p ^ k) ^ (toAdd c) := by
  rw [smul_def R p k, show ⇑(iterateFrobenius R p k) = fun x => x ^ p ^ k from rfl, pow_iterate]

instance [RingFrobData R p k] [IsReduced R] : InjectiveSMul (Multiplicative ℕ) R where
  eq_zero_of_smul_eq_zero {c} {x} h := by
    rwa [smul_def, ← iterate_map_zero (iterateFrobenius R p k) (toAdd c),
      (Function.Injective.iterate (iterateFrobenius_inj R p k) (toAdd c) ).eq_iff] at h

instance : SMulCommClass (Multiplicative ℕ) Fq R where
  smul_comm m a r := by
    simp_all only [Algebra.smul_def, smul_mul', smul_def]
    congr
    rw [← iterateFrobenius_mul_apply, iterateFrobenius_def, ← RingHom.map_pow]
    congr
    rw [pow_mul]
    convert FiniteField.pow_card_pow (Multiplicative.toAdd m) a
    simp [h_card.out]

end RingFrobData

section SkewPolynomial

-- TODO : move
@[simp]
theorem two_le_base {p k : ℕ} [Fact (Nat.Prime p)] [NeZero k] : 2 ≤ p ^ k := by
  refine (Nat.clog_le_iff_le_pow ?_).mp ?_
  · aesop (add unsafe [Nat.Prime.one_lt, Fact.elim])
  · rw [Nat.clog_eq_one (by rfl) (by aesop (add unsafe [Nat.Prime.two_le, Fact.elim]))]
    exact NeZero.one_le

-- TODO : move
theorem SkewPolynomial.induction {M : Type*} [Semiring M]
  {p : SkewPolynomial M → Prop} (f : SkewPolynomial M) (h0 : p 0)
  (ha : ∀ (n : ℕ) (b : M) (f : SkewPolynomial M), n ∉ f.support → b ≠ 0 → p f →
    p (SkewPolynomial.monomial n b + f)) : p f := by
  apply SkewMonoidAlgebra.induction <;> aesop

end SkewPolynomial

-- TODO : Generalize
variable {R : Type u} {p k : ℕ} [CommRing R]
/-
Note:
Here I chose the explicit map from `X` to `X^q^e`.

The alternative would be to endow `R[X]` with a `MulSemiringAction`. For example,
for frobenius, we can endow `R[X]` with the action that sends `φ : X ↦ X ^ q` and use
`SkewPolynomial.eval`.
This works but we need to remove `Polynomial.instMulSemiringAction` from the env. - which
is the action obtained from `MulSemiringAction R` and identity on `X`. -/

/--
Given `f : SkewPolynomial R` where `R` is a commutative ring endowed with `RingFrobData R p k`
we get a correspondance to linear Polynomials. -/
def SkewPolynomial.toPolynomialOfFrob [RingFrobData R p k] (f : SkewPolynomial R) : Polynomial R :=
  f.sum fun e a => (.C a) * ((.X : Polynomial R) ^ ((p ^ k) ^ e))

variable [RingFrobData R p k]

theorem SkewPolynomial.toPolynomialOfFrob_def (a : SkewPolynomial R) :
    toPolynomialOfFrob a =
      a.sum fun e c => (Polynomial.C c) * ((.X : Polynomial R) ^ ((p ^ k) ^ e)) := rfl

@[simp]
theorem SkewPolynomial.toPolynomialOfFrob_monomial (a : R) (n : ℕ) :
    toPolynomialOfFrob (monomial n a) = Polynomial.monomial ((p ^ k) ^ n) a := by
  simp_all [toPolynomialOfFrob, Polynomial.C_mul_X_pow_eq_monomial]

@[simp]
theorem SkewPolynomial.toPolynomialOfFrob_add (a b : SkewPolynomial R) :
    (a + b).toPolynomialOfFrob = toPolynomialOfFrob a + toPolynomialOfFrob b := by
  simp only [toPolynomialOfFrob_def]
  apply sum_add_index <;> simp [add_mul]

variable [Fact (Nat.Prime p)]

@[simp]
theorem SkewPolynomial.toPolynomialOfFrob_coeff [NeZero k] (a : SkewPolynomial R) (n : ℕ) :
    (toPolynomialOfFrob a).coeff ((p ^ k) ^ n) = a.coeff n := by
  induction a using SkewPolynomial.induction with
  | h0 => simp [SkewPolynomial.toPolynomialOfFrob]
  | ha m b f hm hb ih =>
    simp_all only [mem_support_iff, ne_eq, not_not, toPolynomialOfFrob_add,
      toPolynomialOfFrob_monomial, Polynomial.coeff_add, Polynomial.coeff_monomial, coeff_add,
      coeff_monomial, add_left_inj]
    have : 2 ≤ p ^ k := by simp
    split
    next h =>
      simp_all only [left_eq_ite_iff, imp_false, Decidable.not_not]
      simpa using Nat.pow_right_injective this h
    next h => aesop

@[simp]
theorem SkewPolynomial.toPolynomialOfFrob_coeff_one [NeZero k] (a : SkewPolynomial R) :
    (toPolynomialOfFrob a).coeff 1 = a.coeff 0 := by
  convert toPolynomialOfFrob_coeff a 0

theorem SkewPolynomial.toPolynomialOfFrob_coeff_ne_zero_iff [NeZero k] (a : SkewPolynomial R)
    (x : ℕ) : ¬(toPolynomialOfFrob a).coeff x = 0
    ↔ ∃ n, ¬ (a.coeff n = 0) ∧ x = (p ^ k) ^ n := by
  constructor
  · intro h
    contrapose! h
    simp_all only [toPolynomialOfFrob, sum_def, ne_eq, Polynomial.finset_sum_coeff,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_of_false ?_ a.coeff fun x => 0] <;> aesop
  · rintro ⟨_, ⟨_, rfl⟩⟩
    simp_all only [toPolynomialOfFrob_coeff, not_false_eq_true]

theorem SkewPolynomial.toPolynomialOfFrob_support_eq_map [NeZero k] (a : SkewPolynomial R) :
    (toPolynomialOfFrob a).support =
    a.support.map ⟨fun n ↦ (p ^ k) ^ n, Nat.pow_right_injective (by simp)⟩ := by
  ext x
  aesop (add norm toPolynomialOfFrob_coeff_ne_zero_iff)

@[simp]
theorem SkewPolynomial.toPolynomialOfFrob_zero [NeZero k] (a : SkewPolynomial R) :
    toPolynomialOfFrob a = 0 ↔ a = 0 := by
  rw [← Polynomial.support_eq_empty]
  aesop (add norm toPolynomialOfFrob_support_eq_map)

theorem SkewPolynomial.toPolynomialOfFrob_degree [NeZero k] (a : SkewPolynomial R) (h0 : a ≠ 0) :
    (toPolynomialOfFrob a).natDegree = (p ^ k) ^ a.natDegree := by
  convert congr(Finset.max' $(toPolynomialOfFrob_support_eq_map a) ?_)
  · rw [← Polynomial.natDegree_eq_support_max' (by simpa)]
  · simp [Finset.map_eq_image, Finset.max'_image (pow_right_monotone (NeZero.one_le)),
      natDegree_eq_support_max' h0]
  · simp [Polynomial.support_nonempty, h0]
  · simp [nonempty_support_iff, h0]

theorem SkewPolynomial.toPolynomialOfFrob_derivative [CharP R p] [NeZero k] (a : SkewPolynomial R) :
    (toPolynomialOfFrob a).derivative = Polynomial.C (a.coeff 0) := by
  simp only [Polynomial.derivative, map_mul, map_natCast, Polynomial.sum_def, LinearMap.coe_mk,
    AddHom.coe_mk]
  rw [Finset.sum_eq_single 1]
  · simp
  · aesop (add norm toPolynomialOfFrob_support_eq_map)
  · aesop

lemma SkewPolynomial.eval_eq_toPolynomialOfFrob [CharP R p] (b : SkewPolynomial R) (x : R) :
    eval x b = (toPolynomialOfFrob b).eval x := by
  simp only [sum_def, eval, eval₂, toPolynomialOfFrob, Polynomial.eval_finset_sum, RingHom.id_apply,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  congr; ext n; congr
  rw [φ_iterate_apply n x, RingFrobData.smul_apply, show toAdd (ofAdd n) = n from rfl]

lemma SkewPolynomial.eval₂_eq_toPolynomialOfFrob (S : Type*) [CommRing S] [Algebra R S] [CharP S p]
    [RingFrobData S p k] [Nontrivial R] [IsReduced R] [IsLeftCancelMulZero S]
    [FaithfulSMul R S] (b : SkewPolynomial R) (x : S) : eval₂ (algebraMap R S) x b =
    (SkewPolynomial.toPolynomialOfFrob b).eval₂ (algebraMap R S) x := by
  simp only [eval₂, sum_def, toPolynomialOfFrob, Polynomial.eval₂_finset_sum, Polynomial.eval₂_mul,
    Polynomial.eval₂_C, Polynomial.eval₂_X_pow]
  congr; ext n
  rw [φ_iterate_apply n x, RingFrobData.smul_apply, show toAdd (ofAdd n) = n from rfl]
