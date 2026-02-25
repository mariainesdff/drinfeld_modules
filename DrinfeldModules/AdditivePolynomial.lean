import DrinfeldModules.RingFrobData

universe u

noncomputable section

open Function Multiplicative Set Valuation WithZero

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
