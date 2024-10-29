import DrinfeldModules.FromMathlib.DiscreteValuation
import Mathlib.NumberTheory.FunctionField
import Mathlib.RingTheory.Valuation.RankOne

/-
TODO: General clean up
TODO: Think about names
TODO: Add obvious corollaries

Note : Coercions in this file are a little bit annoying.
In my understanding, this is due to the fact that many theorems are written in terms
of coercions and other in term of algebraMap, which are equal but we need to rw.
There are also two fighting coercions instances: `RatFunc.coePolynomial` and `Algebra.cast`
-/

noncomputable section

section foo

variable {R : Type*} [CommRing R] [IsDedekindDomain R]

open UniqueFactorizationMonoid

-- NOTE: generalized in PR #18388 (use without `'` once it gets merged).
theorem count_associates_factors_eq' [DecidableEq (Ideal R)] [DecidableEq <| Associates (Ideal R)]
    [∀ (p : Associates <| Ideal R), Decidable (Irreducible p)]
    (I J : Ideal R) (hI : I ≠ 0) (hJ : J.IsPrime) (hJ₀ : J ≠ ⊥) :
    (Associates.mk J).count (Associates.mk I).factors = Multiset.count J (normalizedFactors I) := by
  replace hI : Associates.mk I ≠ 0 := Associates.mk_ne_zero.mpr hI
  have hJ' : Irreducible (Associates.mk J) := by
    simpa only [Associates.irreducible_mk] using (Ideal.prime_of_isPrime hJ₀ hJ).irreducible
  apply (Ideal.count_normalizedFactors_eq (p := J) (x := I) _ _).symm
  all_goals
    rw [← Ideal.dvd_iff_le, ← Associates.mk_dvd_mk, Associates.mk_pow]
    simp only [Associates.dvd_eq_le]
    rw [Associates.prime_pow_dvd_iff_le hI hJ']
  linarith

end foo

section valuation
open Finset Valuation

variable {R Γ₀ ι : Type*} [Ring R] [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation R Γ₀)
  {s : Finset ι} {f : ι → R} {j : ι}

-- I think this one is not needed
theorem Valuation.map_add_sum_eq_of_lt (h0 : v (f j) ≠ 0) (hf : ∀ i ∈ s, v (f i) < v (f j)) :
    v ((f j) + ∑ i ∈ s, f i) = v (f j) :=
  map_add_eq_of_lt_left _ (map_sum_lt v h0 hf)
  /- sum_induction _ (fun r ↦ (v r) < v (f j) → v ((f j) + r) = v (f j))
    (fun _ _ _ _ h ↦ map_add_eq_of_lt_left _ h)
    (by simp)
    (fun _ _ h ↦ map_add_eq_of_lt_left _ h)
    (map_sum_lt _ h0 hf) -/

theorem Valuation.map_sum_eq_of_lt [DecidableEq ι] (hj : j ∈ s) (h0 : v (f j) ≠ 0)
    (hf : ∀ i ∈ s \ {j}, v (f i) < v (f j)) : v (∑ i ∈ s, f i) = v (f j) := by
  rw [sum_eq_add_sum_diff_singleton hj]
  exact map_add_eq_of_lt_left _ (map_sum_lt v h0 hf)

end valuation

section DedekindDomain

open Ideal Associates

variable [CommRing R] [IsDedekindDomain R] [DecidableEq (Associates (Ideal R))]
  [(p : Associates (Ideal R)) → Decidable (Irreducible p)]

open UniqueFactorizationMonoid

/- Can `hx` be `Irreducible`? I think we need `Prime x`. -/
/--
Variant of `UniqueFactorizationMonoid.count_normalizedFactors_eq` for associated Ideals.

Which version should we keep?
-/
theorem Ideal.count_associates_eq {a x : R} (hx : Prime x) {n : ℕ} (hle : x ^ n ∣ a)
    (hlt : ¬x ^ (n + 1) ∣ a) :
    (Associates.mk (span {x})).count (Associates.mk (span {a})).factors = n := by
  have hx0 : x ≠ 0 := Prime.ne_zero hx
  classical
  rw [count_associates_factors_eq', UniqueFactorizationMonoid.count_normalizedFactors_eq]
  · exact (prime_span_singleton_iff.mpr hx).irreducible
  · exact normalize_eq _
  · simp only [span_singleton_pow, dvd_span_singleton, mem_span_singleton, hle]
  · simp only [span_singleton_pow, dvd_span_singleton, mem_span_singleton, hlt, not_false_eq_true]
  · simp only [Submodule.zero_eq_bot, ne_eq, span_singleton_eq_bot]
    intro ha
    simp only [ha, dvd_zero, not_true_eq_false] at hlt
  · exact (span_singleton_prime hx0).mpr hx
  · simp only [ne_eq, span_singleton_eq_bot]; exact hx0

theorem Ideal.count_associates_eq' {a a₀ x : R} {n : ℕ} (ha₀ : a₀ ≠ 0) (hx : Prime x) (ha : ¬x ∣ a)
    (heq : a₀ = x ^ n * a) :
    (Associates.mk (span {x})).count (Associates.mk (span {a₀})).factors = n := by
  have hx0 : x ≠ 0 := Prime.ne_zero hx
  classical
  rw [count_associates_factors_eq', UniqueFactorizationMonoid.count_normalizedFactors_eq]
  · exact (prime_span_singleton_iff.mpr hx).irreducible
  · exact normalize_eq _
  · simp only [span_singleton_pow, heq, dvd_span_singleton]
    exact Ideal.mul_mem_right _ _ (mem_span_singleton_self (x ^ n))
  · simp only [span_singleton_pow, heq, dvd_span_singleton, mem_span_singleton]
    rw [pow_add, pow_one, mul_dvd_mul_iff_left (pow_ne_zero n hx0)]
    exact ha
  · simp only [Submodule.zero_eq_bot, ne_eq, span_singleton_eq_bot, ha₀, not_false_eq_true]
  · exact (span_singleton_prime hx0).mpr hx
  · simp only [ne_eq, span_singleton_eq_bot]; exact hx0
  /- replace h : Associates.mk (span {a₀}) ≠ 0 := by
    rw [mk_ne_zero]; simp [h]
  rw [eq_comm, le_antisymm_iff]
  contrapose! ha
  rw [← prime_pow_dvd_iff_le h] at ha
  · have : a₀ ∈ span {x^n} := by rw [mem_span_singleton]; aesop
    have : Associates.mk (Submodule.span R {x}) ^ n ≤ Associates.mk (Ideal.span {a₀}) := by
      simpa [le_singleton_iff, span_singleton_pow] using this
    specialize ha this
    replace ha : n + 1 ≤ (Associates.mk (span {x})).count (Associates.mk (span {a₀})).factors := ha
    rw [← prime_pow_dvd_iff_le h, le_singleton_iff, span_singleton_pow, mem_span_singleton] at ha
    · obtain ⟨q, rfl⟩ := ha
      use q
      simp only [pow_succ, mul_assoc (x ^ n) x q, eq_comm] at heq
      apply IsLeftCancelMulZero.mul_left_cancel_of_ne_zero _ heq
      simp only [ne_eq, pow_eq_zero_iff', Prime.ne_zero hx, false_and, not_false_eq_true]
    · simp only [irreducible_iff_prime, prime_mk, prime_span_singleton_iff, hx]
  · simp only [irreducible_iff_prime, prime_mk, prime_span_singleton_iff, hx]  -/

end DedekindDomain

open Multiplicative Set

variable {F : Type*} [Field F] {v : Valuation (RatFunc F) ℤₘ₀}

section polynomial

open Polynomial Valuation

section infinity

-- I would combine these two theorems (see below).

/- theorem valuation_case_gt_1_eq_leading (hpos : 1 < v RatFunc.X) (p : Polynomial F) (hp : p ≠ 0)
    (h : ∀ a : F, a ≠ 0 → v (algebraMap F (RatFunc F) a) = 1) :
    v ((algebraMap _ _) p) = v ((algebraMap _ _) (monomial (p.natDegree) (p.leadingCoeff))) := by
  nth_rw 1 [Polynomial.as_sum_range p, map_sum]
  apply map_sum_eq_of_lt _ (by simp) (by simp [hp])
  intro i hi
  simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_singleton] at hi
  replace hi : i < p.natDegree := by rw [Nat.lt_succ] at hi; exact Nat.lt_iff_le_and_ne.mpr hi
  simp_all only [ne_eq, RatFunc.algebraMap_eq_C, ← C_mul_X_pow_eq_monomial, _root_.map_mul,
    RatFunc.algebraMap_C, _root_.map_pow, RatFunc.algebraMap_X, coeff_natDegree,
    leadingCoeff_eq_zero, not_false_eq_true, one_mul, gt_iff_lt]
  by_cases h0 : (p.coeff i) = 0
  · simp only [h0, _root_.map_zero, zero_mul, one_mul];
    exact pow_pos (lt_trans zero_lt_one hpos) p.natDegree
  simp only [h _ h0, one_mul, pow_lt_pow_right₀ hpos hi]

theorem Polynomial.valuation_case_gt_1_eq_X_pow (hpos : 1 < v RatFunc.X) (p : Polynomial F) (hp : p ≠ 0)
    (h : ∀ a : F, a ≠ 0 → v (algebraMap F (RatFunc F) a) = 1) :
    v ((algebraMap _ _) p) = v RatFunc.X ^ p.natDegree := by
  simp_all [valuation_case_gt_1_eq_leading hpos _ hp h, ← C_mul_X_pow_eq_monomial] -/

-- This works for any valuation trivial on `F`.
lemma Polynomial.valuation_monomial_eq_valuation_X_pow
    (hv : ∀ a : F, a ≠ 0 → v (algebraMap F (RatFunc F) a) = 1) (n : ℕ) {a : F} (ha : a ≠ 0) :
    v ((algebraMap _ _) (monomial n a)) = (v (RatFunc.X)) ^ n := by
  have h : algebraMap F[X] (RatFunc F) (C a) = algebraMap F (RatFunc F) a := rfl
  simp only [← C_mul_X_pow_eq_monomial, _root_.map_mul,  _root_.map_pow,
    RatFunc.algebraMap_X, h, hv a ha, one_mul]

theorem Polynomial.valuation_eq_valuation_X_pow_natDegree (hpos : 1 < v RatFunc.X)
    (h : ∀ a : F, a ≠ 0 → v (algebraMap F (RatFunc F) a) = 1) {p : Polynomial F} (hp : p ≠ 0) :
    v ((algebraMap _ _) p) = v RatFunc.X ^ p.natDegree := by
  rw [← Polynomial.valuation_monomial_eq_valuation_X_pow h _ (leadingCoeff_ne_zero.mpr hp)]
  nth_rw 1 [Polynomial.as_sum_range p, map_sum]
  apply map_sum_eq_of_lt _ (by simp) (by simp [hp])
  intro i hi
  simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_singleton, Nat.lt_add_one_iff,
    ← lt_iff_le_and_ne] at hi
  simp_all only [ne_eq, RatFunc.algebraMap_eq_C, ← C_mul_X_pow_eq_monomial, _root_.map_mul,
    RatFunc.algebraMap_C, _root_.map_pow, RatFunc.algebraMap_X, coeff_natDegree,
    leadingCoeff_eq_zero, not_false_eq_true, one_mul, gt_iff_lt]
  by_cases h0 : (p.coeff i) = 0
  · simp only [h0, _root_.map_zero, zero_mul, one_mul];
    exact pow_pos (lt_trans zero_lt_one hpos) p.natDegree
  simp only [h _ h0, one_mul, pow_lt_pow_right₀ hpos hi]

end infinity

section prime

theorem Polynomial.valuation_le_one_of_valuation_X_le_one
    (h : ∀ a : F, a ≠ 0 → v (algebraMap F (RatFunc F) a) = 1) (h1 : v RatFunc.X ≤ 1) (p : F[X]) :
    v ((algebraMap F[X] (RatFunc F)) p) ≤ 1 := by
  rw [as_sum_range p, map_sum]
  apply Valuation.map_sum_le v
  intro i _
  by_cases h0 : (p.coeff i) = 0
  · simp only [h0, _root_.map_zero, zero_le']
  · simp only [Polynomial.valuation_monomial_eq_valuation_X_pow h _ h0, pow_le_one' h1]
    --simp_all [← C_mul_X_pow_eq_monomial, pow_le_one' h1 _]

theorem regular_nontrivial_nonempty (hnt : ∃ f : (RatFunc F), v f ≠ 0 ∧ v f ≠ 1)
    (h : ∀ a : F, a ≠ 0 → v (algebraMap F (RatFunc F) a) = 1) (hle : v RatFunc.X ≤ 1) :
    {p : F[X] | v p < 1 ∧ p ≠ 0}.Nonempty := by
  obtain ⟨w , h0, h1⟩ := hnt
  rw [Valuation.ne_zero_iff] at h0
  cases' w using RatFunc.induction_on' with p q
  simp [RatFunc.mk_eq_div, map_div₀] at *
  have hor : v p ≠ 1 ∨ v q ≠ 1 := by
    rw [div_eq_one_iff_eq] at h1
    · by_contra!
      simp [RatFunc.coePolynomial] at this
      rw [this.1, this.2] at h1
      contradiction
    simp_all only [not_false_eq_true, ne_eq, _root_.map_eq_zero,
      NoZeroSMulDivisors.algebraMap_eq_zero_iff]
  suffices ∀ r : F[X], v (↑r) ≠ 1 → r ≠ 0 → {p : F[X] | v ↑p < 1 ∧ ¬p = 0}.Nonempty by
    apply Or.elim hor (fun hp ↦ this p hp h0.1) (fun hq ↦ this q hq h0.2)
  intro r hr hr0
  simp_rw [lt_iff_le_and_ne]
  exact ⟨r, ⟨Polynomial.valuation_le_one_of_valuation_X_le_one h hle r, hr⟩, hr0⟩


/- TODO: optimize proof. -/
theorem Polynomial.irreducible_min_of_lt (hne : {p : F[X] | v p < 1 ∧ p ≠ 0}.Nonempty)
    (hpos : v RatFunc.X ≤ 1) (h : ∀ a : F, a ≠ 0 → v (algebraMap F (RatFunc F) a) = 1) :
    Irreducible (WellFounded.min degree_lt_wf {p : F[X] | v p < 1 ∧ p ≠ 0} hne) := by
  let π := (WellFounded.min degree_lt_wf _ hne)
  obtain hπ := WellFounded.min_mem degree_lt_wf _ hne
  simp only [ne_eq, mem_setOf_eq] at hπ
  replace hπ : v π < 1 ∧ π ≠ 0 := hπ
  rw [irreducible_iff]
  constructor
  · rw [isUnit_iff]
    push_neg
    intro a hua ha
    specialize h a (IsUnit.ne_zero hua)
    suffices v π = v ((algebraMap F (RatFunc F)) a) by
      absurd hπ.1
      simp only [this, h, lt_self_iff_false, not_false_eq_true]
    rw [RatFunc.coePolynomial, RatFunc.algebraMap_eq_C, ← RatFunc.algebraMap_comp_C,
      RingHom.coe_comp, Function.comp_apply, ha]
  by_contra!
  rcases this with ⟨a, b, hab, hua, hub⟩
  replace hab : π = a * b := hab
  rw [hab, mul_ne_zero_iff] at hπ
  suffices v a = 1 ∧ v b = 1 by
    simp_all [RatFunc.coePolynomial]
  refine ⟨antisymm (Polynomial.valuation_le_one_of_valuation_X_le_one h hpos _) ?_,
    antisymm (Polynomial.valuation_le_one_of_valuation_X_le_one h hpos _) ?_⟩
  -- Is there a better way to do this? I would like to exploit the symmetry of the two goals.
  swap; swap_var a b; swap_var hua hub
  simp only [And.comm (a := b ≠ 0), mul_comm] at hπ hab
  all_goals
    { have hda : a.degree < π.degree := by
        obtain hbpos := degree_pos_of_ne_zero_of_nonunit hπ.2.2 hub
        simp_rw [hab, degree_mul, degree_eq_natDegree hπ.2.1, degree_eq_natDegree hπ.2.2] at hbpos ⊢
        norm_cast
        simpa using hbpos
      obtain hlea := imp_not_comm.mp (WellFounded.not_lt_min degree_lt_wf _ hne) hda
      simp_all only [ne_eq, mem_setOf_eq, not_and, not_not, degree_mul, imp_false, not_lt]
    }

variable (hle : v RatFunc.X ≤ 1) (h : ∀ (a : F), a ≠ 0 → v ((algebraMap F (RatFunc F)) a) = 1)
variable (hnt : ∃ f, v f ≠ 0 ∧ v f ≠ 1)

local notation "π" => (WellFounded.min degree_lt_wf _ (regular_nontrivial_nonempty hnt h hle))

open Ideal in
def OstrowskiFT_primeDef  : IsDedekindDomain.HeightOneSpectrum F[X] where
  asIdeal := Submodule.span F[X] { π }
  isPrime := IsMaximal.isPrime (PrincipalIdealRing.isMaximal_of_irreducible
    (irreducible_min_of_lt (regular_nontrivial_nonempty hnt h hle) hle h))
  ne_bot := by
    obtain hπ := WellFounded.min_mem degree_lt_wf _ ((regular_nontrivial_nonempty hnt h hle))
    simp_all only [ne_eq, mem_setOf_eq, submodule_span_eq, span_singleton_eq_bot, not_false_eq_true]

local notation "vₚ" => (OstrowskiFT_primeDef hle h hnt)

variable [DecidableEq (Associates (Ideal F[X]))]
  [(p : Associates (Ideal F[X])) → Decidable (Irreducible p)]

open EuclideanDomain in
theorem valuation_case_le_1_eq_π_pow  (p : F[X]) (hp : p ≠ 0) :
    v p = v (π ^ ((Associates.mk (vₚ).asIdeal).count
      (Associates.mk (Ideal.span {p})).factors)) := by
  obtain ⟨k, q, hnq, heq⟩ := WfDvdMonoid.max_power_factor hp
    (irreducible_min_of_lt _ hle h)
  obtain hπ := WellFounded.min_mem degree_lt_wf _ (regular_nontrivial_nonempty hnt h hle)
  simp only [ne_eq, mem_setOf_eq] at hπ
  nth_rw 1 [heq, RatFunc.coePolynomial]
  simp only [ne_eq, _root_.map_mul, _root_.map_pow]
  suffices v ((algebraMap F[X] (RatFunc F)) q) = 1 by
    simp only [this, mul_one, RatFunc.coePolynomial]
    congr
    exact (Ideal.count_associates_eq' hp
      (irreducible_iff_prime.mp (irreducible_min_of_lt _ hle h)) hnq heq).symm
  rw [← mod_add_div q π, _root_.map_add]
  rw [← mod_eq_zero] at hnq
  suffices v ((algebraMap F[X] (RatFunc F)) (q % π)) = 1 ∧
    v ((algebraMap F[X] (RatFunc F)) (π * (q / π))) < 1 by
      nth_rw 4 [← this.1]; nth_rw 5 [← this.1] at this
      apply Valuation.map_add_eq_of_lt_left _ this.2
  constructor
  · obtain hnπ := imp_not_comm.mp (WellFounded.not_lt_min degree_lt_wf _
      (regular_nontrivial_nonempty hnt h hle)) (EuclideanDomain.remainder_lt q (hπ.2))
    simp only [ne_eq, mem_setOf_eq, not_and_or, not_not] at hnπ
    rcases hnπ with hnπ | hnπ
    · simp_rw [not_lt] at hnπ
      exact antisymm (Polynomial.valuation_le_one_of_valuation_X_le_one h hle _) hnπ
    contradiction
  simp_rw [_root_.map_mul]; nth_rw 3 [← one_mul 1]; rw [mul_comm]
  exact mul_lt_mul_of_lt_of_le₀ (Polynomial.valuation_le_one_of_valuation_X_le_one h hle _)
    one_ne_zero hπ.1

/- The `generalize` can be removed; they are only there to make the proof state readable. -/
theorem π_val [vDisc : IsDiscrete v] :
    v (↑π) = (ofAdd (-1 : ℤ)) := by
  obtain ⟨w, hw⟩ := vDisc.surj ↑(ofAdd (-1 : ℤ))
  generalize hpi : π = pi
  cases' w using RatFunc.induction_on' with p q hne0
  simp_all only [ne_eq, RatFunc.mk_eq_div, map_div₀, ofAdd_neg, WithZero.coe_inv]
  by_cases hp : p = 0
  · aesop
  rw [← RatFunc.coePolynomial, ← RatFunc.coePolynomial] at hw
  rw [valuation_case_le_1_eq_π_pow hle h hnt p hp,
    valuation_case_le_1_eq_π_pow hle h hnt q hne0] at hw
  generalize hn : (Associates.mk (OstrowskiFT_primeDef hle h hnt).asIdeal).count
    (Associates.mk (Ideal.span {p})).factors = n
  generalize hm : (Associates.mk (OstrowskiFT_primeDef hle h hnt).asIdeal).count
    (Associates.mk (Ideal.span {q})).factors = m
  simp_all only [ne_eq, Submodule.zero_eq_bot, Ideal.span_singleton_eq_bot, not_false_eq_true,
    Associates.factors_mk, _root_.map_pow]
  clear hn hm -- readability
  norm_cast
  rw [← zpow_natCast_sub_natCast₀] at hw
  · cases' h' : (v ↑pi) with ω
    · simp_all
      rw [RatFunc.coePolynomial] at h'; simp [←hpi] at h'
      apply (Irreducible.ne_zero (Polynomial.irreducible_min_of_lt _ hle h)) h'
    rw [h'] at hw
    norm_cast at hw
    rw [← ofAdd_toAdd ω] at hw
    simp only [← Int.ofAdd_mul] at hw
    have : (toAdd ω * (Int.subNatNat n m)) = -1 := by
      simpa [EmbeddingLike.apply_eq_iff_eq]
    rw [Int.mul_eq_neg_one_iff_eq_one_or_neg_one] at this
    simp_all only [Int.ofAdd_mul, ofAdd_toAdd]
    rcases this with _ | _
    · simp_all only [Int.reduceNeg, zpow_neg, zpow_one, inv_inj, toAdd_ofAdd, true_and]
      rw [← hpi] at h'
      obtain ⟨hπ, -⟩ := WellFounded.min_mem degree_lt_wf _ (regular_nontrivial_nonempty hnt h hle)
      simp only [ne_eq, h', WithZero.coe_lt_one, ← ofAdd_zero, ofAdd_lt, Int.reduceLT] at hπ
    · simp_all only [zpow_one, toAdd_inv, toAdd_ofAdd, Int.reduceNeg, true_and, WithZero.coe_inv]
  rw [RatFunc.coePolynomial, ← hpi, ne_eq, _root_.map_eq_zero,
    NoZeroSMulDivisors.algebraMap_eq_zero_iff]
  exact (Irreducible.ne_zero (irreducible_min_of_lt _ hle h))

open IsDedekindDomain.HeightOneSpectrum in
theorem Polynomial.OstrowskiFT_prime (p : F[X]) (hp : p ≠ 0) [vDisc : IsDiscrete v] :
    v p = (OstrowskiFT_primeDef hle h hnt).valuation
      (↑p : RatFunc F) := by
  --classical
  rw [valuation_case_le_1_eq_π_pow hle h hnt p hp, _root_.map_pow, π_val hle h,
    RatFunc.coePolynomial, valuation_of_algebraMap, intValuation_apply, intValuationDef, if_neg hp]
  norm_cast
  simp only [Int.reduceNegSucc, ofAdd_neg, inv_pow, ← ofAdd_nsmul, nsmul_eq_mul, mul_one]
  congr
  sorry

end prime
end polynomial

section rationalFunction

open RatFunc Valuation FunctionField


/- Renamed. It can be PR'd to Mathlib.FieldTheory.RatFunc.Degree -/
@[simp]
lemma Ratfunc.intDegree_inv {Fq : Type*} [Field Fq] {x : RatFunc Fq} (hx : x ≠ 0) :
    intDegree (x⁻¹) = - intDegree (x) := by
  rw [eq_neg_iff_add_eq_zero, ← intDegree_mul]
  field_simp
  all_goals simp only [ne_eq, inv_ne_zero hx, hx, not_false_eq_true]

lemma FunctionField.inftyValuation.X_pow (Fq : Type*) [Field Fq] [DecidableEq (RatFunc Fq)]
    (m : ℤ) : FunctionField.inftyValuationDef Fq (RatFunc.X^m) = ↑(ofAdd m) := by
  rw [inftyValuationDef, if_neg]
  · rcases m with m | m <;> simp
    · rw [RatFunc.X, ← algebraMap.coe_pow, intDegree_polynomial]
      simp only [Polynomial.natDegree_pow, Polynomial.natDegree_X, mul_one]
    rw [Ratfunc.intDegree_inv (pow_ne_zero _ X_ne_zero)]
    · rw [RatFunc.X, ← algebraMap.coe_pow, intDegree_polynomial]
      simp only [Polynomial.natDegree_pow, Polynomial.natDegree_X, mul_one, Int.reduceNeg]
      rfl
  exact zpow_ne_zero _ X_ne_zero

theorem valuation_case_gt_1_eq_X_pow (h : ∀ a : F, a ≠ 0 → v (algebraMap F (RatFunc F) a) = 1)
    (hpos : v (X) > 1) (hf : f ≠ 0) : v f = v RatFunc.X ^ (f.intDegree) := by
  classical
  cases' f using RatFunc.induction_on' with p q hne0
  simp_all only [ne_eq, algebraMap_eq_C, gt_iff_lt, mk_eq_div, div_eq_mul_inv, mul_eq_zero,
    NoZeroSMulDivisors.algebraMap_eq_zero_iff, inv_eq_zero, or_false, _root_.map_mul, map_inv₀]
  rw [intDegree_mul (by aesop) (by aesop)]
  simp_all only [intDegree_polynomial, ne_eq, NoZeroSMulDivisors.algebraMap_eq_zero_iff,
  not_false_eq_true, Ratfunc.intDegree_inv]
  rw_mod_cast [zpow_add₀ (by aesop), Polynomial.valuation_eq_valuation_X_pow_natDegree hpos h hf,
    zpow_neg, Polynomial.valuation_eq_valuation_X_pow_natDegree hpos h hne0]

variable [vDisc : IsDiscrete v]

lemma val_X (h : ∀ a : F, a ≠ 0 → v (algebraMap F (RatFunc F) a) = 1)
    (hpos : 1 < v RatFunc.X) : v RatFunc.X = (ofAdd (1 : ℤ)) := by
  obtain ⟨w, hw⟩ := vDisc.surj ((ofAdd 1) : ℤ)
  rw_mod_cast [valuation_case_gt_1_eq_X_pow h hpos (by aesop)] at hw
  rw [← hw]
  cases' h : (v X) with ω
  · aesop
  rw_mod_cast [h, ← ofAdd_toAdd ω, ← Int.ofAdd_mul,
    EmbeddingLike.apply_eq_iff_eq] at hw
  simp_all only [Int.mul_eq_one_iff_eq_one_or_neg_one, ne_eq,
    WithZero.one_lt_coe, Int.ofAdd_mul, ofAdd_toAdd, Int.reduceNeg]
  rcases hw with ⟨rfl, h2⟩ | ⟨rfl, h2⟩
  · simp_all only [zpow_one, toAdd_ofAdd]
  · simp_all only [WithZero.coe_neg]
    contradiction

theorem OstrowskiFT_infty' [DecidableEq (RatFunc F)] (hpos : 1 < v (X))
    (h : ∀ a : F, a ≠ 0 → v (algebraMap F (RatFunc F) a) = 1) : v = inftyValuation F := by
  ext f
  simp only [inftyValuation_apply, inftyValuationDef]
  rcases em (f = 0) with rfl | hn0
  · simp_all only [_root_.map_zero, if_pos]
  simp_all only [ne_eq, algebraMap_eq_C, map_eq_zero, val_X h hpos, gt_iff_lt,
    WithZero.one_lt_coe, valuation_case_gt_1_eq_X_pow h hpos hn0, ite_false]
  rw_mod_cast [← Int.ofAdd_mul, one_mul]

theorem OstrowskiFT_regular' (hpos : v (X) ≤ 1)
    (h : ∀ a : F, a ≠ 0 → v (algebraMap F (RatFunc F) a) = 1)
    (hnt : ∃ f : (RatFunc F), v f ≠ 0 ∧ v f ≠ 1) :
     ∃ (u : IsDedekindDomain.HeightOneSpectrum (Polynomial F)), v = u.valuation := by
  classical
  use (OstrowskiFT_primeDef hpos h hnt)
  ext f
  rcases em (f = 0) with rfl | hn0
  · simp_all only [_root_.map_zero]
  cases' f using RatFunc.induction_on' with p q
  simp_all only [ne_eq, mk_eq_div, div_eq_zero_iff, NoZeroSMulDivisors.algebraMap_eq_zero_iff,
    or_false, map_div₀]
  rw [← coePolynomial, ← coePolynomial, Polynomial.OstrowskiFT_prime hpos h hnt _ hn0,
    Polynomial.OstrowskiFT_prime hpos h hnt q (by assumption)]

theorem OstrowskiFT (h : ∀ a : F, a ≠ 0 → v (algebraMap F (RatFunc F) a) = 1)
    (hnt : ∃ f : (RatFunc F), v f ≠ 0 ∧ v f ≠ 1) [DecidableEq (RatFunc F)] :
    v = FunctionField.inftyValuation F ∨
    ∃ (u : IsDedekindDomain.HeightOneSpectrum (Polynomial F)), v = u.valuation := by
  by_cases hpos : 1 < v (X)
  /- Infinity case -/
  · left
    exact OstrowskiFT_infty' hpos h
  /- Prime case -/
  · right; push_neg at hpos
    exact OstrowskiFT_regular' hpos h hnt

theorem OstrowskiFT_regular (h : ∀ a : F, a ≠ 0 → v (algebraMap F (RatFunc F) a) = 1)
    (hnt : ∃ f : (RatFunc F), v f ≠ 0 ∧ v f ≠ 1) [DecidableEq (RatFunc F)]
    (hni : (v ) ≠ FunctionField.inftyValuation F) :
    ∃ (u : IsDedekindDomain.HeightOneSpectrum (Polynomial F)), v = u.valuation :=
  Or.resolve_left (OstrowskiFT h hnt) hni


end rationalFunction
