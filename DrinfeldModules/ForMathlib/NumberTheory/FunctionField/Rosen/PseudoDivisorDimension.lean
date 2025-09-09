import DrinfeldModules.ForMathlib.NumberTheory.FunctionField.Ostrowski
import DrinfeldModules.ForMathlib.NumberTheory.FunctionField.Rosen.FiniteOverAdjoinTranscendental
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.RingTheory.DiscreteValuationRing.Basic

/-
Xavier Comments:

- Should `ResidueField` be an abbrev? I feel like it being a def just makes things annoying.

-/


noncomputable section

-- section Polynomial

-- open Polynomial
-- -- See 27425
-- theorem Polynomial.aeval_sub {R : Type u} {A : Type z}
--     [CommRing R] [Ring A] [Algebra R A] {p q : R[X]} (x : A) :
--     (aeval x) (p - q) = (aeval x) p - (aeval x) q := map_sub ..

-- end Polynomial

section Subring

-- See #27826
@[simp]
theorem Subsemiring.mk_eq_zero {R : Type*} [Semiring R] {S : Subsemiring R} (r : R)
    (hr : r ∈ S) :
  (⟨r, hr⟩ : S) = 0 ↔ r = 0 := Subtype.ext_iff

end Subring

namespace PseudoDivisor

open Function Multiplicative Set Valuation Algebra IsLocalRing

/-
## Notation
In what follows, `F` is a function field over `Fq`, a finite field.
-/

variable {Fq F : Type*} [Field Fq] [Field F]

variable [Algebra (RatFunc Fq) F]

/-- The Algebra given by the composition of `RatFunc.C` and the inclusion `ι` given by
the `FunctionField` instance.
Question : Is this ok to have as an instance? Does it create diamonds? -/
instance : Algebra Fq F := ((algebraMap (RatFunc Fq) F).comp (algebraMap Fq (RatFunc Fq))).toAlgebra

open Polynomial

variable (R : ValuationSubring F)
variable [Algebra Fq R] [IsScalarTower Fq R F]

/- Xavier: I don't think this is needed (`Valuation.IsNontrivial.exists_lt_one` is enough.)
  MI: I renamed this. It is equivalent to `Valuation.IsNontrivial.exists_lt_one ` (for fields),
  but perhaps this version is sometimes useful. -/
theorem Valuation.IsNontrivial.exists_unit_valuation_lt_one {Γ₀ : Type*}
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation F Γ₀)
    [nt : v.IsNontrivial] : ∃ y : Fˣ, v y < 1 := by
  obtain ⟨x, hx⟩ := Valuation.IsNontrivial.exists_lt_one (v := v)
  exact ⟨(Units.mk0 x (by simp_all) : Fˣ) , hx.2⟩

open ValuationRing

theorem Prime.IsTranscendental (hv : ∀ a : Fq, a ≠ 0 → (valuation R F) (algebraMap Fq F a) = 1)
    (y : R) (h0 : y ≠ 0) (hy : y ∈ maximalIdeal R) : Transcendental Fq y := by
  rw [← ValuationSubring.coe_mem_nonunits_iff, ValuationSubring.mem_nonunits_iff] at hy
  obtain ⟨y, property⟩ := y
  simp_all only [ne_eq, Transcendental]
  by_contra!
  rw [Valuation.val_lt_one_iff _ (by contrapose! h0; aesop)] at hy
  replace ha : IsAlgebraic Fq ((⟨y, property⟩ : R) : F) := IsAlgebraic.algebraMap this
  rw [← IsAlgebraic.inv_iff] at ha
  obtain ⟨p, hpnt, hp⟩ := ha
  suffices R.valuation (y⁻¹) ^ p.natDegree = 0 by simp_all
  rw [← valuation_aeval_eq_valuation_X_pow_natDegree_of_one_lt_valuation_X
    (v := R.valuation) _ _ hv _ (by exact_mod_cast hy)] <;> simp_all

/-
Instead of showing that `¬ isUnit → Trans` one could show that
every (nonzero) algebraic element is a unit.

To do this, use the relation for `w` that says that `∃p, p(w) = 0` and thus
we can write `v(aₙwⁿ) = v(∑ aᵢwⁱ)` obtaining `v(aₙwⁿ) = maxᵢ v(aᵢwⁱ)` and so
`v(w)` has to be `1`.
-/
open Ideal in
theorem Prime.IsTranscendental_exists [nt : Valuation.IsNontrivial (valuation R F)]
    (hv : ∀ a : Fq, a ≠ 0 → (valuation R F) (algebraMap Fq F a) = 1) : ∃ y : R,
    y ∈ IsLocalRing.maximalIdeal R ∧ Transcendental Fq y := by
  obtain ⟨a, ha1, ha2⟩ := Valuation.IsNontrivial.exists_lt_one (v := valuation R F)
  obtain ⟨b, hb⟩ := (ValuationRing.mem_integer_iff R F a).mp
    (by aesop (add norm Valuation.mem_integer_iff, safe tactic (by order)))
  aesop (add safe Prime.IsTranscendental, norm 1001 ValuationSubring.valuation_lt_one_iff)

section Algebra

section CommRing

variable {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
variable [Algebra A B] [Algebra B C] [Algebra A C] [IsScalarTower A B C] (a : B)

open Algebra

def RingHom.ofAlgebra.adjoin_algebraMap :
    Algebra.adjoin A {a} →+* Algebra.adjoin A {(algebraMap B C) a} :=
  RingHom.codRestrict (((Algebra.ofId B C).restrictScalars A).comp
    (Subalgebra.val (Algebra.adjoin A {a}))) _
    (fun x ↦ by induction x using adjoin_singleton_induction with
      | f p => aesop (add norm [adjoin_singleton_eq_range_aeval, aeval_algebraMap_apply]))

@[simp]
theorem RingHom.ofAlgebra.adjoin_algebraMap_apply (x : Algebra.adjoin A {a}) :
    (RingHom.ofAlgebra.adjoin_algebraMap a x (C := C) : C) = algebraMap B C x := rfl

-- See #27828
-- theorem _root_.Algebra.adjoin_mem_exists_aeval (b : B) (h : b ∈ Algebra.adjoin A {a}) :
--     ∃ p : A[X], aeval a p = b := by
--   rw [Algebra.adjoin_singleton_eq_range_aeval] at h
--   simp_all

-- See #27828
-- theorem Algebra.adjoin_mem_exists_aeval' (b : Algebra.adjoin A {a}) :
--     ∃ p : A[X], aeval a p = b := by
--   have : (b : B) ∈ Algebra.adjoin A {a} := by simp
--   set y := (b : B) with h
--   rw [Algebra.adjoin_singleton_eq_range_aeval] at this
--   simp_all

theorem RingHom.ofAlgebra.adjoin_algebraMap_surjective :
    Surjective (RingHom.ofAlgebra.adjoin_algebraMap (A := A) a (C := C)) := by
  intro b
  obtain ⟨p, hp⟩ := adjoin_eq_exists_aeval A (algebraMap B C a) b
  aesop (add safe ((aeval_algebraMap_apply C a p).symm))

/-  Xavier: Similar to the `IntermediateField` case. Does this instance make sense or should
    it be create by something more general. -/
instance instAlgebraAdjoin_algebraMap :
    Algebra (Algebra.adjoin A {a}) (Algebra.adjoin A {(algebraMap B C) a}) :=
  RingHom.toAlgebra (RingHom.ofAlgebra.adjoin_algebraMap a)

instance instIsScalarTowerAdjoin_algebraMap :
    IsScalarTower (Algebra.adjoin A {a}) (Algebra.adjoin A {(algebraMap B C) a}) C :=
  IsScalarTower.of_algebraMap_eq' (by rfl)

def quotientSpanXAlgEquiv : (A[X] ⧸ Ideal.span {(X : A[X])}) ≃ₐ[A] A :=
  (Ideal.quotientEquivAlg _ _ (AlgEquiv.refl)
    (by rw [← Ideal.map_id (Ideal.span {X - Polynomial.C 0})]; congr; simp)).trans
      (quotientSpanXSubCAlgEquiv (0 : A))

@[simp]
theorem quotientSpanXAlgEquiv_mk (p : A[X]) :
    quotientSpanXAlgEquiv (Ideal.Quotient.mk (Ideal.span {(X : A[X])}) p) = p.eval 0 :=
  rfl

variable {y : B}

local notation "y'" => (Subtype.mk y (self_mem_adjoin_singleton A y) : adjoin A {(y)})

set_option profiler true in
def quotientSpanXadjoinTranscendentalAlgEquiv (ht : Transcendental A y) :
    (A[X] ⧸ Ideal.span {(X : A[X])}) ≃+* adjoin A {y} ⧸ Ideal.span {y'} :=
  Ideal.quotientEquiv _ _ (Transcendental.EquivPolynomial_adjoin (R := A) y ht)
  (by simp [Ideal.map_span])

def adjoinTranscendentalquotientSpanXAlgEquiv (ht : Transcendental A y) :
    (adjoin A {y} ⧸ Ideal.span {y'}) ≃+* (A[X] ⧸ Ideal.span {(X : A[X])}) :=
  Ideal.quotientEquiv _ _ (Transcendental.EquivPolynomial_adjoin (R := A) y ht).symm
  (by
    simp only [AlgEquiv.symm_toRingEquiv, Ideal.map_coe, Ideal.map_symm]
    rw [← Ideal.comap_of_equiv (I := Ideal.span {(X : A[X])})
      (Transcendental.EquivPolynomial_adjoin y ht).toRingEquiv]
    aesop (add norm [Ideal.comap_coe, Ideal.map_span]))

def _root_.Algebra.Equiv_adjoin_quotient_self (ht : Transcendental A y) :
    adjoin A {y} ⧸ Ideal.span {y'} ≃+* A :=
  (adjoinTranscendentalquotientSpanXAlgEquiv ht).trans quotientSpanXAlgEquiv.toRingEquiv

@[simp]
theorem adjoinTranscendentalquotientSpanXAlgEquiv_apply (ht : Transcendental A y)
    (p : A[X]) : (adjoinTranscendentalquotientSpanXAlgEquiv ht)
    ((Ideal.Quotient.mk (Ideal.span {y'}))
    (⟨(aeval y) p, aeval_mem_adjoin_singleton A y⟩ : adjoin A {y}))
    = (Ideal.Quotient.mk (Ideal.span {(X : A[X])}) p) := by
  simp [adjoinTranscendentalquotientSpanXAlgEquiv]; congr
  exact RingEquiv.injective (Transcendental.EquivPolynomial_adjoin y ht).toRingEquiv (by simp)

--set_option trace.profiler true in
theorem _root_.Algebra.Quotient_mk_comp_Equiv_adjoin_quotient_self
    (ht : Transcendental A y) (p : A[X]) :
    (Equiv_adjoin_quotient_self ht) ((Ideal.Quotient.mk (Ideal.span {y'}))
    (⟨(aeval y) p, aeval_mem_adjoin_singleton A y⟩ : adjoin A {y})) = p.eval 0 := by
  simp [Equiv_adjoin_quotient_self, (RingEquiv.trans_apply)]
  -- Update: It is now fast with both lemmas but only with `rw`!
  /- Update2: In Oxford we figured out this is due to the fact that the DiscTree key that
    `simp` creates is different for `(name)` vs `name` as one is an `Expr` and the other
    is an identifier. However, I don't know why the key that comes from the identifier
    creates such a slowdown.-/
  -- Used to be `RingEquiv.coe_trans` (from the simp set), but DefEq takes 17 seconds on my machine!

theorem mul_left_cancel₀_iff [IsLeftCancelMulZero B] (a b c : B) (ha : a ≠ 0) :
    a * b = a * c ↔ b = c :=
  Injective.eq_iff (mul_right_injective₀ ha)

theorem pow_mul_cancel [IsDomain B] [WfDvdMonoid B] (a b c : B) (n m : ℕ) (h0 : b ≠ 0) :
    b ^ (n + m) * c = b ^ n * a ↔ b ^ m * c = a := by
  simp [pow_add, mul_assoc, h0]

theorem pow_dvd_cancel' [IsDomain B] [WfDvdMonoid B] (b : B) (n m : ℕ) (h0 : b ≠ 0) :
    b ^ (n + m) ∣ (b ^ n * a) ↔ b ^ m ∣ a := by
  simp_all [dvd_def, pow_add, mul_assoc]

theorem pow_dvd_cancel [IsDomain B] [WfDvdMonoid B] (b : B) (n m : ℕ) (hnm : n ≤ m) (h0 : b ≠ 0) :
    b ^ m ∣ (b ^ n * a) ↔ b ^ (m - n) ∣ a := by
  rw [← pow_dvd_cancel' _ _ n (m - n) h0, Nat.add_sub_of_le hnm]

/-
This is not the right generalization of the next problem. I need to think about and use
the fact that things are well founded. (Something like from well-foundness there
`∃ n : N, P a n` so `∃ n : ι → N, P (a' i) (n i)`.)
-/
example (P : B → Prop) (h : ∃ c : B, P c) {ι : Type*} (s : Finset ι) :
    ∃ c : ι → B, ∀ i ∈ s, P (c i) := by
  obtain ⟨c, hc⟩ := h
  use fun _ ↦ c
  simp_all

/-
Some proofs look like they lend themselves well for an `aesop` call but the error
"Tactic `simp` failed with a nested error: maximum recursion depth has been reached"
gets raised. Note that `simp`/`simp_all` do not return an error.
-/
theorem WfDvdMonoid.max_power_factor_of_family [IsDomain B] [WfDvdMonoid B] [IsDomain C] [FaithfulSMul B C]
    {ι : Type*} (b : B) (hb0 : b ≠ 0) (hbI : Irreducible b)
    (s : Finset ι) (hsNe : s.Nonempty) (f : ι → B) (hNe0 : ∀ x ∈ s, f x ≠ 0) :
    ∃ (n : ℕ) (f' : ι → B), (∀ i ∈ s, f i = b ^ n * f' i) ∧ ∃ j ∈ s, ¬ (b ∣ f' j) := by
  classical
  have candidate (x : ι) (hx : x ∈ s) :=
    WfDvdMonoid.max_power_factor (a₀ := f x) (x := b) (hNe0 x hx) (hbI)
  replace candidate (x : ι) (hx : x ∈ s) : ∃ n, ¬b ^ (n + 1) ∣ f x ∧ b ^ n ∣ f x := by
    obtain ⟨n, a, hndiv, hdiv⟩ := candidate x hx
    use n
    aesop (add norm [dvd_def, pow_add, mul_assoc])
  let N (x : ι) (hx : x ∈ s) := (candidate x hx).choose
  have hN (x : ι) (hx : x ∈ s) : ¬b ^ ((N x hx) + 1) ∣ f x ∧ b ^ (N x hx) ∣ f x :=
    (candidate x hx).choose_spec
  let σ : Finset ℕ := s.image (fun x ↦ if hx : x ∈ s then (N x hx) else 0)
  have hσ : σ.Nonempty := by simp [σ, Finset.image_nonempty, hsNe]
  have f'_exists (x : ι) (hx : x ∈ s) : ∃ (a : B), f x = b ^ (σ.min' hσ) * a := by
    obtain ⟨A, hA2⟩ := (hN x hx).2
    use b ^ ((N x hx) - (σ.min' hσ)) * A
    rw [hA2, ← mul_assoc, ← pow_add]
    suffices (σ.min' hσ + (N x hx - σ.min' hσ)) = N x hx by rw [this]
    apply Nat.add_sub_of_le (Finset.min'_le ..)
    simp only [Finset.mem_image, σ]
    use x, hx, dif_pos hx
  let f'_res (x : ι) (hx : x ∈ s) := (f'_exists x hx).choose
  have hf'_res (x : ι) (hx : x ∈ s) : f x = b ^ σ.min' hσ * (f'_res x hx) :=
    (f'_exists x hx).choose_spec
  have minmem : ∃ (j : ι) (hj : j ∈ s), N j hj = σ.min' hσ := by
    obtain σmem := Finset.min'_mem σ hσ
    simp only [Finset.mem_image, σ] at σmem ⊢
    obtain ⟨j, hj, heq⟩ := σmem
    use j, hj
    rw [← heq, dif_pos hj]
  have ndiv : ∃ (j : ι) (hj : j ∈ s), ¬ (b ^ (σ.min' hσ + 1) ∣ f j) := by
    obtain ⟨j, hj1, hj2⟩ := minmem
    use j, hj1
    rw [← hj2]
    exact (hN j hj1).1
  have hf'2_res : ∃ (j : ι) (hj : j ∈ s), ¬ (b ∣ f'_res j hj) := by
    by_contra!
    obtain ⟨j, hj, hjdiv⟩ := ndiv
    obtain ⟨q, hq⟩ := this j hj
    specialize hf'_res j hj
    rw [hq] at hf'_res
    apply hjdiv
    use q
    rw [hf'_res]
    ring
  let f' (x : ι) := if hx : x ∈ s then f'_res x hx else 0
  use (σ.min' hσ), f'
  constructor
  · intro x hx
    simp [f', dif_pos hx, hf'_res x hx]
  obtain ⟨j, hj, hndiv⟩ := hf'2_res
  use j, hj
  convert hndiv
  simp only [dif_pos hj, f']

-- See #27828
-- section induction

-- #check Algebra.adjoin_singleton_induction

-- @[elab_as_elim]
-- theorem Algebra.adjoin_singleton_induction {M : (Algebra.adjoin A {a}) → Prop}
--     (x : Algebra.adjoin A {a}) (f : ∀ (p : A[X]),
--     M (⟨aeval a p, aeval_mem_adjoin_singleton A a⟩ : Algebra.adjoin A {a})) :
--     M x := by
--   obtain ⟨p, hp⟩ := Algebra.adjoin_eq_exists_aeval A a x
--   aesop

-- end induction

end CommRing

variable {A B : Type*} [Field A] [CommRing B] [IsLocalRing B]
variable [Algebra A B] (a : A) (b : B)

-- PR or inline.
theorem X_dvd_iff_eq_divX_mul_X (p : A[X]) : X ∣ p ↔ p = p.divX * X := by
  nth_rw 2 [← divX_mul_X_add p]
  simp [X_dvd_iff]

theorem comap_span_singleton_eq_span_singleton
    (hy : IsLocalRing.maximalIdeal B = Ideal.span {b}) :
    Ideal.span {(⟨b, self_mem_adjoin_singleton A b⟩ : Algebra.adjoin A {b})} =
    Ideal.comap (algebraMap (Algebra.adjoin A {b}) B) (Ideal.span {b}) := by
  ext x
  constructor
  · aesop (add norm Ideal.mem_span_singleton')
  · induction x using Algebra.adjoin_singleton_induction with
    | f p =>
      intro h
      simp_all only [Ideal.mem_comap, Subalgebra.algebraMap_mk, algebraMap_self, RingHom.id_apply,
        Ideal.mem_span_singleton]
      use ⟨p.divX.aeval b, aeval_mem_adjoin_singleton A b⟩
      simp only [MulMemClass.mk_mul_mk, Subtype.mk.injEq]
      suffices haeval : p = divX p * X by nth_rw 1 [haeval]; simp [mul_comm]
      simp only [← X_dvd_iff_eq_divX_mul_X, X_dvd_iff]
      replace h : (aeval b) p ∈ Ideal.span {b} := by rwa [Ideal.mem_span_singleton]
      have : (aeval b) (p - C (p.coeff 0)) ∈ Ideal.span {b} := by
        nth_rw 1 [Ideal.mem_span_singleton, ← aeval_X (R := A) b]
        apply _root_.map_dvd _ X_dvd_sub_C
      suffices hmem : algebraMap A B (p.coeff 0) ∈ (maximalIdeal B) by
        rw [IsLocalRing.mem_maximalIdeal] at hmem; simp_all
      convert Ideal.sub_mem (Ideal.span {b}) h this
      simp

-- theorem comap_span_singleton_eq_span_singleton
--     (hy : IsLocalRing.maximalIdeal B = Ideal.span {b}) :
--     Ideal.span {(⟨b, self_mem_adjoin_singleton A b⟩ : Algebra.adjoin A {b})} =
--     Ideal.comap (algebraMap (Algebra.adjoin A {b}) B) (Ideal.span {b}) := by
--   ext x
--   constructor
--   · aesop (add norm Ideal.mem_span_singleton')
--   · induction x using Algebra.adjoin_singleton_induction with
--     | f p =>
--       intro h
--       simp_all only [Ideal.mem_span_singleton, Ideal.mem_comap, dvd_def]
--       obtain ⟨w, h⟩ := h
--       rw [Subtype.exists]
--       simp_all only [Subalgebra.algebraMap_mk, algebraMap_self, RingHom.id_apply,
--         MulMemClass.mk_mul_mk, Subtype.mk.injEq, exists_prop]
--       use (p.divX).aeval b
--       refine ⟨aeval_mem_adjoin_singleton A b, ?_⟩
--       suffices p.coeff 0 = 0 by
--         nth_rw 1 [← h, ← divX_mul_X_add p]
--         simp [this, mul_comm]
--       by_contra!
--       suffices hmem : (algebraMap A B (p.coeff 0)) ∈ (IsLocalRing.maximalIdeal B) by
--         rw [IsLocalRing.mem_maximalIdeal] at hmem
--         simp_all
--       simp_all only [ne_eq]
--       replace h : (aeval b) p ∈ Ideal.span {b} := by
--         rw [Ideal.mem_span_singleton]; use w
--       have : (aeval b) (p - C (p.coeff 0)) ∈ Ideal.span {b} := by
--         nth_rw 1 [Ideal.mem_span_singleton, ← aeval_X (R := A) b]
--         apply _root_.map_dvd _ X_dvd_sub_C
--       convert Ideal.sub_mem (Ideal.span {b}) h this
--       simp

end Algebra

local notation "P" => (ResidueField R)

omit [Algebra (RatFunc Fq) F] [IsScalarTower Fq (↥R) F] in
theorem coincide_explicit_quot (p : Fq[X]) {y : R} (hy : maximalIdeal R = Ideal.span {y}) :
    algebraMap Fq (R ⧸ (maximalIdeal R)) (p.aeval 0) =
    algebraMap R (R ⧸ (maximalIdeal R)) (p.aeval y) := by
  rw [show algebraMap Fq (R ⧸ (maximalIdeal R))
      = (Ideal.Quotient.mk (maximalIdeal R)).comp (algebraMap Fq R) by rfl]
  rw [show algebraMap R (R ⧸ (maximalIdeal R)) = (Ideal.Quotient.mk (maximalIdeal R)) by rfl]
  simp only [RingHom.coe_comp, comp_apply, Ideal.Quotient.eq, hy, Ideal.mem_span_singleton]
  obtain this := (_root_.map_dvd (aeval y) (X_dvd_sub_C (p := p))).neg_right
  simp only [_root_.map_sub, neg_sub] at this
  convert this <;> simp [coeff_zero_eq_eval_zero]

omit [Algebra (RatFunc Fq) F] [IsScalarTower Fq (↥R) F] in
theorem coincide (p : Fq[X]) {y : R} (hy : IsLocalRing.maximalIdeal R = Ideal.span {y}) :
    algebraMap Fq P (p.aeval 0) = algebraMap R P (p.aeval y) :=
  coincide_explicit_quot R p hy

theorem Subalgebra.algebraMap_apply {α R A : Type*}
  [CommSemiring R] [CommSemiring A] [Semiring α] [Algebra R A] [Algebra A α]
  (S : Subalgebra R A) (a : A) (ha : a ∈ S) :
  (algebraMap S α) (⟨a,ha⟩ : S) = (algebraMap A α) a := rfl

open IntermediateField


/-
Using some tricks and rearranging the proof, I managed to lower the time the proof takes
from 16 to about 10 seconds.
-/
set_option maxHeartbeats 500000 in
theorem lift_LinearIndependent_family {ι : Type*} (y : R) (h0 : y ≠ 0)
    (hy : IsLocalRing.maximalIdeal R = Ideal.span {y})
    (hv : ∀ a : Fq, a ≠ 0 → (valuation R F) (algebraMap Fq F a) = 1)
    (b : ι → P) (h : LinearIndependent Fq b) : ∃ b' : ι → F, LinearIndependent Fq⟮(y : F)⟯ b' := by
  have ht : Transcendental Fq y := Prime.IsTranscendental _ hv y h0
    (by rw [hy]; exact Ideal.mem_span_singleton_self y)
  use Subtype.val ∘ (Quotient.out ∘ b)
  letI h1 := algebraAdjoinAdjoin.instAlgebraSubtypeMemSubalgebraAdjoinAdjoin Fq {(y : F)}
  letI h2 := algebraAdjoinAdjoin.instIsFractionRingSubtypeMemSubalgebraAdjoinAdjoin Fq {(y : F)}
  letI h3 := algebraAdjoinAdjoin.instIsScalarTowerSubtypeMemSubalgebraAdjoinAdjoin_1 Fq {(y : F)} F
  rw [← LinearIndependent.iff_fractionRing (Algebra.adjoin Fq {(y : F)}) Fq⟮(y : F)⟯]
  suffices LinearIndependent ((Algebra.adjoin Fq {y})) (Quotient.out ∘ b) by
    apply LinearIndependent.map_of_surjective_injective this (RingHom.ofAlgebra.adjoin_algebraMap y)
      (ValuationSubring.subtype R).toAddMonoidHom (RingHom.ofAlgebra.adjoin_algebraMap_surjective y)
      (by simp)
    intro r m
    simp_all only [ne_eq, RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe,
      ValuationSubring.subtype_apply, ValuationSubring.algebraMap_apply]
    rfl -- X : It would be nice to remove this `rfl` but it looks like a bit work
  contrapose! h
  simp [not_linearIndependent_iff] at h
  obtain ⟨s, f, hf, i, hi1, hi2⟩ := h
  simp only [not_linearIndependent_iff, ne_eq]
  wlog hwlog_ne_zero : ∀ x ∈ s, f x ≠ 0 generalizing s
  · let σ : Finset ι :=
      letI : DecidablePred fun x => f x ≠ 0 := Classical.decPred _
      s.filter (fun x ↦ f x ≠ 0)
    have hi : i ∈ σ := by simp only [ne_eq, Finset.mem_filter, σ]; exact ⟨hi1, hi2⟩
    exact this σ
      (by simp only [ne_eq, Finset.sum_filter, Classical.ite_not, σ, ← hf]
          exact Finset.sum_congr rfl (by simp_all))
      hi (by simp [σ])
  use s
  wlog hwlog : ∃ i ∈ s, ¬ (⟨y, self_mem_adjoin_singleton Fq y⟩ : Algebra.adjoin Fq {y}) ∣ f i
    generalizing f
  · /-
    This subproof is pretty bad. I struggled with constructing the function `f'`
    since it is based on exponentials. -/

    simp only [not_and, not_exists, not_not] at hwlog
    let y' := (⟨y, self_mem_adjoin_singleton Fq y⟩ : Algebra.adjoin Fq {y})
    have h0' : y' ≠ 0 := by simp [y', Subsemiring.mk_eq_zero y, h0]
    letI instWfDvdMonoid : WfDvdMonoid (Algebra.adjoin Fq {y}) :=
        (MulEquiv.uniqueFactorizationMonoid
          (Transcendental.EquivPolynomial_adjoin (R := Fq) y ht).toMulEquiv
          uniqueFactorizationMonoid).toIsWellFounded
    have hIrr : Irreducible y' := by
      simpa [y', ← MulEquiv.irreducible_iff (Transcendental.EquivPolynomial_adjoin
        (R := Fq) y ht).toMulEquiv] using irreducible_X (R := Fq)
    obtain ⟨n, f', hfdiv, hf'⟩ := WfDvdMonoid.max_power_factor_of_family (C := R) _ h0' hIrr s
      (by use i) _ hwlog_ne_zero
    have cancel_pow (x : ι) (hx : x ∈ s) : f x ≠ 0 → f' x ≠ 0 := by
      intro h
      simp only [hfdiv x hx, ne_eq, mul_eq_zero, pow_eq_zero_iff', not_or, not_and,
        Decidable.not_not] at h
      exact h.2
    have cancel_pow_sum : ∑ x ∈ s, f' x • Quotient.out (b x) = 0 := by
      have : ∀ i ∈ s, f i • Quotient.out (b i) = y' ^ n • f' i • Quotient.out (b i) := by
        intro i hi
        simp only [hfdiv i hi, ← mul_smul]
      simp only [(Finset.sum_congr rfl this), ← Finset.smul_sum, smul_eq_zero (c := y' ^ n),
        pow_eq_zero_iff', ne_eq] at hf
      obtain ⟨h, _⟩ | h := hf
      · contradiction
      exact h
    exact this f' (cancel_pow i hi1 hi2) cancel_pow_sum
      (fun x hx ↦ cancel_pow x hx (hwlog_ne_zero x hx)) hf'
  apply Exists.intro (((Ideal.quotientEquivAlgOfEq Fq
    (comap_span_singleton_eq_span_singleton (A := Fq) y hy).symm).toRingEquiv.trans
    (Algebra.Equiv_adjoin_quotient_self ht)) ∘
    Ideal.Quotient.mk (Ideal.comap (algebraMap (Algebra.adjoin Fq {y}) R) (Ideal.span {y})) ∘ f)
  -- Used to be `EmbeddingLike.map_eq_zero_iff` but `RingEquiv.map_eq_zero_iff` is 1 sec faster.
  simp only [RingEquiv.coe_trans, comp_apply, RingEquiv.map_eq_zero_iff]
  constructor
  · convert congrArg (Ideal.Quotient.mk (maximalIdeal ↥R)) hf with e
    -- for speed reasons
    simp only [@map_sum _ _ _ _ _ _ _ RingHom.instRingHomClass.toAddMonoidHomClass]
    congr; ext x
    simp only [(Algebra.smul_def), AlgEquiv.toRingEquiv_eq_coe, AlgEquiv.coe_ringEquiv,
      Ideal.quotientEquivAlgOfEq_mk, map_mul, Ideal.Quotient.mk_algebraMap,
      Ideal.Quotient.mk_out, mul_eq_mul_right_iff] at hf ⊢
    left
    induction f x using Algebra.adjoin_singleton_induction with
    | f q =>
      simp only [@Subalgebra.algebraMap_mk _, @Ideal.Quotient.algebraMap_eq _,
        Quotient_mk_comp_Equiv_adjoin_quotient_self]
      simpa using coincide_explicit_quot R q hy
  obtain ⟨w, hwmem, hw⟩ := hwlog
  use w
  refine ⟨hwmem, ?_⟩
  contrapose! hw
  /-
  Note: the rewrite `rw [comap_span_singleton_eq_span_singleton y hy]` only
  works in one direction. -/
  rwa [← Ideal.Quotient.eq_zero_iff_dvd, comap_span_singleton_eq_span_singleton y hy]

theorem FunctionField.residueField_finite_aux (y : R) (h0 : y ≠ 0)
    (hy : IsLocalRing.maximalIdeal R = Ideal.span {y})
    (hv : ∀ a : Fq, a ≠ 0 → (valuation R F) (algebraMap Fq F a) = 1)
    [FiniteDimensional Fq⟮(y : F)⟯ F] : FiniteDimensional Fq P := by
  obtain ⟨j, ⟨b'⟩⟩ := Module.Basis.exists_basis Fq P
  have : Finite j :=
    have ⟨b₀, hb⟩ :=
      lift_LinearIndependent_family R y (ι := ↥j) h0 hy hv (⇑b') (Module.Basis.linearIndependent b')
    LinearIndependent.finite hb
  exact FiniteDimensional.of_fintype_basis b'

variable [FunctionField Fq F] [IsDiscreteValuationRing R]

lemma FunctionField.residueField_finite
    (hv : ∀ a : Fq, a ≠ 0 → (valuation R F) (algebraMap Fq F a) = 1) :
    FiniteDimensional Fq P := by
  obtain ⟨y, hy⟩ := IsDiscreteValuationRing.toIsPrincipalIdealRing.principal
      (IsLocalRing.maximalIdeal R)
  have h0 : y ≠ 0 := by
    simp [← Ideal.span_singleton_eq_bot, ← Ideal.submodule_span_eq, ← hy,
      IsDiscreteValuationRing.not_a_field]
  have hyt : Transcendental Fq y :=
    Prime.IsTranscendental _ hv y h0 (by aesop (add safe Ideal.mem_span_singleton_self))
  replace hyt := (by simpa [← transcendental_algebraMap_iff
                        (algebraMap_injective_of_field_isFractionRing R F F F)] using hyt)
  letI := finiteDimensional_of_transcendental' (Fq := Fq) (K := F) (y := y) hyt
  exact FunctionField.residueField_finite_aux _ y h0 hy hv

instance [Fintype Fq] : FiniteDimensional Fq P :=
  FunctionField.residueField_finite _ (valuation_algebraMap_eq_zero (valuation R F))

def _root_.Valuation.degree : ℕ := Module.finrank Fq (ResidueField R)

-- TODO: Move what follows to another file. (And rename the current file.)


-- theorem Valuation.degree_pos : (v).degree (Fq := Fq) > 0 := by
--   apply Module.finrank_pos

open Valuation WithZero

variable (v : Valuation F ℤᵐ⁰)

-- TODO : think about name
/- We could also encode general divisors with a function `P/∼ → ℕ` that represent
the coefficients of the divisors. -/
/- I think we can assume that it is discrete and prove and the case
* v (π) from it. -/
/-- This a characterization `L(nP)` in terms of valuations-/
def LSpace (n : ℤ) : Submodule Fq F where
  carrier := {x : F | (∀ (w : Valuation F ℤᵐ⁰) (_ : ¬ w.IsEquiv v), w x ≤ 1) ∧
    v x ≤ ofAdd n}
  add_mem' := by
    intro a b ha hb
    constructor
    simp_all
    · intro w hw
      apply le_trans (Valuation.map_add w _ _) (max_le (ha.1 w hw) (hb.1 w hw))
    · apply le_trans (Valuation.map_add v _ _) (max_le (ha.2) (hb.2))
  zero_mem' := by simp
  smul_mem' := by
    simp_all
    intro c x hx hv
    constructor
    · intro w hw
      rw [Algebra.smul_def, Valuation.map_mul]
      apply mul_le_one₀ _ (by simp) (by simp_all only [not_false_eq_true])
      sorry -- (w ((algebraMap Fq F) c) ≤ 1) Proved in Ostrowski
    · rw [Algebra.smul_def, Valuation.map_mul]
      apply le_trans _ hv
      suffices (v ((algebraMap Fq F) c) ≤ 1) by
        simpa using mul_le_mul this (le_refl _) (by simp) (by simp)
      sorry -- Proved in Ostrowski

/-
What are the lemmas we want on LSpace n?

Basic lemmas:
  - l(0) = 1
  - l((n+1)P) - l(nP) ≤ deg P
-/

/-
I am looking at the proof and if seems like we need the notion of a principal divisor.
Either with get rid of divisors in general - but we would need to think hard to get something equiv.
or we figure out the definition.
-/

section DiscreteValuationSubring

-- This is probably not ok, but why not?
structure DiscreteValuationSubring.{u} (F : Type u) [Field F] extends ValuationSubring F where
  isDiscrete : IsDiscreteValuationRing (toValuationSubring)

instance : SetLike (DiscreteValuationSubring F) F where
  coe A := A.toValuationSubring
  coe_injective' := by
    intro ⟨_, _⟩ ⟨_, _⟩ h
    replace h := SetLike.coe_injective' h
    congr

variable (D : DiscreteValuationSubring F)

theorem zero_mem : (0 : F) ∈ D := D.toSubring.zero_mem

theorem one_mem : (1 : F) ∈ D := D.toSubring.one_mem

theorem add_mem (x y : F) : x ∈ D → y ∈ D → x + y ∈ D := D.toSubring.add_mem

theorem mul_mem (x y : F) : x ∈ D → y ∈ D → x * y ∈ D := D.toSubring.mul_mem

theorem neg_mem (x : F) : x ∈ D → -x ∈ D := D.toSubring.neg_mem

theorem mem_or_inv_mem (x : F) : x ∈ D ∨ x⁻¹ ∈ D := D.mem_or_inv_mem' _

instance : SubringClass (DiscreteValuationSubring F) F where
  zero_mem := zero_mem
  add_mem {_} a b := add_mem _ a b
  one_mem := one_mem
  mul_mem {_} a b := mul_mem _ a b
  neg_mem {_} x := neg_mem _ x

variable (D : DiscreteValuationSubring F)

#check D.isDiscrete

instance : IsDiscreteValuationRing D := DiscreteValuationSubring.isDiscrete _

#check IsDiscreteValuationRing

def DiscreteValuationSubring.valuation (p : DiscreteValuationSubring F) : Valuation F ℤᵐ⁰ := sorry

#check D.valuation
#check D.toValuationSubring.valuation

open Finsupp
#check DiscreteValuationSubring F →₀ ℤ
#check Additive ℤᵐ⁰

def Divisor := DiscreteValuationSubring F →₀ WithTop ℤ

theorem discreteValuation_eq_zero_ae (a : F) : (fun (p : DiscreteValuationSubring F)
    ↦ (Valuation.toAddValuation p.valuation) a).support.Finite := sorry

/-
Do I need `Valuation.toAddValuation`?
-/
def PrincipalDivisor (a : F) : Divisor (F := F) :=
  Finsupp.ofSupportFinite (fun p ↦ (Valuation.toAddValuation p.valuation) a)
  (discreteValuation_eq_zero_ae a)



end DiscreteValuationSubring

section IsDiscreteValuationRing

structure Divisor' (F : Type u) [Field F] where
  toFun : ValuationSubring F →₀ WithTop ℤ
  isDiscrete (R : ValuationSubring F) (hR : ¬ IsDiscreteValuationRing R) :
    toFun R = 0

end IsDiscreteValuationRing

--def dim (n : ℤ) := Module.rank Fq (LSpace (Fq := Fq) v n)
