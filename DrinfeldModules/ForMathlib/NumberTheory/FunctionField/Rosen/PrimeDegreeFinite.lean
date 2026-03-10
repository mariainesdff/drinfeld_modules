import DrinfeldModules.ForMathlib.NumberTheory.FunctionField.Rosen.FiniteOverAdjoinTranscendental
import DrinfeldModules.ForMathlib.RingTheory.Valuation.Basic
import Mathlib.RingTheory.DiscreteValuationRing.Basic

/-
Xavier Comments:

- Should `ResidueField` be an abbrev? I feel like it being a def just makes things annoying.
- Not sure what to do about the deciable instance stuff. Should we just say `classical` everywhere?
-/

-- WIP!

-- It's a little bit tricky to update mathlib currently since the defeq abuse fix.
section FromMathlib

variable (R : Type*) {S : Type*} [CommRing R] [Ring S] [Algebra R S]

namespace Polynomial

theorem Subalgebra.transcendental_iff_transcendental_val (R A : Type*) [CommRing R] [Ring A]
    [Algebra R A] {S : Subalgebra R A} {x : S} :
    Transcendental R x ↔ Transcendental R x.1 :=
  sorry

/-- Given a transcendental element `s : S` over `R`, the `R`-algebra equivalence
between `R[X]` and `Algebra.adjoin R {s}` given by sending `X` to `s`. -/
noncomputable def algEquivOfTranscendental (s : S) (h : Transcendental R s) :
    R[X] ≃ₐ[R] (Algebra.adjoin R {s}) :=
  AlgEquiv.ofBijective (aeval ⟨s, Algebra.self_mem_adjoin_singleton R s⟩) <| by
    refine ⟨transcendental_iff_injective.mp ?_, ?_⟩
    · rwa [Subalgebra.transcendental_iff_transcendental_val]
    rw [← AlgHom.range_eq_top, eq_top_iff]
    rintro ⟨t, ht⟩ _
    obtain ⟨r, rfl⟩ := Algebra.adjoin_mem_exists_aeval _ _ ht
    exact ⟨r, by ext; simp⟩

@[simp, grind =]
theorem algEquivOfTranscendental_coe (s : S) (h : Transcendental R s) :
    (algEquivOfTranscendental R s h : R[X] →+* (Algebra.adjoin R {s})) =
    aeval (R := R) (A := Algebra.adjoin R {s}) ⟨s, Algebra.self_mem_adjoin_singleton R s⟩ := rfl

@[simp, grind =]
theorem algEquivOfTranscendental_apply (s : S) (h : Transcendental R s) (f : R[X]) :
    algEquivOfTranscendental R s h f = aeval (⟨s, Algebra.self_mem_adjoin_singleton R s⟩) f := rfl

lemma algEquivOfTranscendental_apply_X (s : S) (h : Transcendental R s) :
    algEquivOfTranscendental R s h X = ⟨s, Algebra.self_mem_adjoin_singleton R s⟩ := by simp

@[simp, grind =]
theorem algEquivOfTranscendental_symm_aeval (s : S) (h : Transcendental R s) (f : R[X]) :
    (algEquivOfTranscendental R s h).symm
      (aeval (⟨s, Algebra.self_mem_adjoin_singleton R s⟩) f) = f := by
  apply (algEquivOfTranscendental R s h).toEquiv.injective
  simp

@[simp, grind =]
theorem algEquivOfTranscendental_symm_gen (s : S) (h : Transcendental R s) :
    (algEquivOfTranscendental R s h).symm ⟨s, Algebra.self_mem_adjoin_singleton R s⟩ = X := by
  apply (algEquivOfTranscendental R s h).toEquiv.injective
  simp

end Polynomial

end FromMathlib

section Finset

theorem Finset.sum_congr_of_subset {ι M : Type*} {s₁ s₂ : Finset ι} {f g : ι → M}
    [AddCommMonoid M] (h₁ : s₁ ⊆ s₂) (h₂ : ∀ a ∈ s₂, a ∉ s₁ → g a = 0)
    (h : ∀ a ∈ s₁, a ∈ s₂ → f a = g a) : ∑ a ∈ s₁, f a = ∑ a ∈ s₂, g a := by
  rw [show (s₁ ⊆ s₂) = ∀ ⦃a : ι⦄, a ∈ s₁ → a ∈ s₂ from rfl] at h₁
  apply Finset.sum_congr_of_eq_on_inter _ h₂ h
  simp_all

theorem Finsupp.mapRange_sum_congr {ι M N : Type*} [AddCommMonoid M] [AddCommMonoid N]
    {f : ι →₀ M} (g : M → N) (hg : g 0 = 0) : ∑ a ∈ (f.mapRange g hg).support, (f.mapRange g hg) a =
    ∑ a ∈ f.support, (f.mapRange g hg) a := by
  apply Finset.sum_congr_of_eq_on_inter <;> simp_all

theorem Finsupp.mapRange.addMonoidHom_sum_congr {ι M N₁ N₂ : Type*} [AddCommMonoid M]
    [AddCommMonoid N₁] [AddCommMonoid N₂]
    {f : ι →₀ M} (g₁ : M →+ N₁) (g : ι → N₁ → N₂) (hg : ∀ i, g i 0 = 0) :
    ∑ i ∈ (mapRange.addMonoidHom g₁ f).support, g i ((mapRange.addMonoidHom g₁ f) i)
    = ∑ i ∈ f.support, g i (g₁ (f i)) := by
  apply Finset.sum_congr_of_eq_on_inter <;> simp_all

end Finset

section linearIndep

variable {ι R M R' M' : Type*}

/-
    let σ : Finset ι := s.filter (fun x ↦ f x ≠ 0)
    exact this σ (by
      simp only [ne_eq, Finset.sum_filter, Classical.ite_not, σ, ← hf]
      exact Finset.sum_congr rfl (by simp_all))
      (by simp only [ne_eq, Finset.mem_filter, σ]; exact ⟨hi1, hi2⟩) (by simp [σ])
-/

theorem not_linearIndependent_iff_linearCombination [Ring R] [AddCommGroup M] [Module R M]
    {v : ι → M} :
    ¬LinearIndependent R v ↔ ∃ l, (Finsupp.linearCombination R v) l = 0 ∧ l ≠ 0 := by
  simp [linearIndependent_iff_ker, LinearMap.ker_eq_bot']

theorem not_linearIndependent_iff_finsupp [Ring R] [AddCommGroup M] [Module R M]
    {v : ι → M} :
    ¬LinearIndependent R v ↔ ∃ (f : ι →₀ R), ∑ x ∈ f.support, f x • v x = 0 ∧ f ≠ 0 := by
  simp [linearIndependent_iff_ker, LinearMap.ker_eq_bot', Finsupp.linearCombination, Finsupp.sum]

section Module

variable {v : ι → M} [Ring R] [AddCommGroup M] [Module R M] [Semiring R'] [AddCommMonoid M']
  [Module R' M']

open Function

theorem LinearIndependent.map_of_surjective_injective' (hv : LinearIndependent R v)
    (i : R →+* R') (j : M →ₛₗ[i] M') (hi : Surjective i) (hj : ∀ (m : M), j m = 0 → m = 0) :
    LinearIndependent R' (⇑j ∘ v) :=
  .map_of_surjective_injective hv i j.toAddMonoidHom hi hj (by simp)

end Module

end linearIndep

noncomputable section

section Subring

-- See #27826
@[simp]
theorem Subsemiring.mk_eq_zero {R : Type*} [Semiring R] {S : Subsemiring R} (r : R)
    (hr : r ∈ S) :
  (⟨r, hr⟩ : S) = 0 ↔ r = 0 := Subtype.ext_iff

end Subring

open Function Multiplicative Set Valuation Algebra IsLocalRing

/-
## Notation
In what follows, `F` is a function field over `Fq`, a finite field.
-/

variable {Fq F : Type*} [Field Fq] [Field F]

open Polynomial

variable (R : ValuationSubring F)
variable [Algebra Fq F] [Algebra Fq R] [IsScalarTower Fq R F]

/- Xavier: I don't think this is needed (`Valuation.IsNontrivial.exists_lt_one` is enough.)
  MI: I renamed this. It is equivalent to `Valuation.IsNontrivial.exists_lt_one ` (for fields),
  but perhaps this version is sometimes useful. -/
theorem Valuation.IsNontrivial.exists_unit_valuation_lt_one {Γ₀ : Type*}
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation F Γ₀)
    [nt : v.IsNontrivial] : ∃ y : Fˣ, v y < 1 := by
  obtain ⟨x, hx⟩ := Valuation.IsNontrivial.exists_lt_one (v := v)
  exact ⟨(Units.mk0 x (by simp_all) : Fˣ) , hx.2⟩

open ValuationRing

section IsTrivialOn

variable [R.valuation.IsTrivialOn Fq]

/-
Instead of showing that `¬ isUnit → Trans` one could show that
every (nonzero) algebraic element is a unit.

To do this, use the relation for `w` that says that `∃p, p(w) = 0` and thus
we can write `v(aₙwⁿ) = v(∑ aᵢwⁱ)` obtaining `v(aₙwⁿ) = maxᵢ v(aᵢwⁱ)` and so
`v(w)` has to be `1`.
-/
variable {R} (Fq) in
theorem Prime.IsTranscendental (y : R) (h0 : y ≠ 0) (hy : y ∈ maximalIdeal R) :
    Transcendental Fq y := by
  rw [← ValuationSubring.coe_mem_nonunits_iff, ValuationSubring.mem_nonunits_iff] at hy
  obtain ⟨y, property⟩ := y
  simp_all only [ne_eq, Transcendental]
  by_contra!
  rw [Valuation.val_lt_one_iff _ (by contrapose! h0; aesop)] at hy
  replace ha : IsAlgebraic Fq ((⟨y, property⟩ : R) : F) := IsAlgebraic.algebraMap this
  rw [← IsAlgebraic.inv_iff] at ha
  obtain ⟨p, hpnt, hp⟩ := ha
  suffices R.valuation (y⁻¹) ^ p.natDegree = 0 by simp_all
  sorry -- This will need #35979
  -- rw [← valuation_aeval_eq_valuation_X_pow_natDegree_of_one_lt_valuation_X
  --   (v := R.valuation) _ _ hv _ (by exact_mod_cast hy)] <;> simp_all

-- Note: This is never used/

-- attribute [simp ←] ValuationSubring.valuation_lt_one_iff

-- #check ValuationRing.valuation
-- #check ValuationSubring.valuation

-- open Ideal in
-- theorem Prime.IsTranscendental_exists [nt : Valuation.IsNontrivial (valuation R F)] :
--     ∃ y : R, y ∈ IsLocalRing.maximalIdeal R ∧ Transcendental Fq y := by
--   obtain ⟨a, ha1, ha2⟩ := Valuation.IsNontrivial.exists_lt_one (v := valuation R F)
--   obtain ⟨b, hb⟩ := (ValuationRing.mem_integer_iff R F a).mp
--     (by simp_all only [ne_eq, Valuation.mem_integer_iff]; order)
--   subst hb
--   simp_all only [ne_eq, ValuationSubring.algebraMap_apply, ZeroMemClass.coe_eq_zero,
--     ValuationSubring.valuation_lt_one_iff, Subtype.exists, exists_and_left]
--   obtain ⟨val, property⟩ := b
--   simp_all only
--   apply Exists.intro
--   · apply And.intro
--     · exact ha2
--     · simp_all only [exists_true_left]
--       apply Prime.IsTranscendental
--       · grind
--       · exact ValuationSubring.coe_mem_nonunits_iff.mp ha2

section Algebra

section CommRing

variable {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
variable [Algebra A B] [Algebra B C] [Algebra A C] [IsScalarTower A B C] (a : B)

open Algebra

def quotientSpanXAlgEquiv : (A[X] ⧸ Ideal.span {(X : A[X])}) ≃ₐ[A] A :=
  (Ideal.quotientEquivAlg _ _ (AlgEquiv.refl) (by simp)).trans (quotientSpanXSubCAlgEquiv (0 : A))

@[simp]
theorem quotientSpanXAlgEquiv_mk (p : A[X]) :
    quotientSpanXAlgEquiv (Ideal.Quotient.mk (Ideal.span {(X : A[X])}) p) = p.eval 0 :=
  rfl

variable {y : B}

/-
Should we do this instead? :
```
def Algebra.adjoin.gen (R : Type*) {A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (a : A) : Algebra.adjoin R {a} := ⟨a, (self_mem_adjoin_singleton R a)⟩
open Algebra.adjoin
#check gen A y
```
-/
local notation "y'" => (Subtype.mk y (self_mem_adjoin_singleton A y) : adjoin A {(y)})

-- TODO : PR
instance {A B : Type*} [CommSemiring A] [Semiring B] [Algebra A B] (x : B) :
    CoeT B x (Algebra.adjoin A {x}) where
  coe := ⟨x, (Algebra.self_mem_adjoin_singleton A x)⟩

instance {A B : Type*} [CommSemiring A] [Semiring B] [Algebra A B] (x : B) (p : Polynomial A) :
    CoeT B (p.aeval x) (Algebra.adjoin A {x}) where
  coe := ⟨(p.aeval x), (aeval_mem_adjoin_singleton A x)⟩

namespace Ideal
scoped notation:70 (priority := high) " ⟪ " x " ⟫" => (Ideal.span (singleton x))
end Ideal

variable (x : A) (p : Polynomial A)
-- #check (x : Algebra.adjoin A {x})
-- #check ((p.aeval x) : Algebra.adjoin A {x})
open Ideal



-- This will hopefully be removed.
attribute [-simp] AlgEquiv.symm_toRingEquiv Ideal.quotientEquiv_symm_apply

-- #synth Algebra A ↥(adjoin A {y})
-- #synth Semiring (A[X] ⧸ Ideal.span {(X : A[X])})
-- #synth  HasQuotient (↥(adjoin A {y})) (Ideal ↥(adjoin A {y}))

def algEquivQuotientXOfTranscendental (ht : Transcendental A y) :
    (A[X] ⧸ Ideal.span {(X : A[X])}) ≃ₐ[A] adjoin A {y} ⧸ Ideal.span {y'} :=
  Ideal.quotientEquivAlg _ _ (algEquivOfTranscendental A y ht)
  (by simp [Ideal.map_span])

def _root_.Algebra.algEquiv_adjoin_quotient_self (ht : Transcendental A y) :
    (adjoin A {y} ⧸ Ideal.span {y'}) ≃ₐ[A] A :=
  (algEquivQuotientXOfTranscendental ht).symm.trans (quotientSpanXAlgEquiv)

@[simp]
theorem Polynomial.aeval_adjoin_gen_eq (R : Type*) {A : Type*} [CommSemiring R] [Semiring A]
    [Algebra R A] {p : Polynomial R} (x : A) :
    aeval (x : Algebra.adjoin R {x}) p = (aeval x p : Algebra.adjoin R {x}) := by
  ext; simp

@[simp]
theorem adjoinTranscendentalquotientSpanXAlgEquiv_apply (ht : Transcendental A y) (p : A[X]) :
    (algEquivQuotientXOfTranscendental ht).symm
    (((p.aeval y : adjoin A {y}) : _ ⧸ ⟪(y : adjoin A {y})⟫)) = (p : A[X] ⧸ ⟪(X : A[X])⟫) :=
  (algEquivQuotientXOfTranscendental ht).injective
    (by simp [algEquivQuotientXOfTranscendental])

-- TODO : PR these
theorem Algebra.adjoin_wfDvdMonoid_of_transcendental [UniqueFactorizationMonoid A]
    (ht : Transcendental A y) : WfDvdMonoid (Algebra.adjoin A {y}) :=
  ((algEquivOfTranscendental (R := A) y ht).toMulEquiv.uniqueFactorizationMonoid
    uniqueFactorizationMonoid).toIsWellFounded

instance [UniqueFactorizationMonoid A] [ht : Fact (Transcendental A y)] :
    WfDvdMonoid (Algebra.adjoin A {y}) :=
  Algebra.adjoin_wfDvdMonoid_of_transcendental ht.out

theorem Algebra.adjoin_irreducible_gen_of_transcendental (ht : Transcendental A y)
    [IsDomain A] : Irreducible y' := by
  simpa [← MulEquiv.irreducible_iff (Transcendental.equivPolynomialAdjoin
  (R := A) y ht).toMulEquiv] using irreducible_X (R := A)

def Algebra.adjoinQuotGen (ht : Transcendental A y) :=
  (algEquiv_adjoin_quotient_self ht).toRingHom.comp (Ideal.Quotient.mk (⟪(y : adjoin A {y})⟫))

theorem Algebra.adjoinQuotGen_apply_polynomial (ht : Transcendental A y) :
    (adjoinQuotGen ht) (p.aeval y : adjoin A {y}) = p.aeval 0 := by
  simp [Algebra.adjoinQuotGen, algEquiv_adjoin_quotient_self]

theorem Algebra.adjoinQuotGen_eq_zero_iff (ht : Transcendental A y) (x : adjoin A {y}) :
    ((adjoinQuotGen ht) x = 0 ↔ (y : adjoin A {y}) ∣ x) := by
  simp only [adjoinQuotGen, (AlgEquiv.toRingEquiv_eq_coe), (RingEquiv.toRingHom_eq_coe),
    (AlgEquiv.toRingEquiv_toRingHom), (RingHom.coe_comp), (RingHom.coe_coe), (comp_apply),
    (EmbeddingLike.map_eq_zero_iff), (Quotient.eq_zero_iff_dvd)]

--set_option trace.profiler true in
theorem _root_.Algebra.Quotient_mk_comp_algEquiv_adjoin_quotient_self
    (ht : Transcendental A y) (p : A[X]) :
    (algEquiv_adjoin_quotient_self ht) ((p.aeval y : adjoin A {y}) : _ ⧸ ⟪(y : adjoin A {y})⟫) =
      p.aeval 0 := by
  simp [algEquiv_adjoin_quotient_self, (AlgEquiv.trans_apply)]
  -- Update: It is now fast with both lemmas but only with `rw`!
  /- Update2: In Oxford we figured out this is due to the fact that the DiscTree key that
    `simp` creates is different for `(name)` vs `name` as one is an `Expr` and the other
    is an identifier. However, I don't know why the key that comes from the identifier
    creates such a slowdown.-/
  -- Used to be `RingEquiv.coe_trans` (from the simp set), but DefEq takes 17 seconds on my machine!

set_option linter.unusedDecidableInType false -- TODO fix.
theorem WfDvdMonoid.multiplicity_finset [IsDomain B] [WfDvdMonoid B] (b : B) (hbI : Irreducible b)
    {ι : Type*} (s : Finset ι) (hsNe : s.Nonempty) (f : ι → B) (hNe0 : ∀ x ∈ s, f x ≠ 0)
    [∀ x, Decidable (x ∈ s)] :
    ∃ (n : ℕ), (∀ i ∈ s, b ^ n ∣ f i) ∧ ∃ j ∈ s, ¬ (b ^ (n + 1) ∣ f j) := by
  let σ : Finset ℕ := s.image (fun x ↦ if hx : x ∈ s then multiplicity b (f x) else 0)
  have hσ : σ.Nonempty := by simp [σ, Finset.image_nonempty, hsNe]
  use (σ.min' hσ)
  constructor
  · intro i hi
    apply (pow_dvd_pow _ _).trans (_ : b ^ (multiplicity b (f i)) ∣ f i) <;>
      aesop (add safe Finset.min'_le) -- can unfold this aesop to make it fast
  obtain ⟨j, hmem, hj⟩ := by simpa [σ] using Finset.min'_mem σ hσ
  use j, hmem; simp only [dite_eq_ite, ← hj, σ]; clear hj
  aesop (add safe [FiniteMultiplicity.not_pow_dvd_of_multiplicity_lt,
    FiniteMultiplicity.of_not_isUnit, Irreducible.not_isUnit]) (erase Aesop.BuiltinRules.not_intro)

theorem WfDvdMonoid.multiplicity_finsupp [IsDomain B] [WfDvdMonoid B] (b : B) (hbI : Irreducible b)
    {ι : Type*} (f : ι →₀ B) (h0 : f ≠ 0) :
    ∃ (n : ℕ), (∀ i , b ^ n ∣ f i) ∧ ∃ j ∈ f.support, ¬ (b ^ (n + 1) ∣ f j) := by
  classical
  have ⟨n, h1, h2⟩ := WfDvdMonoid.multiplicity_finset b hbI f.support (by simp [*]) f (by simp)
  use n
  refine ⟨?_, h2⟩
  intro i
  by_cases hi : i ∈ f.support
  · grind
  · aesop

set_option linter.unusedDecidableInType false -- TODO fix.
theorem WfDvdMonoid.max_power_factor_of_family [IsDomain B] [WfDvdMonoid B]
    {ι : Type*} (b : B) (hbI : Irreducible b) (s : Finset ι) (hsNe : s.Nonempty) (f : ι → B)
    (hNe0 : ∀ x ∈ s, f x ≠ 0) [∀ x, Decidable (x ∈ s)] :
    ∃ (n : ℕ) (f' : ι → B), (∀ i ∈ s, f i = b ^ n * f' i) ∧ ∃ j ∈ s, ¬ (b ∣ f' j) := by
  obtain ⟨n, h1, ⟨j, hmem, hj⟩⟩ := WfDvdMonoid.multiplicity_finset b hbI s hsNe f hNe0
  choose! f' hf using h1
  use n, f', hf, j, hmem
  replace hf := hf j hmem
  contrapose! hj
  aesop (add norm [dvd_def], safe tactic (by ring_nf))

theorem WfDvdMonoid.max_power_factor_of_family_finsupp [IsDomain B] [WfDvdMonoid B]
    {ι : Type*} (b : B) (hbI : Irreducible b) (f : ι →₀ B) (h0 : f ≠ 0) :
    ∃ (n : ℕ) (f' : ι →₀ B), f' ≠ 0 ∧ f'.support = f.support
      ∧ (∀ i, f i = b ^ n * f' i) ∧ ∃ j ∈ f'.support, ¬ (b ∣ f' j) := by
  classical
  obtain ⟨n, h1, ⟨j, hmem, hj⟩⟩ := WfDvdMonoid.multiplicity_finsupp b hbI f h0
  choose! f' hf using h1
  let F : ι →₀ B:= ⟨f.support, f', by aesop⟩
  use n, F
  refine ⟨?_, ?_, ?_⟩
  · contrapose! h0
    aesop (add norm Finsupp.ext_iff)
  · aesop
  · simp only [Finsupp.coe_mk, Finsupp.mem_support_iff, ne_eq, F]
    use hf, j
    refine ⟨by aesop, ?_⟩
    replace hf := hf j
    contrapose! hj
    aesop (add norm [dvd_def], safe tactic (by ring_nf))

end CommRing

variable {A B : Type*} [Field A] [CommRing B]
variable [Algebra A B] (a : A) (b : B)

theorem mem_singleton_of_mem_singleton_adjoin (x : Algebra.adjoin A {b})
    (hmem : x ∈ Ideal.span {(⟨b, self_mem_adjoin_singleton A b⟩ : Algebra.adjoin A {b})}) :
    ↑x ∈ (Ideal.span {b}) := by
  aesop (add norm Ideal.mem_span_singleton')


-- This is not needed but could be PRed.

-- TODO: PR or inline.
-- theorem X_dvd_iff_eq_divX_mul_X (p : A[X]) : p = p.divX * X ↔ X ∣ p := by
--   nth_rw 1 [← divX_mul_X_add p]
--   simp [X_dvd_iff]

-- theorem comap_span_singleton_eq_span_singleton [IsLocalRing B]
--     (hy : IsLocalRing.maximalIdeal B = Ideal.span {b}) :
--     Ideal.span {(⟨b, self_mem_adjoin_singleton A b⟩ : Algebra.adjoin A {b})} =
--     Ideal.comap (algebraMap (Algebra.adjoin A {b}) B) (Ideal.span {b}) := by
--   ext x
--   constructor
--   · aesop (add norm Ideal.mem_span_singleton')
--   · induction x using Algebra.adjoin_singleton_induction with
--     | f p =>
--       intro h
--       simp_all only [Ideal.mem_comap, Subalgebra.algebraMap_mk, algebraMap_self,
--         RingHom.id_apply, Ideal.mem_span_singleton]
--       use ⟨p.divX.aeval b, aeval_mem_adjoin_singleton A b⟩
--       simp only [MulMemClass.mk_mul_mk, Subtype.mk.injEq]
--       suffices haeval : p = divX p * X by nth_rw 1 [haeval]; simp [mul_comm]
--       simp only [X_dvd_iff_eq_divX_mul_X, X_dvd_iff]
--       replace h : (aeval b) p ∈ Ideal.span {b} := by rwa [Ideal.mem_span_singleton]
--       have : (aeval b) (p - C (p.coeff 0)) ∈ Ideal.span {b} := by
--         nth_rw 1 [Ideal.mem_span_singleton, ← aeval_X (R := A) b]
--         exact _root_.map_dvd _ X_dvd_sub_C
--       suffices hmem : algebraMap A B (p.coeff 0) ∈ (maximalIdeal B) by
--         rw [IsLocalRing.mem_maximalIdeal] at hmem;
--         simp_all
--       grind [Ideal.sub_mem, aeval_sub, aeval_C, sub_sub_cancel]

end Algebra

local notation "P" => (ResidueField R)

--omit [Algebra (RatFunc Fq) F] [IsScalarTower Fq (↥R) F] in
omit [Algebra Fq F] [IsScalarTower Fq (↥R) F] in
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

omit [Algebra Fq F] [IsScalarTower Fq (↥R) F] in
--omit [Algebra (RatFunc Fq) F] [IsScalarTower Fq (↥R) F] in
theorem coincide (p : Fq[X]) {y : R} (hy : IsLocalRing.maximalIdeal R = Ideal.span {y}) :
    algebraMap Fq P (p.aeval 0) = algebraMap R P (p.aeval y) :=
  coincide_explicit_quot R p hy

omit [Algebra Fq F] [IsScalarTower Fq (↥R) F] [IsTrivialOn Fq R.valuation] in
theorem coincide' (p : Fq[X]) {y : R} (hy : IsLocalRing.maximalIdeal R = Ideal.span {y}) :
    algebraMap Fq P (p.eval 0) = (Ideal.Quotient.mk (maximalIdeal ↥R)) ((aeval y) p) :=
  coincide_explicit_quot R p hy

-- theorem Subalgebra.algebraMap_apply {α R A : Type*}
--   [CommSemiring R] [CommSemiring A] [Semiring α] [Algebra R A] [Algebra A α]
--   (S : Subalgebra R A) (a : A) (ha : a ∈ S) :
--   (algebraMap S α) (⟨a,ha⟩ : S) = (algebraMap A α) a := rfl



open Algebra

open Ideal


-- set_option maxHeartbeats 0 in
-- theorem lift_LinearIndependent_family.extracted_1_7 {Fq F ι: Type*} [inst : Field Fq]
--   [inst_1 : Field F] (R : ValuationSubring F) [inst_2 : Algebra Fq F] [inst_3 : Algebra Fq ↥R]
--   [inst_4 : IsScalarTower Fq (↥R) F] [inst_5 : IsTrivialOn Fq R.valuation] (y : ↥R)
--   (b : ι → IsLocalRing.ResidueField ↥R) (hy : maximalIdeal ↥R = span {y})
-- (ht : Transcendental Fq y)
--   (e_1 : IsLocalRing.ResidueField ↥R = (↥R ⧸ maximalIdeal ↥R)) (a : ι) (q : Fq[X]) :
--   ((algEquiv_adjoin_quotient_self ht).toRingEquiv.toRingHom.comp
--   (Ideal.Quotient.mk (span {(y : adjoin Fq {y})}))).toAddMonoidHom
--       ((aeval y) q : adjoin Fq {y}) • b a =
--     (Ideal.Quotient.mk (maximalIdeal ↥R))
--       (((aeval y) q : adjoin Fq {y}) • (Quotient.out ∘ b) a) := by

--   simp only [(AlgEquiv.toRingEquiv_eq_coe), (RingEquiv.toRingHom_eq_coe),
--    (AlgEquiv.toRingEquiv_toRingHom), (RingHom.toAddMonoidHom_eq_coe), (AddMonoidHom.coe_coe),
--     (RingHom.coe_comp), (RingHom.coe_coe), (comp_apply)]
--   -- [(Quotient_mk_comp_algEquiv_adjoin_quotient_self)]
--   sorry
  -- , (smul_def),
  --         (coincide' R q hy)]

-- #exit

open scoped IntermediateField.algebraAdjoinAdjoin Algebra Ideal Quotient in
theorem lift_LinearIndependent_family1 {ι : Type*} (y : R) (h0 : y ≠ 0) (b : ι → P)
    (hy : IsLocalRing.maximalIdeal R = span {y}) (h : LinearIndependent Fq b) :
    LinearIndependent (↥(adjoin Fq {(y : F)})) ((algebraMap R F) ∘ (Quotient.out ∘ b)) := by
  have ht := Prime.IsTranscendental Fq y h0 (hy ▸ mem_span_singleton_self y)
  suffices LinearIndependent ((adjoin Fq {y})) (Quotient.out ∘ b) from
    LinearIndependent.map_of_surjective_injective this
      (algebraMap _ (adjoin Fq {(algebraMap R F) y})) (algebraMap R F).toAddMonoidHom
      (RingHom.adjoin_algebraMap_surjective y) (by simp) (fun _ _ ↦ (rfl))
  contrapose! h
  simp only [not_linearIndependent_iff_finsupp] at h ⊢
  obtain ⟨f, hf, hf0⟩ := h
  wlog hwlog : ∃ i ∈ f.support, ¬ (y : adjoin Fq {y}) ∣ f i generalizing f
  · simp only [not_and, not_exists, not_not] at hwlog
    have h0' : (y : adjoin Fq {y}) ≠ 0 := by simp [Subsemiring.mk_eq_zero y, h0]
    letI instWfDvdMonoid : WfDvdMonoid (adjoin Fq {y}) :=
        adjoin_wfDvdMonoid_of_transcendental ht
    have hIrr : Irreducible (y : adjoin Fq {y}) := adjoin_irreducible_gen_of_transcendental ht
    obtain ⟨n, f', h0f', hf'sup, hfdiv, hf'⟩ :=
      WfDvdMonoid.max_power_factor_of_family_finsupp _ hIrr f hf0
    apply this f' ?_ h0f' hf'
    have : ∀ i ∈ f'.support, f i • (Quotient.out ∘ b) i =
      (y : adjoin Fq {y}) ^ n • f' i • (Quotient.out ∘ b) i :=
      (fun i hi ↦ by simp [hfdiv i, mul_smul])
    simp only [(Finset.sum_congr hf'sup.symm this), ← Finset.smul_sum,
      smul_eq_zero (r := (y : adjoin Fq {y}) ^ n), pow_eq_zero_iff', ne_eq] at hf
    obtain ⟨h, _⟩ | h := hf <;> tauto
  · let g := (Algebra.adjoinQuotGen ht).toAddMonoidHom
    use Finsupp.mapRange.addMonoidHom g f
    constructor
    · rw [Finsupp.mapRange.addMonoidHom_sum_congr (g₁ := g) (g := fun i n ↦ n • b i) (by simp)]
      convert congrArg (Ideal.Quotient.mk (maximalIdeal R)) hf
      simp only [map_sum]
      apply (Finset.sum_congr (by simp) (fun a ha1 ↦ ?_))
      induction f a using adjoin_singleton_induction with
      | f q =>
        simp [comp_apply, g, adjoinQuotGen_apply_polynomial,
          smul_def, (coincide' R q hy)]
    obtain ⟨w, hwmem, hw⟩ := hwlog
    simp only [Finsupp.mapRange.addMonoidHom_apply, ne_eq, Finsupp.ext_iff,
      (Finsupp.mapRange_apply), Finsupp.coe_zero, Pi.zero_apply, not_forall]
    simpa [Algebra.adjoinQuotGen_eq_zero_iff, g] using ⟨w, hw⟩

-- #check IsLocalRing.ResidueField
set_option linter.style.setOption false
-- set_option maxHeartbeats 100000
-- set_option trace.profiler true in
-- attribute [local reducible] IsLocalRing.ResidueField
open scoped IntermediateField.algebraAdjoinAdjoin Algebra Quotient in
theorem lift_LinearIndependent_family {ι : Type*} (y : R) (h0 : y ≠ 0) (b : ι → P)
    (hy : IsLocalRing.maximalIdeal R = span {y}) (h : LinearIndependent Fq b) :
    ∃ b' : ι → F, LinearIndependent (IntermediateField.adjoin Fq {(y : F)}) b' := by
  use (algebraMap R F) ∘ (Quotient.out ∘ b)
  rw [← LinearIndependent.iff_fractionRing (adjoin Fq {(y : F)})
    (IntermediateField.adjoin Fq {(y : F)})]
  apply lift_LinearIndependent_family1 R y h0 _ hy h

open IntermediateField

  -- rwa [← Ideal.Quotient.eq_zero_iff_dvd, comap_span_singleton_eq_span_singleton y hy]
  -- simp only [not_linearIndependent_iff, comp_apply, ne_eq] at h
  -- obtain ⟨s, f, hf, i, hi1, hi2⟩ := h
  -- simp only [not_linearIndependent_iff, ne_eq]
  -- wlog hwlog_ne_zero : ∀ x ∈ s, f x ≠ 0 generalizing s
  -- · classical
  --   let σ : Finset ι := s.filter (fun x ↦ f x ≠ 0)
  --   exact this σ (by
  --     simp only [ne_eq, Finset.sum_filter, Classical.ite_not, σ, ← hf]
  --     exact Finset.sum_congr rfl (by simp_all))
  --     (by simp only [ne_eq, Finset.mem_filter, σ]; exact ⟨hi1, hi2⟩) (by simp [σ])
  -- use s
  -- wlog hwlog : ∃ i ∈ s, ¬ (⟨y, self_mem_adjoin_singleton Fq y⟩ : Algebra.adjoin Fq {y}) ∣ f i
  --   generalizing f
  -- · simp only [not_and, not_exists, not_not] at hwlog
  --   let y' := (⟨y, self_mem_adjoin_singleton Fq y⟩ : Algebra.adjoin Fq {y})
  --   have h0' : y' ≠ 0 := by simp [y', Subsemiring.mk_eq_zero y, h0]
  --   letI instWfDvdMonoid : WfDvdMonoid (Algebra.adjoin Fq {y}) :=
  --       (MulEquiv.uniqueFactorizationMonoid
  --         (Transcendental.equivPolynomialAdjoin (R := Fq) y ht).toMulEquiv
  --         uniqueFactorizationMonoid).toIsWellFounded
  --   have hIrr : Irreducible y' := by
  --     simpa [y', ← MulEquiv.irreducible_iff (Transcendental.equivPolynomialAdjoin
  --       (R := Fq) y ht).toMulEquiv] using irreducible_X (R := Fq)
  --   obtain ⟨n, f', hfdiv, hf'⟩ := WfDvdMonoid.max_power_factor_of_family _ hIrr s
  --     (by use i) _ hwlog_ne_zero
  --   have cancel_pow (x : ι) (hx : x ∈ s) (hf0 : f x ≠ 0) : f' x ≠ 0 := by
  --     simp only [hfdiv x hx, ne_eq, mul_eq_zero, pow_eq_zero_iff', not_or, not_and,
  --       Decidable.not_not] at hf0
  --     exact hf0.2
  --   have cancel_pow_sum : ∑ x ∈ s, f' x • Quotient.out (b x) = 0 := by
  --     have : ∀ i ∈ s, f i • Quotient.out (b i) = y' ^ n • f' i • Quotient.out (b i) :=
  --       (fun i hi ↦ by simp [hfdiv i hi, mul_smul])
  --     simp only [(Finset.sum_congr rfl this), ← Finset.smul_sum, smul_eq_zero (r := y' ^ n),
  --       pow_eq_zero_iff', ne_eq] at hf
  --     obtain ⟨h, _⟩ | h := hf <;> tauto
  --   exact this f' (cancel_pow i hi1 hi2) cancel_pow_sum
  --     (fun x hx ↦ cancel_pow x hx (hwlog_ne_zero x hx)) hf'
  -- apply Exists.intro (((Ideal.quotientEquivAlgOfEq Fq
  --   (comap_span_singleton_eq_span_singleton (A := Fq) y hy).symm).toRingEquiv.trans
  --   (Algebra.algEquiv_adjoin_quotient_self ht)) ∘
  --   Ideal.Quotient.mk (Ideal.comap (algebraMap (Algebra.adjoin Fq {y}) R) (Ideal.span {y})) ∘ f)
  -- -- Used to be `EmbeddingLike.map_eq_zero_iff` but `RingEquiv.map_eq_zero_iff` is 1 sec faster.
  -- simp only [RingEquiv.coe_trans, comp_apply, RingEquiv.map_eq_zero_iff]
  -- constructor
  -- · convert congrArg (Ideal.Quotient.mk (maximalIdeal R)) hf with e
  --   -- for speed reasons
  --   simp only [@map_sum _ _ _ _ _ _ _ RingHom.instRingHomClass.toAddMonoidHomClass]
  --   congr; ext x
  --   induction f x using Algebra.adjoin_singleton_induction with
  --   | f q =>
  --   simp only [Algebra.smul_def, AlgEquiv.toRingEquiv_eq_coe, AlgEquiv.coe_ringEquiv,
  --     Ideal.quotientEquivAlgOfEq_mk, map_mul, Ideal.Quotient.mk_algebraMap,
  --     Ideal.Quotient.mk_out, mul_eq_mul_right_iff]
  --   left
  --   simpa [@Subalgebra.algebraMap_mk _, @Ideal.Quotient.algebraMap_eq _,
  --       Quotient_mk_comp_algEquiv_adjoin_quotient_self] using coincide_explicit_quot R q hy
  -- obtain ⟨w, hwmem, hw⟩ := hwlog
  -- use w
  -- refine ⟨hwmem, ?_⟩
  -- contrapose! hw
  -- /-
  -- Note: the rewrite `rw [comap_span_singleton_eq_span_singleton y hy]` only
  -- works in one direction. -/
  -- rwa [← Ideal.Quotient.eq_zero_iff_dvd, comap_span_singleton_eq_span_singleton y hy]

theorem FunctionField.residueField_finite_aux (y : R) (h0 : y ≠ 0)
    (hy : IsLocalRing.maximalIdeal R = Ideal.span {y})
    [FiniteDimensional Fq⟮(y : F)⟯ F] :
    FiniteDimensional Fq P := by
  classical
  obtain ⟨j, ⟨b'⟩⟩ := Module.Basis.exists_basis Fq P
  have : Finite j :=
    have ⟨b₀, hb⟩ :=
      lift_LinearIndependent_family R y (ι := j) h0 b' hy (Module.Basis.linearIndependent b')
    LinearIndependent.finite hb
  exact Module.Basis.finiteDimensional_of_finite b'

variable [Algebra (RatFunc Fq) F] [IsScalarTower Fq (RatFunc Fq) F] [FunctionField Fq F]
  [IsDiscreteValuationRing R]

lemma FunctionField.residueField_finite :
    FiniteDimensional Fq P := by
  obtain ⟨y, hy⟩ := IsDiscreteValuationRing.toIsPrincipalIdealRing.principal
      (IsLocalRing.maximalIdeal R)
  have h0 : y ≠ 0 := by
    simp [← Ideal.span_singleton_eq_bot, ← Ideal.submodule_span_eq, ← hy,
      IsDiscreteValuationRing.not_a_field]
  have hyt := Prime.IsTranscendental Fq y h0 (hy ▸ Ideal.mem_span_singleton_self _)
  -- use `transcendental_iff_transcendental_val` from Mathlib.
  replace hyt := (by simpa [← transcendental_algebraMap_iff
                        (algebraMap_injective_of_field_isFractionRing R F F F)] using hyt)
  letI := finiteDimensional_of_transcendental' (Fq := Fq) (K := F) (y := y) hyt
  exact FunctionField.residueField_finite_aux _ y h0 hy

end IsTrivialOn

section Finite

variable [Algebra (RatFunc Fq) F] [IsScalarTower Fq (RatFunc Fq) F] [FunctionField Fq F]
  [IsDiscreteValuationRing ↥R]

instance FunctionField.residueField_finite_of_fintype [Finite Fq] :
    FiniteDimensional Fq (ResidueField R) :=
  FunctionField.residueField_finite _

variable (Fq)

-- TODO: State in terms of ValuativeRel?
def _root_.Valuation.degree : ℕ := Module.finrank Fq (ResidueField R)

end Finite
