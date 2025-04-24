import Mathlib

/-
We formalise here the second step of the set up in
Rosen's Number Theory in Function Field. (p.46)

That is, we show that, when `y` is transcendental over `F` then
`K/F(y)` is a finite extension. -/

noncomputable section

section WithPolynomial
/-
Here the idea is to get the following composition of maps
`F(x)[Y] → F[X][Y] → F[Y][X] → F(y)[X]`
where the first and the last map are given by something like `map (aeval x).toRingHom p`
and the middle map is `Polynomial.evalEval Y X`
-/

namespace Polynomial
open Polynomial.Bivariate Algebra

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

#check (Y : R[X][Y])

--attribute [local instance] Polynomial.algebra
abbrev aevalAeval (x y : A) (p : R[X][Y]) : A := aeval x (letI := Polynomial.algebra; aeval (C y) p)

abbrev aevalAeval' (x y : A) : R[X][Y] →ₐ[R] A :=
  ((aeval (R := A) x).restrictScalars R).comp
  (letI := Polynomial.algebra; (aeval (R := R[X]) (C y)).restrictScalars R)

def Bivariate.swap : R[X][Y] → R[X][Y] :=
  Polynomial.aevalAeval Y (C X)

def Bivariate.swapEquiv : R[X][Y] ≃ₐ[R] R[X][Y] := by
  apply AlgEquiv.ofAlgHom (aevalAeval' (Y : R[X][Y]) (C X)) (aevalAeval' (Y : R[X][Y]) (C X))
  · unfold aevalAeval'
    ext n m <;> simp
  · unfold aevalAeval'
    ext n m <;> simp

lemma swapEquiv.coe : ⇑Bivariate.swapEquiv = Bivariate.swap (R := R) := rfl

/-
Now we should have that `aeval y x p.swap = aeval x y p`. -/
theorem Bivariate.aevalAeval_swap (x y : A) (p : R[X][Y]):
    aevalAeval x y (swap p) = aevalAeval y x p := by
  unfold swap aevalAeval at *
  induction' p using Polynomial.induction_on' with p q hp hq
  · aesop
  · next n a =>
      simp_all
      induction' a using Polynomial.induction_on' with p q hp hq m b
      · aesop (add norm add_mul)
      · aesop

attribute [local instance] Polynomial.algebra in
theorem Bivariate.aveal_eq (x : A) (p : R[X][Y]) :
    aeval (C x) p = map (aeval x).toRingHom (swap p) := by
  simp only [AlgHom.toRingHom_eq_coe, swap, aevalAeval]
  induction' p using Polynomial.induction_on' with p q hp hq
  · aesop
  · next n a =>
      simp_all
      induction' a using Polynomial.induction_on' with p q hp hq m b
      · aesop (add norm add_mul)
      · aesop (add norm C_mul_X_pow_eq_monomial)

def _root_.Algebra.adjoin_singleton_eq_range_aeval_toEquiv (x : A) : (aeval (R := R) x).range ≃ₐ[R] adjoin R {x} := by
  rw [Algebra.adjoin_singleton_eq_range_aeval]

abbrev Transcendental.Equiv (x : A) (hx : Transcendental R x) :
    R[X] ≃ₐ[R] (aeval (R := R) x).range := by
  apply AlgEquiv.ofInjective _ <| transcendental_iff_injective.mp hx

theorem Transcendental.Equiv_def (x : A) (hx : Transcendental R x) (p : R[X]) :
    Transcendental.Equiv x hx p = aeval (R := R) x p := rfl

theorem Transcendental.Equiv_def' (x : A) (hx : Transcendental R x) (p : R[X]) :
    Transcendental.Equiv x hx p = (⟨aeval (R := R) x p, by simp⟩: (aeval x).range) := rfl

abbrev Transcendental.Equiv' (x : A) (hx : Transcendental R x) :
    R[X] ≃ₐ[R] adjoin R {x} := by
  apply (Equiv x hx).trans (adjoin_singleton_eq_range_aeval_toEquiv x)

@[simp]
theorem Transcendental.Equiv'_symm_monomial (x : A) (hx : Transcendental R x) (n : ℕ) (r : R) :
    (Transcendental.Equiv x hx).symm ⟨r • x ^ n, by use (monomial n r); simp [Algebra.smul_def]⟩
    = (monomial n r) := by
  apply transcendental_iff_injective.mp hx
  simp
  rw [← Transcendental.Equiv_def]
  simp [Algebra.smul_def]
  exact hx

abbrev Bivariate.instFirstEquiv (x : A) (hx : Transcendental R x) :
    R[X][Y] ≃ₐ[R] (adjoin R {x})[X] := by
  rw [Algebra.adjoin_singleton_eq_range_aeval]
  apply Polynomial.mapAlgEquiv
  exact Transcendental.Equiv x hx

abbrev Bivariate.instFirstEquiv' (x : A) (hx : Transcendental R x) :
    R[X][Y] ≃ₐ[R] (aeval (R := R) x).range [X] := by
  apply Polynomial.mapAlgEquiv
  exact Transcendental.Equiv x hx

lemma aeval_rangeRestrict (x : A) (p : R[X]) :
    (aeval x).rangeRestrict p = (⟨aeval x p, by simp⟩ : (aeval x).range) := rfl

theorem Bivariate.instFirstEquiv'_apply (x : A) (hx : Transcendental R x) (p : R[X][Y]) :
  instFirstEquiv' x hx p = mapAlgHom ((aeval x).rangeRestrict) p := rfl

attribute [local instance] Polynomial.algebra in
theorem Bivariate.instFirstEquiv'_swap'_eq_aeval (x : A) (p : R[X][Y]) (hx : Transcendental R x) :
    instFirstEquiv' x hx (swap p) = aeval (C ⟨x, by use X; simp⟩) p := by
  simp only [AlgHom.toRingHom_eq_coe, swap, aevalAeval]
  rw [Bivariate.instFirstEquiv'_apply]
  induction' p using Polynomial.induction_on' with p q hp hq
  · aesop
  · next n a =>
      simp_all
      induction' a using Polynomial.induction_on' with p q hp hq m b
      · aesop (add norm add_mul)
      · rw [aeval_rangeRestrict x X]
        simp [aeval_rangeRestrict]
        aesop (add norm C_mul_X_pow_eq_monomial)

variable {B : Type*} [CommRing B] [Algebra A B] [Algebra R B] [IsScalarTower R A B]

attribute [local instance] Polynomial.algebra in
theorem Bivariate.aeval_aeval_eq_aeval_instFirstEquiv' (x : A) (y : B)
    (hx : Transcendental R x) (p : R[X][Y]):
    aeval (algebraMap A B x) (aeval (C (⟨y, by use X; simp⟩ : (aeval (R := R) y).range)) p) = aeval y (instFirstEquiv' x hx p) := by
  unfold instFirstEquiv'
  induction' p using Polynomial.induction_on' with p q hp hq
  · aesop
  · next n a =>
      simp_all
      induction' a using Polynomial.induction_on' with p q hp hq m b
      · aesop (add norm add_mul)
      · simp_all only [aeval_monomial]
        congr
        rw [Transcendental.Equiv_def']
        simp
        rw [Subalgebra.algebraMap_eq]
        simp
        congr
        exact IsScalarTower.algebraMap_apply R A B b

/-
TODO : Ask MI about this.
I need to transport the `CommRing` instance.
Is the correct way to do this to say that if they are equal they are iso?
-/
example (x : A) (hx : Transcendental R x) (y : B) : IsAlgebraic (adjoin R {x}) y ↔
    IsAlgebraic ((aeval (R := R) x).range) y := by
  obtain this := Algebra.adjoin_singleton_eq_range_aeval R x
  refine Eq.to_iff ?_
  congr
  · rw [this]
  sorry


set_option maxHeartbeats 20000000
theorem Bivariate.alg (x : A) (y : B) (hx : Transcendental R x) (hy : Transcendental R y)
    (h : IsAlgebraic ((aeval (R := R) x).range) y) :
    IsAlgebraic ((aeval (R := R) y).range) (algebraMap A B x) := by
  obtain ⟨f,hnezero,halg⟩ := h
  unfold IsAlgebraic
  let g := (Bivariate.instFirstEquiv' x hx).symm f
  let g' := swapEquiv g
  let f' := (Bivariate.instFirstEquiv' y hy) g'
  use f'
  constructor
  · unfold f' g' g
    rw [← AlgEquiv.trans_apply, ← AlgEquiv.trans_apply]
    rw [map_ne_zero_iff]
    · exact hnezero
    · apply AlgEquiv.injective
  rw [← halg]
  clear hnezero halg
  unfold f' g'
  rw [swapEquiv.coe, Bivariate.instFirstEquiv'_swap'_eq_aeval]
  rw [Bivariate.aeval_aeval_eq_aeval_instFirstEquiv' x y hx]
  unfold g
  simp

end Polynomial
end WithPolynomial

section Direct

/-
We can do instead
`F(x)[Y] → F[X][Y] → F[X](y) = F(y)[X]`
if we can prove the last equality
-/
open Polynomial Algebra
variable {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]

attribute [local instance] Polynomial.algebra in
-- I think this is pretty much equivalent to showing `Bivariate.aevalAeval_swap`.
-- What would be interesting to show? Equality? Iso? Equality of Subalgebras?
example (y : A) :
    adjoin R[X] {C y} = (adjoin R {y})[X] := by
  sorry

end Direct
