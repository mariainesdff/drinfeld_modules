/-
Copyright (c) 2025 María Inés de Frutos-Fernández, Xavier Généreux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: María Inés de Frutos-Fernández, Xavier Généreux
-/
import DrinfeldModules.ForMathlib.Algebra.SkewPolynomial.Coeff
import DrinfeldModules.ForMathlib.Algebra.SkewPolynomial.Eval.Defs

/-!
# Evaluation of polynomials

This file contains results on the interaction of `Polynomial.eval` and `Polynomial.coeff`
-/

@[expose] public section

noncomputable section

open Finset SkewMonoidAlgebra

namespace SkewPolynomial

universe u v w y

variable {R : Type u} {S : Type v} {T : Type w} {ι : Type y} {a b : R} {m n : ℕ}

section Semiring

variable [Semiring R] {p q r : SkewPolynomial R}

section

variable [Semiring S] [MulSemiringAction (Multiplicative ℕ) S] (f : R →+* S) (x : S)

@[simp]
theorem eval₂_at_zero : p.eval₂ f 0 = f (coeff p 0) := by
  simp only [eval₂_eq_sum, sum_def]
  rw [← mul_one (f (p.coeff 0)), map_zero, ← pow_zero 0]
  exact Finset.sum_eq_single _ (by simp_all) (by simp_all)

@[simp]
theorem eval₂_C_X [Nontrivial R] [MulSemiringAction (Multiplicative ℕ) R] :
    eval₂ CRingHom X p = p :=
  SkewPolynomial.induction_on' p (fun p q hp hq => by simp [hp, hq]) fun n x => by
    rw [eval₂_monomial, ← smul_X_eq_monomial, CRingHom_eq_C, C_mul', phi_X]

end

section Eval

variable [MulSemiringAction (Multiplicative ℕ) R] {x : R}

theorem coeff_zero_eq_eval_zero (p : SkewPolynomial R) : coeff p 0 = p.eval 0 :=
  calc
    coeff p 0 = coeff p 0 * 0 ^ 0 := by simp
    _ = p.eval 0 := by
      symm
      rw [eval_eq_sum, sum_def, map_zero]
      exact Finset.sum_eq_single _ (fun b _ hb => by simp [zero_pow hb]) (by simp)

theorem zero_isRoot_iff_coeff_zero_eq_zero {p : SkewPolynomial R} : IsRoot p 0 ↔ p.coeff 0 = 0 := by
  rw [coeff_zero_eq_eval_zero, IsRoot]

alias ⟨coeff_zero_eq_zero_of_zero_isRoot, zero_isRoot_of_coeff_zero_eq_zero⟩ :=
  zero_isRoot_iff_coeff_zero_eq_zero

end Eval

section Map

variable [Semiring S] [Nontrivial S] [MulSemiringAction (Multiplicative ℕ) S] (f : R →+* S)

@[simp]
theorem coeff_map (n : ℕ) : coeff (p.map f) n = f (coeff p n) := by
  rw [map, eval₂_def, coeff_sum, sum_def]
  simp_all [CRingHom_eq_C]

lemma coeff_map_eq_comp (p : SkewPolynomial R) (f : R →+* S) : (p.map f).coeff = f ∘ p.coeff := by
  ext n; exact coeff_map ..

theorem map_map [Semiring T] [Nontrivial T] [MulSemiringAction (Multiplicative ℕ) T] (g : S →+* T)
    (p : SkewPolynomial R) : (p.map f).map g = p.map (g.comp f) :=
  ext (by simp [coeff_map])

@[simp]
theorem map_id [Nontrivial R] [MulSemiringAction (Multiplicative ℕ) R] : p.map (RingHom.id _) = p :=
  by simp [SkewPolynomial.ext_iff, coeff_map]

-- TODO: move
-- [Mathlib.Algebra.Algebra.Basic, Mathlib.LinearAlgebra.Finsupp.Defs]
instance Pi.mulSemiringAction {ι : Type*} (R : ι → Type*) [∀ i, Semiring (R i)]
    [∀ i, MulSemiringAction (Multiplicative ℕ) (R i)] :
    MulSemiringAction (Multiplicative ℕ) (∀ i, R i) :=
  { toDistribMulAction := inferInstance
    smul_one := by simp
    smul_mul := by simp }

/-- The polynomial ring over a finite product of rings is isomorphic to
the product of polynomial rings over individual rings. -/
def piEquiv {ι} [Finite ι] (R : ι → Type*) [∀ i, Semiring (R i)] [∀ i, Nontrivial (R i)]
  [∀ i, MulSemiringAction (Multiplicative ℕ) (R i)] :
  SkewPolynomial (∀ i, R i) ≃+ ∀ i, SkewPolynomial (R i):=
  .ofBijective (Pi.addMonoidHom fun i ↦ mapAddMonoidHom (Pi.evalRingHom R i))
    ⟨fun p q h ↦ by ext n i; simpa using congr_arg (fun p ↦ coeff (p i) n) h,
      fun p ↦ ⟨.ofFinsupp (.ofSupportFinite (fun n i ↦ coeff (p i) n) <|
        (Set.finite_iUnion fun i ↦ (p i).support.finite_toSet).subset fun n hn ↦ by
          simp only [Set.mem_iUnion, Finset.mem_coe, mem_support_iff, Function.mem_support] at hn ⊢
          contrapose! hn; exact funext hn), by ext i n; exact coeff_map _ _⟩⟩

theorem map_injective (hf : Function.Injective f) : Function.Injective (map f) := fun p q h =>
  ext fun m => hf <| by rw [← coeff_map f, ← coeff_map f, h]

theorem map_injective_iff : Function.Injective (map f) ↔ Function.Injective f :=
  ⟨fun h r r' eq ↦ by simpa using h (a₁ := C r) (a₂ := C r') (by simpa), map_injective f⟩

theorem map_surjective (hf : Function.Surjective f) : Function.Surjective (map f) := fun p =>
  p.induction_on'
    (by rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩; exact ⟨p + q, SkewPolynomial.map_add f⟩)
    fun n s ↦
    let ⟨r, hr⟩ := hf s
    ⟨monomial n r, by rw [map_monomial f, hr]⟩

theorem map_surjective_iff : Function.Surjective (map f) ↔ Function.Surjective f :=
  ⟨fun h s ↦ let ⟨p, h⟩ := h (C s); ⟨p.coeff 0, by simpa using congr(coeff $h 0)⟩, map_surjective f⟩

variable {f}

protected theorem map_eq_zero_iff [MulSemiringAction (Multiplicative ℕ) R]
    (hf : Function.Injective f) : p.map f = 0 ↔ p = 0 :=
  map_eq_zero_iff (mapAddMonoidHom f) (map_injective f hf)

protected theorem map_ne_zero_iff [MulSemiringAction (Multiplicative ℕ) R]
    (hf : Function.Injective f) : p.map f ≠ 0 ↔ p ≠ 0 :=
  (SkewPolynomial.map_eq_zero_iff hf).not

variable (f)

@[simp]
theorem mapAddMonoidHom_id [Nontrivial R] [MulSemiringAction (Multiplicative ℕ) R] :
    mapAddMonoidHom (RingHom.id R) = RingHom.id (SkewPolynomial R) :=
  AddMonoidHom.ext fun _x => map_id

@[simp]
theorem mapAddMonoidHom_comp [MulSemiringAction (Multiplicative ℕ) R] [Semiring T] [Nontrivial T]
     [MulSemiringAction (Multiplicative ℕ) T] (f : S →+* T) (g : R →+* S) :
    (mapAddMonoidHom f).comp (mapAddMonoidHom g) = mapAddMonoidHom (f.comp g) :=
  AddMonoidHom.ext <| SkewPolynomial.map_map g f

theorem eval₂_map [ MulSemiringAction (Multiplicative ℕ) R] [Semiring T] [Nontrivial T]
    [MulSemiringAction (Multiplicative ℕ) T] (g : S →+* T) (x : T) :
    (p.map f).eval₂ g x = p.eval₂ (g.comp f) x := by
  rw [eval₂_eq_eval_map, eval₂_eq_eval_map, map_map]

@[simp]
theorem eval_zero_map [MulSemiringAction (Multiplicative ℕ) R] (f : R →+* S)
    (p : SkewPolynomial R) : (p.map f).eval 0 = f (p.eval 0) := by
  simp [← coeff_zero_eq_eval_zero]

@[simp]
theorem eval_one_map [MulSemiringAction (Multiplicative ℕ) R] (f : R →+* S) (p : SkewPolynomial R) :
    (p.map f).eval 1 = f (p.eval 1) := by
  induction p using SkewPolynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n r => simp

@[simp]
theorem eval_natCast_map [MulSemiringAction (Multiplicative ℕ) R]
    (f : R →+* S) (p : SkewPolynomial R) (n : ℕ) :
    (p.map f).eval (n : S) = f (p.eval n) := by
  induction p using SkewPolynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n r => simp

@[simp]
theorem eval_intCast_map {R S : Type*} [Ring R] [Ring S] [MulSemiringAction (Multiplicative ℕ) R]
    [MulSemiringAction (Multiplicative ℕ) S] [Nontrivial S] (f : R →+* S) (p : SkewPolynomial R)
    (i : ℤ) : (p.map f).eval (i : S) = f (p.eval i) := by
  induction p using SkewPolynomial.induction_on' with
  | add p q hp hq => simp only [hp, hq, SkewPolynomial.map_add, map_add, eval_add]
  | monomial n r => simp only [map_intCast, eval_monomial, map_monomial, map_pow, map_mul]

end Map

section HomEval₂

variable [MulSemiringAction (Multiplicative ℕ) R] [Semiring S]
  [MulSemiringAction (Multiplicative ℕ) S] [Semiring T] [MulSemiringAction (Multiplicative ℕ) T]
  (f : R →+* S) (g : S →+* T) (p)

theorem hom_eval₂ [Nontrivial S] [Nontrivial T] [MulActionHomClass (S →+* T) (Multiplicative ℕ) S T]
   (x : S) : g (p.eval₂ f x) = p.eval₂ (g.comp f) (g x) := by
  rw [← eval₂_map, eval₂_at_apply, eval_map]

end HomEval₂

end Semiring

section CommSemiring

section Eval

section

variable [Semiring R] [MulSemiringAction (Multiplicative ℕ) R] {p q : SkewPolynomial R} {x : R}
  [Semiring S] [MulSemiringAction (Multiplicative ℕ) S] (f : R →+* S)

theorem eval₂_hom [Nontrivial R] [Nontrivial S] [MulActionHomClass (R →+* S) (Multiplicative ℕ) R S]
   (x : R) : p.eval₂ f (f x) = f (p.eval x) :=
  RingHom.comp_id f ▸ (hom_eval₂ p (RingHom.id R) f x).symm

end

section

variable [CommSemiring R] [MulSemiringAction (Multiplicative ℕ) R] {p q : SkewPolynomial R} {x : R}
  [CommSemiring S] (f : R →+* S)

theorem evalAddMonoidHom_zero : evalAddMonoidHom (0 : R) = constantCoeff.toAddMonoidHom :=
  DFunLike.ext _ _ fun p => p.coeff_zero_eq_eval_zero.symm

end

end Eval

section Map

theorem support_map_subset [Semiring R] [Semiring S] [Nontrivial S]
    [MulSemiringAction (Multiplicative ℕ) S] (f : R →+* S) (p : SkewPolynomial R) :
    (map f p).support ⊆ p.support := by
  intro x
  contrapose!
  simp +contextual

theorem support_map_of_injective [Semiring R] [Semiring S] [Nontrivial S]
    [MulSemiringAction (Multiplicative ℕ) S] (p : SkewPolynomial R) {f : R →+* S}
    (hf : Function.Injective f) : (map f p).support = p.support := by
  simp_rw [Finset.ext_iff, mem_support_iff, coeff_map, ← map_zero f, hf.ne_iff,
    forall_const]

variable [CommSemiring R] [MulSemiringAction (Multiplicative ℕ) R] [CommSemiring S]
  [MulSemiringAction (Multiplicative ℕ) S] (f : R →+* S)

theorem IsRoot.map [Nontrivial R] [Nontrivial S]
    [MulActionHomClass (R →+* S) (Multiplicative ℕ) R S]
    {f : R →+* S} {x : R} {p : SkewPolynomial R} (h : IsRoot p x) :
    IsRoot (p.map f) (f x) := by
  rw [IsRoot, eval_map, eval₂_hom, h.eq_zero, f.map_zero]

theorem IsRoot.of_map {R} [Ring R] [Nontrivial R] [MulSemiringAction (Multiplicative ℕ) R]
    [Nontrivial S] [MulActionHomClass (R →+* S) (Multiplicative ℕ) R S] {f : R →+* S} {x : R}
    {p : SkewPolynomial R} (h : IsRoot (p.map f) (f x))
    (hf : Function.Injective f) : IsRoot p x := by
  rwa [IsRoot, ← (injective_iff_map_eq_zero' f).mp hf, ← eval₂_hom, ← eval_map]

theorem isRoot_map_iff {R : Type*} [CommRing R] [Nontrivial R] [MulSemiringAction (Multiplicative ℕ) R]
    [Nontrivial S] [MulActionHomClass (R →+* S) (Multiplicative ℕ) R S] {f : R →+* S} {x : R} {p : SkewPolynomial R} (hf : Function.Injective f) :
    IsRoot (p.map f) (f x) ↔ IsRoot p x :=
  ⟨fun h => h.of_map hf, fun h => h.map⟩

end Map

end CommSemiring

end SkewPolynomial
