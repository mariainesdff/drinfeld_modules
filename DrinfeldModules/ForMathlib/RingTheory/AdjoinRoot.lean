/-
Copyright (c) 2026 María Inés de Frutos-Fernández, Xavier Généreux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: María Inés de Frutos-Fernández, Xavier Généreux
-/
import Mathlib.Algebra.CharP.Algebra
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Adjoin.Field -- for Algebra.adjoin.liftSingleton'
import Mathlib.RingTheory.IsAdjoinRoot -- for AdjoinRoot.isAdjoinRootMonic_root_eq_root

/-! # Adjoining roots of polynomials -/

open Polynomial

namespace AdjoinRoot

section Ring

variable {R S : Type*} [CommRing R] {f : Polynomial R} [Ring S]

/-- Lift a ring homomorphism `i : R →+* S` to `AdjoinRoot f →+* S`.
  Unlike in `AdjoinRoot.lift`, the ring `S` is not assumed to be commutative. Instead, we require
  the weaker assumption that the image `x : S` of `root f` commutes with every element
  in `S`. -/
noncomputable def lift' (i : R →+* S) (x : S) (h : f.eval₂ i x = 0) (hc : ∀ r, Commute (i r) x) :
    AdjoinRoot f →+* S := by
  apply Ideal.Quotient.lift _ (eval₂RingHom' i x hc)
  intro g hg
  rcases Ideal.mem_span_singleton.1 hg with ⟨y, hy⟩
  simp_all [map_mul]

variable {i : R →+* S} {a : S} (h : Polynomial.eval₂ i a f = 0) (hc : ∀ r, Commute (i r) a)

theorem lift'_mk (g : Polynomial R) : (lift' i a h hc) (mk f g) = Polynomial.eval₂ i a g := rfl

theorem lift'_of {x : R} : lift' i a h hc x = i x := by
  rw [← mk_C x, lift'_mk, eval₂_C]

@[simp]
theorem lift'_root : (lift' i a h hc) (root f) = a := by
  rw [root, lift'_mk, eval₂_X]

end Ring

section Algebra

variable {R S T : Type*} [CommRing R] [CommRing S] [Ring T] [Algebra R S] [Algebra R T]
    (p : Polynomial S) (i : S →ₐ[R] T) (x : T) (h : p.eval₂ i x = 0) (hc : ∀ r, Commute (i r) x)

/-- Produce an `S`-algebra homomorphism `AdjoinRoot p →ₐ[S] T` sending `root p` to a root of
  `p` in `T`.
  Unlike in `AdjoinRoot.liftAlgHom`, the ring `T` is not assumed to be commutative. Instead,
  we require the weaker assumption that the image `x : T` of the root of `p` commutes with every
  element in `T`. -/
@[simps!]
noncomputable def liftAlgHom' : AdjoinRoot p →ₐ[R] T where
  __ :=  lift' i _ h hc
  commutes' r := by
    simp only [algebraMap_eq', OneHom.toFun_eq_coe, RingHom.coe_comp]
    erw [lift'_of h hc] --TODO: remove erw
    simp

@[simp] lemma toRingHom_liftAlgHom' :
    (liftAlgHom' p i x h hc : AdjoinRoot p →+* T) = lift' i.toRingHom _ h hc := rfl

lemma coe_liftAlgHom' : ⇑(liftAlgHom' p i x h hc) = lift' i.toRingHom _ h hc :=
  rfl

@[simp]
lemma liftAlgHom'_of (s : S) : liftAlgHom' p i x h hc (of p s) = i s := by
  simp [liftAlgHom', lift'_of h hc]

@[simp]
lemma liftAlgHom'_root : liftAlgHom' p i x h hc (root p) = x := by
  simp [liftAlgHom', lift'_root h hc]

end Algebra

theorem isAdjoinRootMonic_root_eq_root {R : Type*} [CommRing R] {f : Polynomial R} (hf : f.Monic) :
    (AdjoinRoot.isAdjoinRootMonic f hf).root = AdjoinRoot.root f := by
  simp [AdjoinRoot.isAdjoinRoot, IsAdjoinRoot.root]

section CharP

variable {R : Type*} [CommRing R] {f : R[X]}

/-- `AdjoinRoot f` has the characteristic of `R` when `f.degree ≠ 0`. -/
theorem charP_of_degree_ne_zero [IsDomain R] (hf : f.degree ≠ 0) (q : ℕ) [CharP R q] :
    CharP (AdjoinRoot f) q :=
  charP_of_injective_algebraMap (of.injective_of_degree_ne_zero hf) q

instance {K : Type*} [Field K] {g : K[X]} [hg : Fact (Irreducible g)] {q : ℕ} [CharP K q] :
    CharP (AdjoinRoot g) q :=
  charP_of_degree_ne_zero (degree_ne_of_natDegree_ne hg.out.natDegree_pos.ne') q

end CharP

end AdjoinRoot

open Algebra in
/-- Produce an algebra homomorphism `F[x] →ₐ[F] T` sending `x : S` to a root `y` of `x`'s minimal
  polynomial in `T`.
  Unlike in `Algebra.adjoin.liftSingleton`, the ring `T` is not assumed to be commutative. Instead,
  we require the weaker assumption that `y : T` commutes with every element in `T`. -/
@[simps!]
noncomputable def Algebra.adjoin.liftSingleton' (F : Type*) [Field F] {S T : Type*}
    [CommRing S] [Ring T] [Algebra F S] [Algebra F T] (i : F →ₐ[F] T) (x : S) (y : T)
    (h : eval₂ i y (minpoly F x) = 0) (hc : ∀ r, Commute (i r) y) :
    F[x] →ₐ[F] T :=
  (AdjoinRoot.liftAlgHom' (minpoly F x) i y h hc).comp
    (AlgEquiv.adjoinSingletonEquivAdjoinRootMinpoly F x).toAlgHom
