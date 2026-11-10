/-
Copyright (c) 2026 María Inés de Frutos-Fernández, Xavier Généreux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: María Inés de Frutos-Fernández, Xavier Généreux
-/
import DrinfeldModules.Examples.CoeffRing.DegreeTwoPrime
import DrinfeldModules.Examples.DrinfeldModules.AdicPlace
import DrinfeldModules.ForMathlib.Algebra.SkewPolynomial.AlgebraMap
import DrinfeldModules.ForMathlib.Algebra.SkewPolynomial.Degree.SmallDegree

/-!
# Drinfeld modules for a prime of degree two of `k[X]`

Let `P` be a prime of degree two of `k[X]` with generator `f = X² + c₁ X + c₀`. In
`DrinfeldModules.Examples.CoeffRing.DegreeTwoPrime`, we show that the ring `A := k[T][W] / (conic)`
is a coefficient ring for `v_P`.

Now, consider the structure map `γ : A →+* K`. A Drinfeld `A`-module over `K` is a pair of
commuting skew polynomials `Φt, Φw` satisfying the conic relation and having resp. constant terms
`γ t`, `γ w`.

## Main definitions

* `DegreeTwoPrime.SkewPair`: a structure bundling the data of a Drinfeld module
  over `k[T][W] / (conic)`. It contains the images of `T` and `W`, `Φt` and `Φw` as well as
  the conditions these must fulfill: they commute and satisfy the `conic` relation.
  Then, `SkewPair.drinfeldModule` is the Drinfeld module it defines.
-/

open scoped Polynomial.Bivariate SkewPolynomial

noncomputable section

universe u

open Polynomial RatFunc IsDedekindDomain HeightOneSpectrum WithZero AdjoinRoot Finset Ideal AlgEquiv
  Algebra Subalgebra Valuation

namespace DegreeTwoPrime

variable {k : Type u} [Field k] [DecidableEq k] (p : DegreeTwoPrime k)

/-! ### Drinfeld modules from a pair of skew polynomials -/

section DrinfeldModule

variable [Finite k] {q e : ℕ} [Fact q.Prime] [Fact (Nat.card k = q ^ e)]
  (K : Type u) [Field K] [CharP K q] [RingFrobData K q e] [Algebra k K]
  [Algebra (AdjoinRoot p.conic) K]

/-- The data of a Drinfeld module for `A = k[T][W] / (conic)` over the `A`-algebra `K`: a
pair of skew polynomials realizing the generators `t`, `w`, i.e. commuting, satisfying the conic
relation `Φw² + c₁ Φt Φw + c₀ Φt² = Φt` and having the constant terms `γ tA`, `γ wA` for the
structure map `γ : A → K`; `Φt` is not a constant.  (`K` may have generic or special
`A`-characteristic: nothing requires `γ` to be injective.) -/
structure SkewPair where
  /-- The image of `t`. -/
  Φt : SkewPolynomial K
  /-- The image of `w`. -/
  Φw : SkewPolynomial K
  commute : Commute Φt Φw
  rel : Φw ^ 2 + p.c₁ • (Φt * Φw) + p.c₀ • Φt ^ 2 = Φt
  coeff_zero_Φt : Φt.coeff 0 = algebraMap (AdjoinRoot p.conic) K p.tA
  coeff_zero_Φw : Φw.coeff 0 = algebraMap (AdjoinRoot p.conic) K p.wA
  natDegree_pos : 0 < Φt.natDegree

namespace SkewPair

variable {p K} (φ : p.SkewPair K)

lemma commute_aeval (g : k[X]) : Commute (aeval φ.Φt g) φ.Φw :=
  (commute_of_mem_adjoin_singleton_of_commute (aeval_mem_adjoin_singleton k _)
    φ.commute.symm).symm

lemma eval₂_conic :
    p.conic.eval₂ ((aeval φ.Φt).toRingHom : k[X] →+* SkewPolynomial K) φ.Φw = 0 := by
  simp [conic, ← add_sub_assoc, φ.rel]

/-- The structure map, `T ↦ Φt`, `W ↦ Φw`. -/
def liftAlgHom : AdjoinRoot p.conic →ₐ[k] SkewPolynomial K :=
  liftAlgHom' p.conic (aeval φ.Φt) φ.Φw φ.eval₂_conic φ.commute_aeval

@[simp] lemma liftAlgHom_of (g : k[X]) : φ.liftAlgHom (of p.conic g) = aeval φ.Φt g :=
  liftAlgHom'_of p.conic (aeval φ.Φt) φ.Φw φ.eval₂_conic φ.commute_aeval g

@[simp] lemma liftAlgHom_root : φ.liftAlgHom (root p.conic) = φ.Φw :=
  liftAlgHom'_root p.conic (aeval φ.Φt) φ.Φw φ.eval₂_conic φ.commute_aeval

variable [IsScalarTower k (AdjoinRoot p.conic) K]

@[simp] lemma coeff_zero_aeval (g : k[X]) :
    (aeval φ.Φt g).coeff 0 = algebraMap (AdjoinRoot p.conic) K (of p.conic g) :=
  DFunLike.congr_fun (ringHom_ext
    (f := SkewPolynomial.constantCoeff.comp (aeval φ.Φt).toRingHom)
    (g := (algebraMap (AdjoinRoot p.conic) K).comp (of p.conic))
    (fun c ↦ by simp [SkewPolynomial.algebraMap_apply,
      IsScalarTower.algebraMap_apply k (AdjoinRoot p.conic) K, AdjoinRoot.algebraMap_eq'])
    (by simp [φ.coeff_zero_Φt])) g

@[simp] lemma coeff_zero_liftAlgHom (z : AdjoinRoot p.conic) :
    (φ.liftAlgHom z).coeff 0 = algebraMap (AdjoinRoot p.conic) K z := by
  obtain ⟨g₀, g₁, rfl⟩ := p.exists_eq_of_add_of_mul_root z
  simp [SkewPolynomial.coeff_add, SkewPolynomial.mul_coeff_zero, φ.coeff_zero_aeval,
    φ.coeff_zero_Φw]

/-- The Drinfeld module defined by the pair `(Φt, Φw)`. -/
def drinfeldModule : DrinfeldModule (AdjoinRoot p.conic) K k p.valuation where
  toAlgHom := φ.liftAlgHom
  coeff_zero' := by aesop
  nontrivial h := φ.natDegree_pos.ne' <| by
    have hC : φ.Φt = Cₛ (φ.Φt.coeff 0) := by
      simpa [← φ.coeff_zero_liftAlgHom] using congrFun h p.tA
    rw [hC, SkewPolynomial.natDegree_C]

@[simp] lemma drinfeldModule_apply (z : AdjoinRoot p.conic) :
    φ.drinfeldModule z = φ.liftAlgHom z := rfl

/-- The image of the pole `1 / f = t` is `Φt`. -/
lemma drinfeldModule_tA : φ.drinfeldModule p.tA = φ.Φt := by simp

/-- The image of `w = X / f` is `Φw`. -/
lemma drinfeldModule_wA : φ.drinfeldModule p.wA = φ.Φw := by simp

variable [∀ t : k⟮X⟯,
    Module.Finite (adjoin k {t}) (integralClosure (adjoin k {t}) k⟮X⟯)]
  [Module.Finite (adjoin k {coeffRing.pole k p.valuation})
    (integralClosure (adjoin k {coeffRing.pole k p.valuation}) k⟮X⟯)]
  [DecidableEq K]

/-- The τ-degree of `Φt`, the image of the pole, is `2 · rank`. -/
lemma natDegree_Φt_eq_rank : φ.Φt.natDegree = 2 * φ.drinfeldModule.rank := by
  rw [← φ.drinfeldModule_tA, DrinfeldModule.natDegree_apply_eq_rank_mul_natDegree _ _ (by simp [t]),
    monicGenerator_toHeightOneSpectrum, p.natDegree_eq_two, mul_comm]

/-- The Drinfeld module has rank one as soon as `Φt`, the image of the pole, has τ-degree two. -/
theorem rank_eq_one (h : φ.Φt.natDegree = 2) : φ.drinfeldModule.rank = 1 := by
  grind [φ.natDegree_Φt_eq_rank]

end SkewPair

end DrinfeldModule

/-! ### The rational function field of the residue field

The coefficient field of the explicit examples is `κ(X)`, where `κ = k[X]/(f)` is the residue
field of the place, and the structure map `k(X) → κ(X)` is the base change along `k ⊆ κ`; the
images of `t = 1/f` and `w = X/f` are `1/f` and `X/f` with `f` read in `κ[X]`. -/

/-- The structure map `k(X) → κ(X)`, the base change along `k ⊆ κ`.  (Do not enable
`Polynomial.algebra` locally: `liftAlgebra` would then provide a competing instance.) -/
instance : Algebra k⟮X⟯ (AdjoinRoot p.f)⟮X⟯ := (RatFunc.mapAlg k (AdjoinRoot p.f)).toAlgebra

instance : IsScalarTower k k⟮X⟯ (AdjoinRoot p.f)⟮X⟯ :=
  .of_algebraMap_eq fun c ↦ ((RatFunc.mapAlg k (AdjoinRoot p.f)).commutes c).symm

@[simp] lemma algebraMap_algebraMap_f :
    algebraMap k⟮X⟯ (AdjoinRoot p.f)⟮X⟯ (algebraMap k[X] k⟮X⟯ p.f) =
      Xᵣ ^ 2 + Cᵣ (algebraMap k _ p.c₁) * Xᵣ + Cᵣ (algebraMap k _ p.c₀) := by
  simp [p.algebraMap_f_eq, RingHom.algebraMap_toAlgebra]

/-- The structure map `k[T][W] / (conic) → κ(X)`, through `k(X)`. -/
instance : Algebra (AdjoinRoot p.conic) (AdjoinRoot p.f)⟮X⟯ :=
  ((algebraMap k⟮X⟯ (AdjoinRoot p.f)⟮X⟯).comp (algebraMap (AdjoinRoot p.conic) k⟮X⟯)).toAlgebra

instance : IsScalarTower (AdjoinRoot p.conic) k⟮X⟯ (AdjoinRoot p.f)⟮X⟯ :=
  .of_algebraMap_eq fun _ ↦ rfl

instance : IsScalarTower k (AdjoinRoot p.conic) (AdjoinRoot p.f)⟮X⟯ :=
  .of_algebraMap_eq fun c ↦ by
    rw [IsScalarTower.algebraMap_apply (AdjoinRoot p.conic) k⟮X⟯,
      ← IsScalarTower.algebraMap_apply k, ← IsScalarTower.algebraMap_apply k]

@[simp] lemma algebraMap_tA : algebraMap (AdjoinRoot p.conic) (AdjoinRoot p.f)⟮X⟯ p.tA =
    (Xᵣ ^ 2 + Cᵣ (algebraMap k _ p.c₁) * Xᵣ + Cᵣ (algebraMap k _ p.c₀))⁻¹ := by
  simp [RingHom.algebraMap_toAlgebra, t, p.algebraMap_f_eq]

@[simp] lemma algebraMap_wA : algebraMap (AdjoinRoot p.conic) (AdjoinRoot p.f)⟮X⟯ p.wA =
    Xᵣ / (Xᵣ ^ 2 + Cᵣ (algebraMap k _ p.c₁) * Xᵣ + Cᵣ (algebraMap k _ p.c₀)) := by
  simp [RingHom.algebraMap_toAlgebra, w, p.algebraMap_f_eq]

end DegreeTwoPrime

end
