/-
Copyright (c) 2026 María Inés de Frutos-Fernández, Xavier Généreux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: María Inés de Frutos-Fernández, Xavier Généreux
-/
import DrinfeldModules.Examples.DrinfeldModules.DegreeTwoPrime.Basic
import DrinfeldModules.Infrastructure.SkewPoly.SkewNF

/-!
# A Drinfeld module for the place `X² + X + 1` of `𝔽₂(X)`

Fix a place with monic generator `f = X² + X + 1` on `𝔽₂(X)`. Building on the characterization
in `Examples.CoeffRing.DegreeTwoPrime` we obtain that its coefficient ring can be written as
`A = 𝔽₂[t, w] / (w² + tw + t² - t)`, with `t = 1/f` and `w = X/f`.
A Drinfeld `A`-module is a pair of commuting skew polynomials `Φt, Φw` satisfying the conic
relation. We give an explicit rank-one module over `𝔽₄(X)`, where `𝔽₄ = 𝔽₂(ω)` with
`ω² + ω + 1 = 0`:

  `Φt = (X + ω²)²(X + ω)⁴ τ² + (X + ω²) τ + t`,
  `Φw = ω²(X + ω²)²(X + ω)⁴ τ² + (X + 1)(X + ω²) τ + w`.

We show that this does indeed define a Drinfeld module and show that it has rank 1.

See also `DrinfeldModules.Examples.DrinfeldModules.DegreeTwoPrime.F3` for a similar example
over `𝔽₃`.
-/

open Polynomial RatFunc AdjoinRoot CharP Valuation
open scoped SkewPolynomial

noncomputable section

namespace DegreeTwoPrime.F2

/-- The base field `𝔽₂`. -/
abbrev 𝔽₂ := ZMod 2

/-- The place `P = (X² + X + 1)` of `𝔽₂(X)`. -/
def place : DegreeTwoPrime 𝔽₂ :=
  .ofNotIsRoot (Xₚ ^ 2 + Xₚ + 1) (by compute_degree!) (by monicity!) (by check_roots)

lemma f_place : place.f = Xₚ ^ 2 + Xₚ + 1 := by simp [place]

@[simp] lemma c₀_place : place.c₀ = 1 := by
  simp [c₀, f_place, coeff_X, coeff_one]

@[simp] lemma c₁_place : place.c₁ = 1 := by
  simp [c₁, f_place, coeff_X, coeff_one]

/-- The residue field `𝔽₄ = 𝔽₂(ω)` of `P`. -/
abbrev 𝔽₄ := AdjoinRoot place.f

/-- The Frobenius of `𝔽₄(X)` is `x ↦ x ^ 2 ^ 1`. -/
instance : RingFrobData 𝔽₄⟮X⟯ 2 1 := ⟨⟩

instance : Fact (Nat.card 𝔽₂ = 2 ^ 1) := ⟨by simp⟩

lemma two_eq_zero : (2 : 𝔽₄⟮X⟯) = 0 := ofNat_eq_zero 𝔽₄⟮X⟯ 2

/-! ### The root `ω` and the generators `t`, `w` inside `𝔽₄(X)` -/

/-- The root `ω` of `X² + X + 1`, inside `𝔽₄(X)` (an `abbrev`, so that lemmas about `Cᵣ`
apply to it). -/
abbrev ω : 𝔽₄⟮X⟯ := Cᵣ (root place.f)

lemma ω_sq : ω ^ 2 = ω + 1 := by
  have h₀ : mk place.f (Xₚ ^ 2 + Xₚ + 1) = 0 := by
    rw [← f_place]; exact mk_self
  simp only [map_add, map_pow, mk_X, map_one] at h₀
  grind [congrArg (Cᵣ : 𝔽₄ → 𝔽₄⟮X⟯) h₀, two_eq_zero]

/-- The image of `t = 1/f` in `𝔽₄(X)`. -/
@[simp] lemma algebraMap_tA : algebraMap (AdjoinRoot place.conic) 𝔽₄⟮X⟯ place.tA =
    (Xᵣ ^ 2 + Xᵣ + 1)⁻¹ := by
  simp

/-- The image of `w = X/f` in `𝔽₄(X)`. -/
@[simp] lemma algebraMap_wA : algebraMap (AdjoinRoot place.conic) 𝔽₄⟮X⟯ place.wA =
    Xᵣ / (Xᵣ ^ 2 + Xᵣ + 1) := by
  simp

lemma f_ne_zero : (Xᵣ ^ 2 + Xᵣ + 1 : 𝔽₄⟮X⟯) ≠ 0 := by
  have h := (map_ne_zero_iff _ (algebraMap 𝔽₂⟮X⟯ 𝔽₄⟮X⟯).injective).mpr place.algebraMap_f_ne_zero
  simpa using h

/-! ### The Drinfeld module -/

/-- `a₁ = X + ω²`, the `τ`-coefficient of `Φt`. -/
def a₁ : 𝔽₄⟮X⟯ := Xᵣ + ω ^ 2

/-- `a₂ = (X + ω²)²(X + ω)⁴`, the leading coefficient of `Φt`. -/
def a₂ : 𝔽₄⟮X⟯ := (Xᵣ + ω ^ 2) ^ 2 * (Xᵣ + ω) ^ 4

/-- `b₁ = (X + 1)(X + ω²)`, the `τ`-coefficient of `Φw`. -/
def b₁ : 𝔽₄⟮X⟯ := (Xᵣ + 1) * (Xᵣ + ω ^ 2)

/-- `b₂ = ω²(X + ω²)²(X + ω)⁴ = ω² a₂`, the leading coefficient of `Φw`. -/
def b₂ : 𝔽₄⟮X⟯ := ω ^ 2 * (Xᵣ + ω ^ 2) ^ 2 * (Xᵣ + ω) ^ 4

lemma b₂_eq : b₂ = ω ^ 2 * a₂ := by grind [a₂, b₂]

/-- `Φt = a₂ τ² + a₁ τ + t`, the image of the pole `t = 1/f`. -/
def Φt : SkewPolynomial 𝔽₄⟮X⟯ :=
  Cₛ a₂ * τ ^ 2 + Cₛ a₁ * τ + Cₛ (algebraMap (AdjoinRoot place.conic) _ place.tA)

/-- `Φw = b₂ τ² + b₁ τ + w`, the image of `w = X/f`. -/
def Φw : SkewPolynomial 𝔽₄⟮X⟯ :=
  Cₛ b₂ * τ ^ 2 + Cₛ b₁ * τ + Cₛ (algebraMap (AdjoinRoot place.conic) _ place.wA)

lemma commute_Φt_Φw : Commute Φt Φw := by
  simp only [Φt, Φw, algebraMap_tA, algebraMap_wA]
  skew_poly [ω_sq, b₂_eq, f_ne_zero]

/-- `Φt, Φw` satisfy the conic relation `w² + tw + t² = t` of the coefficient ring. -/
lemma conic_Φ : Φw ^ 2 + Φt * Φw + Φt ^ 2 = Φt := by
  simp only [Φt, Φw, algebraMap_tA, algebraMap_wA]
  skew_poly [ω_sq, b₂_eq, f_ne_zero]

lemma X_add_ω_ne_zero : Xᵣ + ω ≠ 0 := X_add_C_ne_zero (root place.f)

lemma X_add_ω_sq_ne_zero : Xᵣ + ω ^ 2 ≠ 0 := by
  grind [RatFunc.X_add_C_ne_zero (root place.f ^ 2)]

lemma a₂_ne_zero : a₂ ≠ 0 := by
  grind [a₂, X_add_ω_sq_ne_zero, X_add_ω_ne_zero]

/-- The pair `(Φt, Φw)` defines a Drinfeld module for the coefficient ring of `P`. -/
def skewPair : place.SkewPair 𝔽₄⟮X⟯ where
  Φt := Φt
  Φw := Φw
  commute := commute_Φt_Φw
  rel := by simpa using conic_Φ
  coeff_zero_Φt := by simp [Φt]
  coeff_zero_Φw := by simp [Φw]
  natDegree_pos := by rw [Φt, SkewPolynomial.natDegree_quadratic a₂_ne_zero]; exact two_pos

/-- The explicit rank-one Drinfeld module for the place `X² + X + 1` of `𝔽₂(X)`. -/
def φDM : DrinfeldModule (AdjoinRoot place.conic) 𝔽₄⟮X⟯ 𝔽₂ place.valuation :=
  skewPair.drinfeldModule

-- The module sends the generators `t = 1/f` and `w = X/f` of the coefficient ring to `Φt`, `Φw`.
example : φDM place.tA = Φt := skewPair.drinfeldModule_tA
example : φDM place.wA = Φw := skewPair.drinfeldModule_wA

open Algebra in
/-- The Drinfeld module `φDM` has rank one. -/
theorem rank_φDM [∀ t : 𝔽₂⟮X⟯, Module.Finite 𝔽₂[t] (integralClosure 𝔽₂[t] 𝔽₂⟮X⟯)]
    [Module.Finite 𝔽₂[coeffRing.pole 𝔽₂ place.valuation]
      (integralClosure 𝔽₂[coeffRing.pole 𝔽₂ place.valuation] 𝔽₂⟮X⟯)]
    [DecidableEq 𝔽₄⟮X⟯] : φDM.rank = 1 :=
  skewPair.rank_eq_one (SkewPolynomial.natDegree_quadratic a₂_ne_zero)

end DegreeTwoPrime.F2
