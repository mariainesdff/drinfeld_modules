/-
Copyright (c) 2026 María Inés de Frutos-Fernández, Xavier Généreux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: María Inés de Frutos-Fernández, Xavier Généreux
-/
import DrinfeldModules.Examples.DrinfeldModules.DegreeTwoPrime.Basic
import DrinfeldModules.Infrastructure.SkewPoly.SkewNF

/-!
# A Drinfeld module for the place `X² + 1` of `𝔽₃(X)`

Fix a place with monic generator `f = X² + 1` on `𝔽₃(X)`. Building on the characterization
in `Examples.CoeffRing.DegreeTwoPrime` we obtain that its coefficient ring can be written as
`A = 𝔽₃[t, w] / (w² + t² - t)`, with `t = 1/f` and `w = X/f`.
A Drinfeld `A`-module is a pair of commuting skew polynomials `Φt, Φw` satisfying the conic
relation. We give an explicit rank-one module over `𝔽₉(X)`, where `𝔽₉ = 𝔽₃(i)` with
`i² = -1`:

  `Φt = (X - i)⁹(X + i)³ τ² + 2X(X + i) τ + t`,
  `Φw = 2i(X - i)⁹(X + i)³ τ² + 2(X + i)(X² - 1) τ + w`.

We show that this does indeed define a Drinfeld module and show that it has rank 1.

See also `DrinfeldModules.Examples.DrinfeldModules.DegreeTwoPrime.F2` for a similar example
over `𝔽₂`.
-/

open Polynomial RatFunc AdjoinRoot CharP Valuation
open scoped SkewPolynomial

noncomputable section

namespace DegreeTwoPrime.F3

/-- The base field `𝔽₃`. -/
abbrev 𝔽₃ := ZMod 3

/-- The place `P = (X² + 1)` of `𝔽₃(X)`. -/
def place : DegreeTwoPrime 𝔽₃ :=
  .ofNotIsRoot (Xₚ ^ 2 + 1) (by compute_degree!) (by monicity!) (by check_roots)

lemma f_place : place.f = Xₚ ^ 2 + 1 := by simp [place]

@[simp] lemma c₀_place : place.c₀ = 1 := by simp [c₀, f_place, coeff_one]

@[simp] lemma c₁_place : place.c₁ = 0 := by simp [c₁, f_place, coeff_one]

/-- The residue field `𝔽₉ = 𝔽₃(i)` of `P`. -/
abbrev 𝔽₉ := AdjoinRoot place.f

/-- The Frobenius of `𝔽₉(X)` is `x ↦ x ^ 3 ^ 1`. -/
instance : RingFrobData 𝔽₉⟮X⟯ 3 1 := ⟨⟩

instance : Fact (Nat.card 𝔽₃ = 3 ^ 1) := ⟨by simp⟩

/-! ### The root `i` and the generators `t`, `w` inside `𝔽₉(X)` -/

/-- The square root `i` of `-1`, inside `𝔽₉(X)`. -/
abbrev i : 𝔽₉⟮X⟯ := Cᵣ (root place.f)

lemma i_sq : i ^ 2 = -1 := by
  have h₀ : mk place.f (Xₚ ^ 2 + 1) = 0 := by
    rw [← f_place]; exact mk_self
  simp only [map_add, map_pow, mk_X, map_one] at h₀
  grind [congrArg (Cᵣ : 𝔽₉ → 𝔽₉⟮X⟯) h₀]

/-- The image of `t = 1/f` in `𝔽₉(X)`. -/
@[simp] lemma algebraMap_tA : algebraMap (AdjoinRoot place.conic) 𝔽₉⟮X⟯ place.tA =
    (Xᵣ ^ 2 + 1)⁻¹ := by
  simp

/-- The image of `w = X/f` in `𝔽₉(X)`. -/
@[simp] lemma algebraMap_wA : algebraMap (AdjoinRoot place.conic) 𝔽₉⟮X⟯ place.wA =
    Xᵣ / (Xᵣ ^ 2 + 1) := by
  simp

lemma f_ne_zero : (Xᵣ ^ 2 + 1 : 𝔽₉⟮X⟯) ≠ 0 := by
  have h := (map_ne_zero_iff _ (algebraMap 𝔽₃⟮X⟯ 𝔽₉⟮X⟯).injective).mpr place.algebraMap_f_ne_zero
  simpa using h

/-! ### The Drinfeld module -/

/-- `a₁ = 2X(X + i)`, the `τ`-coefficient of `Φt`. -/
def a₁ : 𝔽₉⟮X⟯ := 2 * Xᵣ * (Xᵣ + i)

/-- `a₂ = (X - i)⁹(X + i)³`, the leading coefficient of `Φt`. -/
def a₂ : 𝔽₉⟮X⟯ := (Xᵣ - i) ^ 9 * (Xᵣ + i) ^ 3

/-- `b₁ = 2(X + i)(X² - 1)`, the `τ`-coefficient of `Φw`. -/
def b₁ : 𝔽₉⟮X⟯ := 2 * (Xᵣ + i) * (Xᵣ ^ 2 - 1)

/-- `b₂ = 2i(X - i)⁹(X + i)³ = 2i a₂`, the leading coefficient of `Φw`. -/
def b₂ : 𝔽₉⟮X⟯ := 2 * i * (Xᵣ - i) ^ 9 * (Xᵣ + i) ^ 3

lemma b₂_eq : b₂ = 2 * i * a₂ := by grind [a₂, b₂]

/-- `Φt = a₂ τ² + a₁ τ + t`, the image of the pole `t = 1/f`. -/
def Φt : SkewPolynomial 𝔽₉⟮X⟯ :=
  Cₛ a₂ * τ ^ 2 + Cₛ a₁ * τ + Cₛ (algebraMap (AdjoinRoot place.conic) _ place.tA)

/-- `Φw = b₂ τ² + b₁ τ + w`, the image of `w = X/f`. -/
def Φw : SkewPolynomial 𝔽₉⟮X⟯ :=
  Cₛ b₂ * τ ^ 2 + Cₛ b₁ * τ + Cₛ (algebraMap (AdjoinRoot place.conic) _ place.wA)

lemma commute_Φt_Φw : Commute Φt Φw := by
  simp only [Φt, Φw, algebraMap_tA, algebraMap_wA]
  skew_poly [i_sq, b₂_eq, f_ne_zero]

/-- `Φt, Φw` satisfy the circle relation `w² + t² = t` of the coefficient ring. -/
lemma conic_Φ : Φw ^ 2 + Φt ^ 2 = Φt := by
  simp only [Φt, Φw, algebraMap_tA, algebraMap_wA]
  skew_poly [i_sq, b₂_eq, f_ne_zero]

lemma a₂_ne_zero : a₂ ≠ 0 := by
  grind [a₂, RatFunc.X_sub_C_ne_zero, RatFunc.X_add_C_ne_zero]

/-- The pair `(Φt, Φw)` defines a Drinfeld module for the coefficient ring of `P`. -/
def skewPair : place.SkewPair 𝔽₉⟮X⟯ where
  Φt := Φt
  Φw := Φw
  commute := commute_Φt_Φw
  rel := by simpa using conic_Φ
  coeff_zero_Φt := by simp [Φt]
  coeff_zero_Φw := by simp [Φw]
  natDegree_pos := by rw [Φt, SkewPolynomial.natDegree_quadratic a₂_ne_zero]; exact two_pos

/-- The explicit rank-one Drinfeld module for the place `X² + 1` of `𝔽₃(X)`. -/
def φDM : DrinfeldModule (AdjoinRoot place.conic) 𝔽₉⟮X⟯ 𝔽₃ place.valuation :=
  skewPair.drinfeldModule

-- The module sends the generators `t = 1/f` and `w = X/f` of the coefficient ring to `Φt`, `Φw`.
example : φDM place.tA = Φt := skewPair.drinfeldModule_tA
example : φDM place.wA = Φw := skewPair.drinfeldModule_wA

open Algebra in
/-- The Drinfeld module `φDM` has rank one. -/
theorem rank_φDM [∀ t : 𝔽₃⟮X⟯, Module.Finite 𝔽₃[t] (integralClosure 𝔽₃[t] 𝔽₃⟮X⟯)]
    [Module.Finite 𝔽₃[coeffRing.pole 𝔽₃ place.valuation]
      (integralClosure 𝔽₃[coeffRing.pole 𝔽₃ place.valuation] 𝔽₃⟮X⟯)]
    [DecidableEq 𝔽₉⟮X⟯] : φDM.rank = 1 :=
  skewPair.rank_eq_one (SkewPolynomial.natDegree_quadratic a₂_ne_zero)

end DegreeTwoPrime.F3
