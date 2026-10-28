/-
Copyright (c) 2026 María Inés de Frutos-Fernández, Xavier Généreux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: María Inés de Frutos-Fernández, Xavier Généreux
-/
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.SkewPolynomial.Basic
import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-!
# Notation for the variables of `R[X]`, `R(X)` and `R{τ}`

The names `X` and `C` clash when opening `Polynomial`, `RatFunc` and `SkewPolynomial`.
For files that use all three, it can be convenient to have unique distinguishing notation
for each.

* `Xₚ`, `Cₚ` for `Polynomial.X`, `Polynomial.C`
* `Xᵣ`, `Cᵣ` for `RatFunc.X`, `RatFunc.C`
* `τ`, `Cₛ` for `SkewPolynomial.X`, `SkewPolynomial.C`
-/

namespace Polynomial

/-- The variable `Xₚ := Polynomial.X` of `R[X]`. -/
scoped notation:max "Xₚ" => Polynomial.X

/-- The constants `Cₚ := Polynomial.C : R →+* R[X]`. -/
scoped notation:max "Cₚ" => Polynomial.C

end Polynomial

namespace RatFunc

/-- The variable `Xᵣ := RatFunc.X` of `K(X)`. -/
scoped notation:max "Xᵣ" => RatFunc.X

/-- The constants `Cᵣ := RatFunc.C : K →+* K(X)`. -/
scoped notation:max "Cᵣ" => RatFunc.C

end RatFunc

namespace SkewPolynomial

/-- The variable `τ := SkewPolynomial.X` of `R{τ}`. -/
scoped notation:max "τ" => SkewPolynomial.X

/-- The constants `Cₛ := SkewPolynomial.C : R →+ R{τ}`. -/
scoped notation:max "Cₛ" => SkewPolynomial.C

end SkewPolynomial
