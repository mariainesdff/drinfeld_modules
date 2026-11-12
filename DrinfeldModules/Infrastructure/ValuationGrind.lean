/-
Copyright (c) 2026 María Inés de Frutos-Fernández, Xavier Généreux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: María Inés de Frutos-Fernández, Xavier Généreux
-/
import DrinfeldModules.ForMathlib.RingTheory.Valuation.Basic

/-!
# A `grind` rule set for valuation computations

## The normal form

The rules are oriented towards a single normal form:

> a value in `Mᵐ⁰` is `exp e` for one expression `e` of the additive monoid `M`, and every
> comparison lives in `M`.

Concretely, the layers are:

* **combination** (`exp _ ⋆ exp _ ⇝ exp (_ ⋆ _)`): `exp_add`, `exp_sub`, `exp_neg`, `exp_nsmul`
  and `exp_zsmul`, all tagged `grind =_` (Note: **right-side** patern.)  The goal
  is to end up with one `exp _` expression.
* **comparison** (`exp _ ∼ exp _ ⇝ _ ∼ _`): `exp_inj`, `exp_le_exp`, `exp_lt_exp` and the four
  `_ ∼ 1` variants below, which handle `1 = exp 0`.
* **round trip** (`x ⇝ exp (log x)`): `exp_log`, instantiated whenever `log x` appears, so that
  a nonzero value whose `log` is mentioned is put in the form `exp _`.

-/

namespace WithZero

/-! ### Comparison: push `Mᵐ⁰` (in)equalities down to `M` -/

attribute [grind =] exp_inj exp_le_exp exp_lt_exp exp_eq_one exp_le_one_iff one_le_exp_iff
  exp_lt_one_iff one_lt_exp_iff
attribute [grind .] exp_ne_zero exp_pos

/-! ### `log`/`exp` Galois connection: the halves that need no `x ≠ 0` -/

attribute [grind ←] le_exp_of_log_le lt_exp_of_log_lt le_log_of_exp_le lt_log_of_exp_lt

/-! ### `log`/`exp` round trip: a nonzero `x` whose `log` appears is `exp (log x)` -/

grind_pattern exp_log => log x

/-! ### Combination: `exp _ ⋆ exp _ ⇝ exp (_ ⋆ _)` -/

attribute [grind =_] exp_add exp_nsmul exp_sub exp_neg exp_zsmul

end WithZero

namespace Valuation

/-! ### Multiplicative structure and nondegeneracy -/

attribute [grind =] map_pow map_neg map_inv map_div zero_iff ne_zero_iff

/-! ### The ultrametric inequality -/

attribute [grind ←] map_add_le map_add_lt map_sub_le map_sub_lt

grind_pattern map_add_eq_of_lt_right => v (x + y)
grind_pattern map_add_eq_of_lt_left => v (x + y)
grind_pattern map_sub_eq_of_lt_right => v (x - y)
grind_pattern map_sub_eq_of_lt_left => v (x - y)

/-! ### Applying a valuation to a relation -/

grind_pattern map_eq_of_add_eq_zero => v a, a + b

end Valuation
