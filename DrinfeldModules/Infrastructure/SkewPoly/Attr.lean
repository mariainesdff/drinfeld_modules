/-
Copyright (c) 2026 María Inés de Frutos-Fernández, Xavier Généreux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: María Inés de Frutos-Fernández, Xavier Généreux
-/
import Mathlib.Init
import Lean.Meta.Tactic.Simp

/-!
# The `skew_twist` simp set

The simp set driving twist normalization inside the `skew_poly_nf`/`skew_coeffs`/`skew_poly`
tactics (see `DrinfeldModules.Infrastructure.SkewPoly.SkewNF`). It has two layers, ordered by
priority:

* structural rules (high priority): first do semiring hom axioms.
  (distribute with `+`, `*`, `^`, `0`, `1`)
* unfolding rules (low priority): e.g `φ c = c ^ p ^ k` (`SkewNF.φ_frob`).

The priority split makes the rewrite system confluent: distribution always beats unfolding,
so `φ (a + b)` normalizes to `φ a + φ b` (and, for Frobenius, on to `a ^ q + b ^ q`), never
to the stuck form `(a + b) ^ q`.

-/

register_simp_attr skew_twist
