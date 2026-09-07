/-
Copyright (c) 2026 María Inés de Frutos-Fernández, Xavier Généreux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: María Inés de Frutos-Fernández, Xavier Généreux
-/
import Mathlib.Data.Nat.Prime.Defs

/-! # To be removed (?) -/

-- TODO: delete?
-- MI: Just in case, but we should probably inline this.
theorem Nat.Prime.two_le_pow {p k : ℕ} [hp : Fact (Nat.Prime p)] (hk : k ≠ 0) :
    2 ≤ p ^ k :=
  le_trans (Nat.Prime.two_le hp.out) (Nat.le_self_pow hk p)
