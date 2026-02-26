import Mathlib.Data.Nat.Prime.Defs

-- MI: Just in case, but we should probably inline this.
theorem Nat.Prime.two_le_pow {p k : ℕ} [hp : Fact (Nat.Prime p)] (hk : k ≠ 0) :
    2 ≤ p ^ k :=
  le_trans (Nat.Prime.two_le hp.out) (Nat.le_self_pow hk p)
