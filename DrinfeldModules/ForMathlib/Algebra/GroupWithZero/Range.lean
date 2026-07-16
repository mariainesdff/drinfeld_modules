import Mathlib.Algebra.GroupWithZero.Range

@[simp]
theorem MonoidWithZeroHom.ValueGroup₀.restrict₀_inj {A B : Type*} [MonoidWithZero A]
    [GroupWithZero B] {f : A →*₀ B} {a b : A} :
    restrict₀ f a = restrict₀ f b ↔ f a = f b := by
  simp only [restrict₀_apply]
  aesop
