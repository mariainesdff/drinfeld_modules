/-
Copyright (c) 2024 María Inés de Frutos Fernández. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: María Inés de Frutos Fernández, Xavier Généreux
-/
import Mathlib.Algebra.SkewMonoidAlgebra.Basic
import Mathlib.Algebra.Algebra.Equiv
import Mathlib.Algebra.Algebra.NonUnitalHom
import Mathlib.Data.Finsupp.Basic
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.Logic.Function.Basic
import Mathlib.Algebra.Group.Pointwise.Finset.Basic -- Note: this is needed for the support



set_option autoImplicit false -- DO NOT DELETE BEFORE PRing


/-!

This file presents a skewed version of `Mathlib.Algebra.MonoidAlgebra.Basic`.

We define `SkewMonoidAlgebra k G` attached with a skewed convolution product.
Here, the product of two elements `f g : SkewMonoidAlgebra k G` is the finitely supported
function whose value at `a` is the sum of `f x * (x • g y)` over all pairs `x, y`
such that `x * y = a`.

The associativity of the skewed multiplication depends on the `[MulSemiringAction G k]` instance.
In particular, this means that unlike in `Mathlib.Algebra.MonoidAlgebra.Basic`, `G` will
need to be a monoid for most of our uses.

TODO: Add lemmas that show `IsSMulRegular.skewMonoidAlgebra` and
`IsSMulRegular.skewMonoidAlgebra_iff` as a consequence of
`SkewMonoidAlgebra.Module.free` and that this property is preserved under
a LinearEquiv. (See #10541 for discussion)
-/

namespace Function
namespace Injective

variable {M₁ : Type*} {M₂ : Type*} [Mul M₁]

/-- A type endowed with `*` has left cancellative multiplication, if it admits
an injective map that preserves `*` to a type with left cancellative multiplication.
See note [reducible non-instances]. -/
@[to_additive isLeftCancelAdd "A type endowed with `+` has left
cancellative addition, if it admits an injective map that preserves `+` to a type with
left cancellative addition."]
theorem isLeftCancelMul [Mul M₂] [IsLeftCancelMul M₂]
    (f : M₁ → M₂) (hf : Injective f) (mul : ∀ x y, f (x * y) = f x * f y) : IsLeftCancelMul M₁ :=
  { mul_left_cancel x y z H := hf <| (mul_right_inj (f x)).1 <| by rw [← mul, ← mul, H] }

/-- A type endowed with `*` has right cancellative multiplication, if it admits
an injective map that preserves `*` to a type with right cancellative multiplication.
See note [reducible non-instances]. -/
@[to_additive isRightCancelAdd "A type endowed with `+` has right
cancellative addition, if it admits an injective map that preserves `+` to a type with
right cancellative addition."]
theorem isRightCancelMul [Mul M₂] [IsRightCancelMul M₂]
    (f : M₁ → M₂) (hf : Injective f) (mul : ∀ x y, f (x * y) = f x * f y) : IsRightCancelMul M₁ :=
  { mul_right_cancel x y z H := hf <| (mul_left_inj (f y)).1 <| by rw [← mul, ← mul, H] }

/-- A type endowed with `*` has cancellative multiplication, if it admits an injective map that
preserves `*` to a type with cancellative multiplication. See note [reducible non-instances]. -/
@[to_additive isCancelAdd "A type endowed with `+` has
cancellative addition, if it admits an injective map that preserves `+` to a type with
cancellative addition."]
theorem isCancelMul [Mul M₂] [IsCancelMul M₂]
    (f : M₁ → M₂) (hf : Injective f) (mul : ∀ x y, f (x * y) = f x * f y) : IsCancelMul M₁ :=
  { hf.isLeftCancelMul f mul, hf.isRightCancelMul f mul with }

end Injective
end Function

noncomputable section

open Function hiding Commute
namespace SkewMonoidAlgebra

universe u₁ u₂

variable {k : Type u₁} {G : Type u₂} {H : Type*} {R : Type*}

section AddCommMonoid

variable [AddCommMonoid k]

instance isCancelAdd [IsCancelAdd k] : IsCancelAdd (SkewMonoidAlgebra k G) :=
  Function.Injective.isCancelAdd toFinsupp toFinsupp_injective toFinsupp_add

section Single

theorem toFinsupp_single' : single = (fun (a : G) (b : k) ↦ ofFinsupp (Finsupp.single a b)) := rfl

theorem single_left_inj {a a' : G} {b : k} (h : b ≠ 0) : single a b = single a' b ↔ a = a' := by
  rw [← toFinsupp_inj]
  exact Finsupp.single_left_inj h

end Single

end AddCommMonoid

section MiscTheorems

variable [Semiring k]

theorem coeff_mul [DecidableEq G] [Monoid G] [MulSemiringAction G k] (f g : SkewMonoidAlgebra k G)
    (x : G) : (f * g).coeff x = f.sum fun a₁ b₁ => g.sum fun a₂ b₂ =>
      if a₁ * a₂ = x then b₁ * a₁ • b₂ else 0 := by
  rw [mul_def, coeff_sum]; congr; ext
  rw [coeff_sum]; congr; ext
  exact coeff_single_apply

/-Note : This might need to be moved to a `support` file like for `MonoidAlgebra`-/

open BigOperators

theorem coeff_mul_antidiagonal [Monoid G] (f g : SkewMonoidAlgebra k G) [MulSemiringAction G k]
    (x : G) (s : Finset (G × G)) (hs : ∀ {p : G × G}, p ∈ s ↔ p.1 * p.2 = x) :
    (f * g).coeff x = ∑ p ∈ s, f.coeff p.1 * p.1 • g.coeff p.2 := by
  classical
  let F : G × G → k := fun p => if p.1 * p.2 = x then f.coeff p.1 * p.1 • g.coeff p.2 else 0
  calc
    (f * g).coeff x = ∑ a₁ ∈ f.support, ∑ a₂ ∈ g.support, F (a₁, a₂) := coeff_mul f g x
    _ = ∑ p ∈ f.support ×ˢ g.support, F p := by rw [← Finset.sum_product _ _ _]
    _ = ∑ p ∈ (f.support ×ˢ g.support).filter fun p : G × G => p.1 * p.2 = x,
      f.coeff p.1 * p.1 • g.coeff p.2 := (Finset.sum_filter _ _).symm
    _ = ∑ p ∈ s.filter fun p : G × G => p.1 ∈ f.support ∧ p.2 ∈ g.support,
      f.coeff p.1 * p.1 • g.coeff p.2 :=
      (Finset.sum_congr (by ext; simp [Finset.mem_filter, Finset.mem_product, hs, and_comm])
        fun _ _ => rfl)
    _ = ∑ p ∈ s, f.coeff p.1 * p.1 • g.coeff p.2 :=
      Finset.sum_subset (Finset.filter_subset _ _) fun p hps hp => by
        simp only [Finset.mem_filter, mem_support_iff, not_and, Classical.not_not] at hp ⊢
        by_cases h1 : f.coeff p.1 = 0
        · rw [h1, zero_mul]
        · rw [hp hps h1, smul_zero, mul_zero]



variable (k G)


variable {k} {G}

theorem coeff_mul_single_aux [Monoid G] [MulSemiringAction G k] (f : SkewMonoidAlgebra k G) {r : k}
    {x y z : G} (H : ∀ a, a * x = z ↔ a = y) : (f * single x r).coeff z = f.coeff y * y • r := by
  classical
  have A : ∀ a₁ b₁, ((single x r).sum fun a₂ b₂ => ite (a₁ * a₂ = z) (b₁ * a₁ • b₂) 0) =
      ite (a₁ * x = z) (b₁ * a₁ • r) 0 :=
    fun a₁ b₁ => sum_single_index <| by simp
  calc
    (HMul.hMul (β := SkewMonoidAlgebra k G) f (single x r)).coeff z =
        sum f fun a b => if a = y then b * y • r else 0 := by simp [coeff_mul, A, H, sum_ite_eq']
    _ = if y ∈ f.support then f.coeff y * y • r else 0 := (f.support.sum_ite_eq' _ _)
    _ = f.coeff y * y • r := by
      split_ifs with h <;> simp [support] at h <;> simp [h]

theorem coeff_mul_single_one [Monoid G] [MulSemiringAction G k] (f : SkewMonoidAlgebra k G) (r : k)
    (x : G) : (HMul.hMul (β := SkewMonoidAlgebra k G) f (single 1 r)).coeff x = f.coeff x * x • r :=
  f.coeff_mul_single_aux fun a => by rw [mul_one]

theorem coeff_mul_single_of_not_exists_mul [Monoid G] [MulSemiringAction G k] (r : k) {g g' : G}
    (x : SkewMonoidAlgebra k G) (h : ¬∃ d, g' = d * g) : (x * single g r).coeff g' = 0 := by
  classical
  simp only [coeff_mul, smul_zero, mul_zero, ite_self, sum_single_index]
  apply Finset.sum_eq_zero
  simp_rw [ite_eq_right_iff]
  rintro _ _ rfl
  exact absurd ⟨_, rfl⟩ h

theorem coeff_single_mul_aux [Monoid G] [MulSemiringAction G k] (f : SkewMonoidAlgebra k G) {r : k}
    {x y z : G} (H : ∀ a, x * a = y ↔ a = z) : (single x r * f).coeff y = r * x • f.coeff z := by
  classical
  have : (f.sum fun a b => ite (x * a = y) (0 * x • b) 0) = 0 := by
    simp [zero_mul, ite_self,sum_zero]
  calc
    (HMul.hMul (α := SkewMonoidAlgebra k G) (single x r) f).coeff y =
        sum f fun a b => ite (x * a = y) (r * x • b) 0 :=
      (coeff_mul _ _ _).trans <| sum_single_index this
    _ = f.sum fun a b => ite (a = z) (r * x • b) 0 := by simp [H]
    _ = if z ∈ f.support then r * x • f.coeff z else 0 := (f.support.sum_ite_eq' _ _)
    _ = _ := by split_ifs with h <;> simp [support] at h <;> simp [h]

theorem coeff_single_one_mul [Monoid G] [MulSemiringAction G k] (f : SkewMonoidAlgebra k G) (r : k)
    (x : G) : (single (1 : G) r * f).coeff x = r * f.coeff x := by
  rw [coeff_single_mul_aux, one_smul]
  simp [one_mul]

theorem coeff_single_mul_of_not_exists_mul [Monoid G] [MulSemiringAction G k] (r : k) {g g' : G}
    (x : SkewMonoidAlgebra k G) (h : ¬∃ d, g' = g * d) : (single g r * x).coeff g' = 0 := by
  classical
  rw [coeff_mul, sum_single_index]
  · apply Finset.sum_eq_zero
    simp_rw [ite_eq_right_iff]
    rintro g'' _hg'' rfl
    exact absurd ⟨_, rfl⟩ h
  · simp [zero_mul, ite_self, sum_zero]

end MiscTheorems


/-! #### Non-unital, non-associative algebra structure -/

section NonUnitalNonAssocAlgebra

variable [Semiring k]



end NonUnitalNonAssocAlgebra

section DistribMulActionHom

variable [Semiring R] {M N : Type*} [AddCommMonoid M] [AddCommMonoid N]







end DistribMulActionHom

/-! #### Algebra structure -/

section Algebra

variable [Monoid G]


end Algebra

section coeff_mul

-- We now prove some additional statements that hold for group algebras.
variable [Semiring k] [Group G] [MulSemiringAction G k]

@[simp]
theorem coeff_mul_single (f : SkewMonoidAlgebra k G) (r : k) (x y : G) :
    (f * single x r).coeff y = f.coeff (y * x⁻¹) * (y * x⁻¹) • r :=
  f.coeff_mul_single_aux fun _a => eq_mul_inv_iff_mul_eq.symm

@[simp]
theorem coeff_single_mul (r : k) (x : G) (f : SkewMonoidAlgebra k G) (y : G) :
    (single x r * f).coeff y = r * x • f.coeff (x⁻¹ * y) :=
  f.coeff_single_mul_aux fun _z => eq_inv_mul_iff_mul_eq.symm

theorem coeff_mul_left (f g : SkewMonoidAlgebra k G) (x : G) :
    (f * g).coeff x = f.sum fun a b => b * a • g.coeff (a⁻¹ * x) :=
  calc
    (f * g).coeff x = sum f fun a b => (single a b * g).coeff x := by
      rw [← coeff_sum, ← sum_mul g f, f.sum_single]
    _ = _ := by simp [coeff_single_mul]

theorem coeff_mul_right (f g : SkewMonoidAlgebra k G) (x : G) :
    (f * g).coeff x = g.sum fun a b => f.coeff (x * a⁻¹) * (x * a⁻¹) • b :=
  calc
    (f * g).coeff x = sum g fun a b => (f * single a b).coeff x := by
      rw [← coeff_sum, ← mul_sum f g, g.sum_single]
    _ = _ := by simp [coeff_mul_single]

end coeff_mul

end SkewMonoidAlgebra

end
