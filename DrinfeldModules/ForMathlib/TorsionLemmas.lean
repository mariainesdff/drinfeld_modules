/-
Copyright (c) 2026 María Inés de Frutos-Fernández, Xavier Généreux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: María Inés de Frutos-Fernández, Xavier Généreux
-/
import Mathlib.Algebra.Module.Torsion.PrimaryComponent
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.GroupTheory.Divisible
import Mathlib.LinearAlgebra.AffineSpace.Combination
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.Valuation.Discrete.Basic
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! # Helper lemmas for working with torsion submodules of Drinfeld modules -/

/-
TODO:
- Why does this proof work with `simp` but not `rfl`.
  ```
    show ↥(Ideal.primaryComponent.map P (torsionBySet_mul_uniformizer_pow_succ M e π)).ker =
      (Ideal.primaryComponent.map P
        (torsionBySet_mul_uniformizer_pow_succ M e π)).toAddMonoidHom.ker by simp
  ```
- Would it be possible to have a somewhat confluent simp set for `WithZero.exp`?
  It is actually quite annoying to have to manually suply proofs everytime...

Note :
- Aesop was pretty useful in this file - because the proofs use set-like objects.
  It was, however, sometimes really slow. Why?

-/

section

variable {A M M₁ M₂ : Type*} [CommRing A] [AddCommGroup M] [Module A M]

open Submodule Set

-- Maybe inline this?
theorem Nat.card_submodule_map_subtype (N₁ : Submodule A M) (N₂ : Submodule A N₁) :
    Nat.card (N₂.map N₁.subtype) = Nat.card N₂ := by
  rw [← coe_ofPred, SetLike.setOfPred_mem_eq, map_coe,
    card_image_of_injective (subtype_injective _), SetLike.coe_sort_coe]

end

section Pprimary

variable {A M : Type*} [CommRing A] (P : IsDedekindDomain.HeightOneSpectrum A)

section AddCommMonoid

variable [AddCommMonoid M] [Module A M]

open Set Function Submodule Module

theorem torsionBySet.mul_mem_span_singleton (e : ℕ) {π : A}
    (x : torsionBySet A M ↑(Ideal.span {π ^ (e + 1)})) :
    (π • (x : M)) ∈ (torsionBySet A M ↑(Ideal.span {π ^ (e)})) := by
  obtain ⟨x, hx⟩ := x
  simp_all only [mem_torsionBySet_iff, SetLike.coe_sort_coe, Subtype.forall]
  intro a ha
  rw [mem_torsionBySet_iff] at hx
  rw [smul_smul a π x]
  refine hx ⟨a * π, ?_⟩
  simpa [← Ideal.span_singleton_pow, ← pow_succ] using
    Ideal.mul_mem_mul ha (Ideal.mem_span_singleton_self π)

end AddCommMonoid

section IsDedekindDomain

variable [AddCommGroup M] [Module A M] [IsDedekindDomain A]

open Function Submodule Module IsDedekindDomain Ideal

@[simp]
theorem IsDedekindDomain.HeightOneSpectrum.intValuation_Uniformizer_mem
    (π : P.intValuation.Uniformizer) : (π.val : A) ∈ P.asIdeal := by
  rw [← intValuation_lt_one_iff_mem P ↑π.val]
  apply Valuation.IsUniformizer.val_lt_one π.valuation_gt_one

@[simp]
theorem IsDedekindDomain.HeightOneSpectrum.intValuation_Uniformizer_not_mem_square
    (π : P.intValuation.Uniformizer) : (π.val : A) ∉ P.asIdeal ^ 2 := by
  rw [← intValuation_le_pow_iff_mem P (↑π.val) 2, intValuation_uniformizer]
  simp only [Int.reduceNeg, WithZero.exp_neg, Nat.cast_ofNat, not_le]
  exact compareOfLessAndEq_eq_lt.mp rfl

-- Note: Given an `IsRankOneDiscrete` valuation, should there not be a definition which is a choice
-- of a uniformizer. (Like this def.)
-- I don't think this is needed: you can either use the existential, or provide a specific
-- uniformizer (e.g. p for p-adic val)
set_option backward.isDefEq.respectTransparency false in
/-- A uniformizer for `P.intValuation`. -/
noncomputable def IsDedekindDomain.HeightOneSpectrum.intValuation_Uniformizer :
    P.intValuation.Uniformizer :=
  have := P.intValuation_exists_uniformizer
  ⟨⟨this.choose, by simp only [Int.reduceNeg, WithZero.exp_neg, Valuation.mem_integer_iff,
      this.choose_spec]; decide⟩, by
    simp [Valuation.IsUniformizer.iff, this.choose_spec,
    Valuation.IsRankOneDiscrete.generator_eq_exp_neg_one_of_mem_range this]⟩

open DirectSum Classical in
theorem primary_isInternal (h : IsTorsion A M) :
    IsInternal (fun P : HeightOneSpectrum A ↦ primaryComponent M (P : Ideal A)) := by
  rw [isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  exact ⟨iSupIndep_primaryComponent A M, iSup_primaryComponent_eq_top h⟩

variable (π : P.intValuation.Uniformizer)

open Classical in
@[simp]
theorem uniformizer_count : Multiset.count P.asIdeal (UniqueFactorizationMonoid.normalizedFactors
      (Ideal.span {(π.val : A)})) = 1 := by
  rw [Ideal.count_normalizedFactors_eq] <;> aesop (add norm [Ideal.span_singleton_le_iff_mem])

variable (e : ℕ)

open Classical in
/--
Let `P` be a maximal ideal of `A` and `π ∈ P - P²`, a uniformizer of `P`, then
`torsionBySet A M ↑(P ^ e) = P.primaryComponent (torsionBySet A M ↑(Ideal.span π ^ e))` -/
theorem torsionBySet_prime_eq_primary_torsionBySet_uniformizer :
    torsionBySet A M ↑(P.asIdeal ^ e) = (primaryComponent (torsionBySet A M
      ↑(Ideal.span {(π.val : A) ^ e})) (P : Ideal A)).map
      (torsionBySet A M ↑(Ideal.span {(π.val : A) ^ e})).subtype := by
  have hnbot : (Ideal.span {(π.val : A) ^ e}) ≠ ⊥ := by simp [Valuation.Uniformizer.ne_zero π]
  obtain ⟨Q, hcoprime, heq⟩ := by
    simpa [← Ideal.span_singleton_pow] using Ideal.eq_prime_pow_mul_coprime hnbot P
  rw [← Ideal.span_singleton_pow, heq]
  ext x
  rw [Ideal.mul_eq_inf_of_coprime (Ideal.pow_sup_eq_top hcoprime),
    ← Submodule.sup_torsionBySet_ideal_eq_torsionBySet_inf (hc := Ideal.pow_sup_eq_top hcoprime),
    primaryComponent_sup _ _ _ (Submodule.disjoint_torsionBySet_ideal
    (Ideal.pow_sup_eq_top hcoprime)), primaryComponent_torsionBySet_of_isCoprime M
    P.asIdeal Q (Ideal.isCoprime_iff_sup_eq.mpr hcoprime)]
  aesop (add norm [primaryComponent_mem])

variable (M) in
/-- Given a uniformizer `π`, this is the A-linear map induced by multiplication on the left
  by `π`. It maps `torsionBySet A M (π) ^ (e + 1)` to `torsionBySet A M (π) ^ e`. -/
def torsionBySet_mul_uniformizer_pow_succ :
    torsionBySet A M ↑(Ideal.span {(π.val : A) ^ (e + 1)}) →ₗ[A]
    torsionBySet A M ↑(Ideal.span {(π.val : A) ^ (e)}) where
  toFun x := ⟨(π.val : A) • x, torsionBySet.mul_mem_span_singleton e x⟩
  map_add' x y := by simp
  map_smul' a x := by simpa using smul_comm (π.val : A) a (x : M)

theorem torsionBySet_mul_uniformizer_pow_succ_surj [DivisibleBy M A] :
    Surjective (torsionBySet_mul_uniformizer_pow_succ M P π e) := by
  unfold torsionBySet_mul_uniformizer_pow_succ
  intro ⟨y, hy⟩
  obtain ⟨a, ha⟩ := DivisibleBy.surjective_smul M A (π.ne_zero) y
  refine ⟨⟨a, ?_⟩, by simp_all⟩
  simp only [mem_torsionBySet_iff, SetLike.coe_sort_coe, Subtype.forall] at ⊢ ha hy
  intro b hb
  subst ha
  rw [Ideal.mem_span_singleton'] at hb
  obtain ⟨w, rfl⟩ := hb
  specialize hy (w * (π.val : A) ^ e)
    (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self ((π.val : A) ^ e)))
  grind [mul_smul]

theorem torsionBySet_mul_uniformizer_pow_succ_ker_eq :
    (torsionBySet_mul_uniformizer_pow_succ M P π e).ker.map (Submodule.subtype _) =
    torsionBySet A M (Ideal.span {(π.val : A)}) := by
  ext x
  simp_all only [torsionBySet_mul_uniformizer_pow_succ, mem_map, LinearMap.mem_ker,
    LinearMap.coe_mk, AddHom.coe_mk, mk_eq_zero, subtype_apply, Subtype.exists,
    mem_torsionBySet_iff, SetLike.coe_sort_coe, Subtype.forall, Ideal.mem_span_singleton',
    forall_exists_index, forall_apply_eq_imp_iff, mul_smul, exists_and_left, exists_prop,
    exists_eq_right_right]
  constructor
  · simp_all
  · intro h
    specialize h 1
    cases e <;> simp_all [pow_succ, mul_smul]

theorem Ideal.primaryComponent.map_ker_torsionBySet_mul_uniformizer_pow_succ :
    ((primaryComponent.map P (torsionBySet_mul_uniformizer_pow_succ M P π e)).ker.map
      (Submodule.subtype _)).map (Submodule.subtype _) = (primaryComponent
        (torsionBySet A M ↑(Ideal.span {(π.val : A)})) P).map (Submodule.subtype _) := by
  rw [primaryComponent.map_ker_eq, ← torsionBySet_mul_uniformizer_pow_succ_ker_eq _ π e]
  ext x
  simp_all only [mem_map, primaryComponent_mem, mem_torsionBySet_iff, SetLike.coe_sort_coe,
    subtype_apply, Subtype.exists, SetLike.mk_smul_mk, mk_eq_zero, LinearMap.mem_ker,
    exists_and_left, exists_prop, exists_eq_right_right, exists_and_right, exists_eq_right]

theorem Ideal.primaryComponent.map_ker_torsionBySet_mul_uniformizer_pow_succ_card :
    Nat.card (primaryComponent.map P (torsionBySet_mul_uniformizer_pow_succ M P π e)).ker =
    Nat.card (primaryComponent (torsionBySet A M ↑(Ideal.span {(π.val : A)})) (P : Ideal A)) := by
  simpa only [Nat.card_submodule_map_subtype] using
    congr(Nat.card $(primaryComponent.map_ker_torsionBySet_mul_uniformizer_pow_succ (M := M) P π e))

theorem torsionBySet.prime_pow_succ_card [DivisibleBy M A] :
    Nat.card (torsionBySet A M ↑(P.asIdeal ^ (e + 1))) =
    Nat.card (torsionBySet A M ↑(P.asIdeal ^ e)) * Nat.card (torsionBySet A M ↑P.asIdeal) := by
  let π := P.intValuation_Uniformizer
  rw [torsionBySet_prime_eq_primary_torsionBySet_uniformizer P π,
    torsionBySet_prime_eq_primary_torsionBySet_uniformizer P π]
  have := torsionBySet_prime_eq_primary_torsionBySet_uniformizer P π 1 (M := M)
  rw [pow_one, pow_one] at this
  rw [this]
  clear this
  simp only [Nat.card_submodule_map_subtype]
  rw [← primaryComponent.map_ker_torsionBySet_mul_uniformizer_pow_succ_card P π e,
    ← Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective (primaryComponent.map P
      (torsionBySet_mul_uniformizer_pow_succ M P π e)).toAddMonoidHom _).toEquiv]
  · -- Note: replacing `simp` by `rfl` here breaks this!! This is quite weird.
    rw [show ↥(primaryComponent.map P (torsionBySet_mul_uniformizer_pow_succ M P π e)).ker =
      ((primaryComponent.map P (torsionBySet_mul_uniformizer_pow_succ M P π e)).toAddMonoidHom).ker
        by simp, ← AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup]
  · simp only [LinearMap.toAddMonoidHom_coe]
    exact primaryComponent.map_surjective
      (torsionBySet_ideal_isTorsion_of_noZeroDivisors (by simp [Valuation.Uniformizer.ne_zero π]))
      P _ (torsionBySet_mul_uniformizer_pow_succ_surj P π e)

theorem Submodule.card_torsionBySet_prime_pow_eq [DivisibleBy M A] :
    Nat.card (Submodule.torsionBySet A M (P.asIdeal ^ e : Ideal A))
      = (Nat.card (Submodule.torsionBySet A M P.asIdeal)) ^ e := by
  induction e with
      | zero => simp
      | succ n ih => rw [torsionBySet.prime_pow_succ_card, ih, ← pow_succ]

end IsDedekindDomain

end Pprimary
