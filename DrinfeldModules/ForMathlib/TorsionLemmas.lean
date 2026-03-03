import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.GroupTheory.Divisible
import Mathlib.LinearAlgebra.AffineSpace.Combination
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.Valuation.Discrete.Basic

/-
TODO:
- Figure out a better way to take the max `n` for `∀ x ∈ s, ∃ n, ...`.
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

-- Note should be `Finset.supIndep`
section Finset.SupIndep

-- See PR#35475
-- The Mathlib version has the extra hypothesis `Set.InjOn f {i : ι | f i ≠ ⊥}` which is a bit
-- inconvenient. It should be fixed by merging it with this one.
theorem iSupIndep_iff_supIndep' {α ι : Type*} [CompleteLattice α] [IsCompactlyGenerated α]
    {f : ι → α} : iSupIndep f ↔ ∀ (s : Finset ι), s.SupIndep f := by
  by_cases hf : Set.InjOn f {i : ι | f i ≠ ⊥}
  · exact iSupIndep_iff_supIndep_of_injOn hf
  · refine ⟨fun h ↦ h.supIndep', fun h ↦ ?_⟩
    classical
    simp_all only [Set.InjOn, ne_eq, Set.mem_setOf_eq, not_forall]
    obtain ⟨x₁, hx₁, x₂, hx₂, hfeq, hneq⟩ := hf
    specialize h ({x₁, x₂} : Finset ι)
    rw [Finset.supIndep_pair hneq, disjoint_iff, hfeq, inf_idem (f x₂)] at h
    contradiction

end Finset.SupIndep

section

variable {A M M₁ M₂ : Type*} [CommRing A] [AddCommGroup M] [Module A M]

open Submodule Set

-- Maybe inline this?
theorem Nat.card_submodule_map_subtype (N₁ : Submodule A M) (N₂ : Submodule A N₁) :
    Nat.card (N₂.map N₁.subtype) = Nat.card N₂ := by
  rw [← coe_setOf, SetLike.setOf_mem_eq, map_coe,
    card_image_of_injective (subtype_injective _), SetLike.coe_sort_coe]

end

section Pprimary

variable {A M M₁ M₂ : Type*} [CommRing A] (P : IsDedekindDomain.HeightOneSpectrum A)

section CommRing

section AddCommMonoid

variable [AddCommMonoid M] [AddCommMonoid M₁] [AddCommMonoid M₂] [Module A M] [Module A M₁]
    [Module A M₂]

open Set Function Submodule Module

-- PR:35534
theorem IsTorsion.torsionBySet [IsDomain A] (I : Ideal A) (hbot : I ≠ ⊥) :
    IsTorsion A (torsionBySet A M I) := by
  classical
  aesop (add norm Submodule.eq_bot_iff)

-- PR:35534
theorem Submodule.sup_torsionBySet_ideal_eq_torsionBySet_inf {R : Type*} [CommSemiring R]
    [Module R M] (P Q : Ideal R) (hc : P ⊔ Q = ⊤) :
    torsionBySet R M ↑(P) ⊔ torsionBySet R M ↑(Q) = torsionBySet R M ↑(P ⊓ Q) := by
  let map : Fin 2 → Ideal R | 0 => P | 1 => Q
  have Finset.univ_fin2 : (Finset.univ : Finset (Fin 2)) = {0, 1} := rfl
  have heq := Submodule.iSup_torsionBySet_ideal_eq_torsionBySet_iInf
    (p := map) (M := M) (S := ⊤) ?_
  · have : ⨆ i, ⨆ (_ : i = 0 ∨ i = 1), torsionBySet R M ↑(map i) =
        torsionBySet R M ↑(map 0) ⊔ torsionBySet R M ↑(map 1) := iSup_pair
    simpa [Finset.top_eq_univ, Finset.univ_fin2, Fin.isValue, coe_iInf, this] using heq
  · simp_all [Set.pairwise_pair, map, sup_comm]

-- Alternative
theorem sup_torsionBySet_ideal_eq_torsionBySet_inf' {R : Type*} [CommSemiring R]
    [Module R M] (P Q : Ideal R) (hc : P ⊔ Q = ⊤) :
    torsionBySet R M ↑(P) ⊔ torsionBySet R M ↑(Q) = torsionBySet R M ↑(P ⊓ Q) := by
  classical
  have heq := Submodule.iSup_torsionBySet_ideal_eq_torsionBySet_iInf
    (p := id) (M := M) (S := {P, Q}) (by simp_all [Set.pairwise_pair, sup_comm])
  have : ⨆ i, ⨆ (_ : i = P ∨ i = Q), torsionBySet R M ↑(i) =
      torsionBySet R M ↑(P) ⊔ torsionBySet R M ↑(Q) := iSup_pair
  simpa [this] using heq

-- PR:35534
theorem Submodule.disjoint_torsionBySet_ideal {R : Type*} [CommSemiring R]
    [Module R M] (P Q : Ideal R) (hc : P ⊔ Q = ⊤) :
    Disjoint (torsionBySet R M ↑(P)) (torsionBySet R M ↑(Q)) := by
  let map : Fin 2 → Ideal R | 0 => P | 1 => Q
  have heq := Submodule.supIndep_torsionBySet_ideal (p := map) (M := M) (S := ⊤) ?_
  · simpa [Finset.top_eq_univ, Finset.univ_fin2, Fin.isValue, map] using heq
  · aesop (add norm [Finset.univ_fin2, Set.pairwise_pair, map, sup_comm])

-- PR:35539
theorem Ideal.prod_eq_iInf_of_coprime {R ι : Type*} [CommSemiring R] {p : ι → Ideal R}
    {S : Finset ι} (hp : (S : Set _).Pairwise fun (i j : ι) => p i ⊔ p j = ⊤) :
    ∏ i ∈ S, p i = ⨅ i ∈ S, p i := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | insert a s hs ih =>
    simp_all only [Finset.iInf_insert, Finset.coe_insert, pairwise_insert, SetLike.mem_coe,
      ne_eq, not_false_eq_true, Finset.prod_insert, forall_const]
    obtain ⟨hp1, hp2⟩ := hp
    rw [Ideal.mul_eq_inf_of_coprime (sup_iInf_eq_top (fun i hi ↦ (hp2 i hi (by grind)).1))]

theorem torsionBySet.mul_mem_span_singleton (e : ℕ) {π : A}
    (x : torsionBySet A M ↑(Ideal.span {π ^ (e + 1)})) :
    (π • (x : M)) ∈ (torsionBySet A M ↑(Ideal.span {π ^ (e)})) := by
  obtain ⟨x, hx⟩ := x
  simp_all only [mem_torsionBySet_iff, SetLike.coe_sort_coe, Subtype.forall]
  intro a ha
  rw [mem_torsionBySet_iff] at hx
  rw [smul_smul a π x]
  refine hx ⟨a * π, ?_⟩
  simpa [← Ideal.span_singleton_pow] using Ideal.mul_mem_mul ha (Ideal.mem_span_singleton_self π)

theorem torsionBySet_le_torsionBySet_pow (i j : ℕ) (h : i ≤ j) (I : Ideal A) :
    torsionBySet A M ↑(I ^ i) ≤ torsionBySet A M ↑(I ^ j) :=
  torsionBySet_le_torsionBySet_of_subset (Ideal.pow_le_pow_right h)

-- X: Should we rename this to `Module.primaryComponent` to match
-- `AddCommMonoid.primaryComponent`?
variable (M)
/--
The `P`-primaryComponent component of a module `M`. -/
def Module.primaryComponent := (⨆ i : ℕ, torsionBySet A M ↑(P.asIdeal ^ i))

@[simp]
theorem Module.primaryComponent_mem (x : M) :
    x ∈ primaryComponent M P ↔ ∃ n, x ∈ torsionBySet A M ↑(P.asIdeal ^ n) := by
  simp only [primaryComponent, mem_torsionBySet_iff, SetLike.coe_sort_coe, Subtype.forall]
  constructor
  · intro a
    rw [Submodule.mem_iSup_of_directed] at a
    · simpa using a
    · simp only [Directed]
      intro x y
      use max x y
      aesop (add safe torsionBySet_le_torsionBySet_pow)
  · aesop (add norm Submodule.mem_iSup)

theorem Module.primaryComponent_map_mem (φ : M₁ →ₗ[A] M₂) (c : primaryComponent M₁ P) :
    φ c ∈ primaryComponent M₂ P := by
  obtain ⟨c, hc⟩ := c
  simp only [primaryComponent_mem, mem_torsionBySet_iff, SetLike.coe_sort_coe, Subtype.forall,
    ← map_smul] at ⊢ hc
  obtain ⟨n, hn⟩ := hc
  use n
  simp_all

/-- Given an A-linear map between M₁ and M₂, `primaryComponent.map` is the
restriction to the P-primaryComponent components of M₁ and M₂. -/
def Module.primaryComponent.map (φ : M₁ →ₗ[A] M₂) :
    primaryComponent M₁ P →ₗ[A] primaryComponent M₂ P :=
  (φ.domRestrict (primaryComponent M₁ P)).codRestrict (primaryComponent M₂ P) (fun c ↦
    by simpa only [LinearMap.domRestrict_apply] using primaryComponent_map_mem P φ c)

theorem Module.primaryComponent.map_ker_eq (φ : M₁ →ₗ[A] M₂) :
    (primaryComponent.map P φ).ker.map (primaryComponent M₁ P).subtype =
      (primaryComponent φ.ker P).map φ.ker.subtype := by
  aesop (add norm [map, Subtype.ext_iff])

theorem Module.primaryComponent_of_torsion_eq_inf (I : Ideal A) :
    (primaryComponent (torsionBySet A M ↑I) P).map (Submodule.subtype _) =
    (primaryComponent M P) ⊓ (torsionBySet A M ↑I) := by
  ext x : 1
  simp_all only [mem_map, primaryComponent_mem, mem_torsionBySet_iff, SetLike.coe_sort_coe,
    Subtype.forall, subtype_apply, Subtype.exists, SetLike.mk_smul_mk, mk_eq_zero, exists_and_left,
    exists_prop, exists_eq_right_right, mem_inf]

theorem Module.primaryComponent_torsion_of_coprime (I : Ideal A)
    (hD : P.asIdeal ⊔ I = ⊤) : primaryComponent (torsionBySet A M ↑I) P = ⊥ := by
  have (n : ℕ) : Disjoint (torsionBySet A M ↑(P.asIdeal ^ n)) (torsionBySet A M ↑I) :=
    Submodule.disjoint_torsionBySet_ideal _ _ (M := M) (Ideal.pow_sup_eq_top hD)
  apply Submodule.map_injective_of_injective (Submodule.subtype_injective (torsionBySet A M ↑I))
  ext x
  simp only [primaryComponent_of_torsion_eq_inf, mem_inf, primaryComponent_mem,
    mem_torsionBySet_iff, SetLike.coe_sort_coe, Subtype.forall, Submodule.map_bot, mem_bot]
  constructor
  · rintro ⟨⟨n, hn⟩, h₂⟩
    specialize this n
    simp_all only [disjoint_def, mem_torsionBySet_iff, SetLike.coe_sort_coe, Subtype.forall,
      smul_zero, implies_true]
  · simp_all

end AddCommMonoid

section AddCommGroup

variable [AddCommGroup M] [Module A M]

-- See PR:35487
/-- Version of `AddSubgroup.disjoint_iff_add_eq_zero` for submodules. -/
theorem Submodule.disjoint_iff_add_eq_zero {N₁ N₂ : Submodule A M} :
    Disjoint N₁ N₂ ↔ ∀ {x y : M}, x ∈ N₁ → y ∈ N₂ → x + y = 0 → x = 0 ∧ y = 0 := by
  simp only [← Submodule.mem_toAddSubgroup, ← AddSubgroup.disjoint_iff_add_eq_zero]
  aesop (add norm [disjoint_def', AddSubgroup.disjoint_def'])

open Submodule in
theorem Module.primaryComponent_sup (N₁ N₂ : Submodule A M)
    (hD : Disjoint N₁ N₂) : (primaryComponent ↥(N₁ ⊔ N₂) P).map (N₁ ⊔ N₂).subtype =
    ((primaryComponent N₁ P).map N₁.subtype) ⊔ (primaryComponent N₂ P).map N₂.subtype := by
  ext x
  simp_all only [mem_map, primaryComponent_mem, mem_torsionBySet_iff, SetLike.coe_sort_coe,
    Subtype.forall, subtype_apply, Subtype.exists, SetLike.mk_smul_mk, mk_eq_zero, exists_and_left,
    exists_prop, exists_eq_right_right]
  constructor
  · intro a
    obtain ⟨left, right⟩ := a
    obtain ⟨w, h⟩ := left
    rw [Submodule.mem_sup] at ⊢ right
    obtain ⟨y, hy, z, hz, rfl⟩ := right
    simp_all only [smul_add, mem_map, primaryComponent_mem, mem_torsionBySet_iff,
      SetLike.coe_sort_coe, Subtype.forall, subtype_apply, Subtype.exists, SetLike.mk_smul_mk,
      mk_eq_zero, exists_and_left, exists_prop, exists_eq_right_right]
    refine ⟨y, ⟨⟨w, ?_⟩, by simp [hy]⟩, z, ⟨⟨w, ?_⟩, by simp [hz]⟩, rfl⟩
    · intro a ha
      exact ((Submodule.disjoint_iff_add_eq_zero.mp hD) (Submodule.smul_mem N₁ a hy)
        (Submodule.smul_mem N₂ a hz) (h a ha)).1
    · intro a ha
      exact ((Submodule.disjoint_iff_add_eq_zero.mp hD) (Submodule.smul_mem N₁ a hy)
        (Submodule.smul_mem N₂ a hz) (h a ha)).2
  · intro a
    rw [Submodule.mem_sup] at a
    obtain ⟨y, hy, z, hz, rfl⟩ := a
    simp only [mem_map, primaryComponent_mem, mem_torsionBySet_iff, SetLike.coe_sort_coe,
      Subtype.forall, subtype_apply, Subtype.exists, SetLike.mk_smul_mk, mk_eq_zero,
      exists_and_left, exists_prop, exists_eq_right_right] at hz hy
    obtain ⟨⟨n₁, hy⟩, hymem⟩ := hy
    obtain ⟨⟨n₂, hz⟩, hzmem⟩ := hz
    constructor
    · use (max n₁ n₂)
      intro a ha
      specialize hy a (Ideal.pow_le_pow_right (by simp : n₁ ≤ max n₁ n₂) ha)
      specialize hz a (Ideal.pow_le_pow_right (by simp : n₂ ≤ max n₁ n₂) ha)
      aesop
    · rw [Submodule.mem_sup]; use y, hymem, z, hzmem

end AddCommGroup

end CommRing

section IsDedekindDomain

variable [AddCommGroup M] [Module A M] [IsDedekindDomain A]

open Function Submodule Module IsDedekindDomain

-- See PR:#35488
instance {R : Type*} [CommRing R] [IsDedekindDomain R] (v : HeightOneSpectrum R) :
    (v.intValuation).IsNontrivial :=
  have ⟨π, hπ⟩ := v.intValuation_exists_uniformizer
  ⟨π, by aesop⟩

theorem WithZero.exp_int (n : ℤ) : WithZero.exp (n : ℤ) = WithZero.exp (1 : ℤ) ^ n := by
  simp only [← exp_zsmul, Int.zsmul_eq_mul, mul_one]

-- Note : This should be in #26872
open WithZero MonoidWithZeroHom Subgroup Submonoid LinearOrderedCommGroup in
theorem Valuation.IsRankOneDiscrete.generator_Zm0 {A : Type u_2} [Ring A]
    (v : Valuation A ℤᵐ⁰) (hπ : ∃ π, v π = WithZero.exp (-1)) :
    letI : v.IsNontrivial :=
      have ⟨π, hπ⟩ := hπ
      ⟨π, by aesop⟩
    generator v = exp (-1 : ℤ) := by
  rw [← Valuation.IsRankOneDiscrete.valueGroup_genLTOne_eq_generator]
  letI : v.IsNontrivial :=
      have ⟨π, hπ⟩ := hπ
      ⟨π, by aesop⟩
  suffices Units.mk0 (exp (-1)) (by simp) = (Subgroup.genLTOne (valueGroup v)) by simp [← this]
  apply LinearOrderedCommGroup.Subgroup.genLTOne_unique
  · exact compareOfLessAndEq_eq_lt.mp rfl
  · ext n
    simp_all only [Int.reduceNeg, exp_neg, Subgroup.mem_zpowers_iff, mem_valueGroup_iff_of_comm,
      ne_eq]
    refine ⟨fun ⟨k, h⟩ ↦ ?_ , fun _ ↦ ⟨-WithZero.log n, by aesop⟩⟩
    rw [← h]
    have ⟨π, hπ⟩ := hπ
    cases k with
    | ofNat n => refine ⟨1, ?_, π ^ n, ?_⟩ <;> simp [hπ]
    | negSucc n => refine ⟨π ^ (n + 1), ?_, 1, ?_⟩ <;> simp [hπ, Int.negSucc_eq, mul_assoc]

theorem IsDedekindDomain.HeightOneSpectrum.intValuation_val_uniformizer_eq
    (π : P.intValuation.Uniformizer) : P.intValuation (π.val : A) = WithZero.exp (-1) := by
  simp only [Valuation.IsUniformizer.val π.valuation_gt_one, Int.reduceNeg]
  exact Valuation.IsRankOneDiscrete.generator_Zm0 _ P.intValuation_exists_uniformizer

@[simp]
theorem IsDedekindDomain.HeightOneSpectrum.intValuation_Uniformizer_mem
    (π : P.intValuation.Uniformizer) : (π.val : A) ∈ P.asIdeal := by
  rw [← intValuation_lt_one_iff_mem P ↑π.val]
  apply Valuation.IsUniformizer.val_lt_one π.valuation_gt_one

@[simp]
theorem IsDedekindDomain.HeightOneSpectrum.intValuation_Uniformizer_not_mem_square
    (π : P.intValuation.Uniformizer) : (π.val : A) ∉ P.asIdeal ^ 2 := by
  rw [← intValuation_le_pow_iff_mem P (↑π.val) 2, intValuation_val_uniformizer_eq]
  simp only [Int.reduceNeg, WithZero.exp_neg, Nat.cast_ofNat, not_le]
  exact compareOfLessAndEq_eq_lt.mp rfl

-- Note: Given an `IsRankOneDiscrete` valuation, should there not be a definition which is a choice
-- of a uniformizer. (Like this def.)
/-- A uniformizer for `P.intValuation`. -/
noncomputable def IsDedekindDomain.HeightOneSpectrum.intValuation_Uniformizer :
    P.intValuation.Uniformizer :=
  have := P.intValuation_exists_uniformizer
  ⟨⟨this.choose, by simp only [Int.reduceNeg, WithZero.exp_neg, Valuation.mem_integer_iff,
      this.choose_spec]; decide⟩, by
    simp [Valuation.IsUniformizer.iff, this.choose_spec,
    Valuation.IsRankOneDiscrete.generator_Zm0 _ this]⟩

-- PR:35539
theorem IsDedekindDomain.HeightOneSpectrum.pow_sup_pow_eq_top (P Q : HeightOneSpectrum A)
    (hPQ : P ≠ Q) (n m : ℕ) : P.asIdeal ^ n ⊔ Q.asIdeal ^ m = ⊤ := by
  apply Ideal.pow_sup_pow_eq_top (Ideal.IsMaximal.coprime_of_ne P.isMaximal Q.isMaximal
    (by simpa [HeightOneSpectrum.ext_iff] using hPQ))

open DirectSum IsDedekindDomain Submodule Module HeightOneSpectrum Set

-- PR:35539
theorem Ideal.iInf_heightOneSpectrum_factorization (I : Ideal A) (h0 : I ≠ 0) :
    I = ⨅ i : HeightOneSpectrum A, i.maxPowDividing I := by
  nth_rw 1 [← Ideal.finprod_heightOneSpectrum_factorization h0]
  classical
  rw [finprod_def, dif_pos (Ideal.finite_mulSupport h0), Ideal.prod_eq_iInf_of_coprime]
  · ext x
    constructor
    · simp only [Finite.mem_toFinset, mem_mulSupport, one_eq_top, ne_eq, Submodule.mem_iInf]
      intro h i
      by_cases i.maxPowDividing I = ⊤ <;> simp_all
    · aesop
  · intro x hx y hy hxy
    apply IsDedekindDomain.HeightOneSpectrum.pow_sup_pow_eq_top _ _ hxy

theorem iSup_primary_eq_top (h : IsTorsion A M) :
    ⨆ P : HeightOneSpectrum A, primaryComponent M P = ⊤ := by
  rw [eq_top_iff']
  intro x
  unfold IsTorsion at h
  obtain ⟨⟨a, ha⟩, h0⟩ := h (x := x)
  have hmem : x ∈ torsionBySet A M (Ideal.span {a}) := by
    simp_all [← torsionBySet_eq_torsionBySet_span {a}]
  have ha0 : Ideal.span {a} ≠ 0 := by simpa using nonZeroDivisors.ne_zero ha
  rw [Ideal.iInf_heightOneSpectrum_factorization _ ha0] at hmem
  let : Fintype (mulSupport fun v : HeightOneSpectrum A => v.maxPowDividing (Ideal.span {a})) :=
    Finite.fintype (Ideal.finite_mulSupport ha0)
  let S := (mulSupport fun v : HeightOneSpectrum A => v.maxPowDividing (Ideal.span {a})).toFinset
  have : (⨅ i : HeightOneSpectrum A, i.maxPowDividing (Ideal.span {a})) =
    (⨅ i ∈ S, i.maxPowDividing (Ideal.span {a})) := by
    ext x
    constructor
    · aesop
    · simp only [mem_iInf]
      intro h i
      by_cases htop : i.maxPowDividing (Ideal.span {a}) = ⊤ <;> simp_all [S]
  rw [this, ← Submodule.iSup_torsionBySet_ideal_eq_torsionBySet_iInf] at hmem
  · clear h0
    revert x
    rw [← SetLike.le_def]
    apply iSup_mono (by intro P x hxmem; by_cases hPS : P ∈ S <;> aesop)
  · intro r hr s hs hrs
    apply IsDedekindDomain.HeightOneSpectrum.pow_sup_pow_eq_top _ _ hrs

variable (A M) in
theorem primary_iSupIndep : iSupIndep fun P : HeightOneSpectrum A => primaryComponent M P := by
  rw [iSupIndep_iff_finset_sum_eq_zero_imp_eq_zero]
  intro s p h d
  by_cases hNempt : s.Nonempty
  · simp only [primaryComponent_mem] at h
    have (n : ℕ) := supIndep_torsionBySet_ideal (S := s) (R := A) (M := M) (p := (·.asIdeal ^ n)) ?_
    · rw [Subtype.forall', Classical.skolem] at h
      obtain ⟨f, hf⟩ := h
      let m := (s.attach.sup fun i => f i)
      have m_prop : ∀ i : s, f i ≤ m := fun i ↦ Finset.le_sup (s.mem_attach i)
      apply (iSupIndep_iff_finset_sum_eq_zero_imp_eq_zero
        (fun i ↦ torsionBySet A M ↑(i.asIdeal ^ m : Ideal A)) (R := A)).mp _ s p _ d
      · rw [iSupIndep_iff_supIndep']
        exact fun _ ↦ Submodule.supIndep_torsionBySet_ideal
          (fun P hP Q hQ HPQ ↦ pow_sup_pow_eq_top P Q HPQ m m)
      · exact fun P hP ↦ torsionBySet_le_torsionBySet_pow _ _ (m_prop ⟨P, hP⟩) _ (hf _)
    · intro P hP Q hQ hPQ
      rw [IsDedekindDomain.HeightOneSpectrum.pow_sup_pow_eq_top P Q hPQ]
  · simp_all

open Classical in
theorem primary_isInternal (h : IsTorsion A M) :
    IsInternal (fun P : HeightOneSpectrum A ↦ primaryComponent M P) := by
  rw [isInternal_submodule_iff_iSupIndep_and_iSup_eq_top fun P => primaryComponent M P]
  exact ⟨primary_iSupIndep A M, iSup_primary_eq_top h⟩

-- See PR:35482
-- A version of `prod_eq_mul_prod_diff_singleton'` like
-- `prod_eq_single` is to `prod_eq_single_of_mem`.
@[to_additive]
theorem Finset.prod_eq_mul_prod_diff_singleton' {ι M : Type*} [CommMonoid M] [DecidableEq ι]
    {s : Finset ι} (i : ι) (f : ι → M) (h : i ∉ s → f i = 1) :
    ∏ x ∈ s, f x = f i * ∏ x ∈ s \ {i}, f x := by
  by_cases hs : i ∈ s
  · convert (s.prod_inter_mul_prod_diff {i} f).symm
    simp [hs]
  · simp_all only [not_false_eq_true, forall_const, one_mul]
    apply Finset.prod_congr <;> aesop

open Classical in
theorem Module.primaryComponent.map_surjective (M₂ M₃ : Type*)
    [AddCommGroup M₂] [AddCommGroup M₃] [Module A M₂] [Module A M₃]
    (hM₂ : IsTorsion A M₂) (hM₃ : IsTorsion A M₃) (φ : M₂ →ₗ[A] M₃) (hf : Surjective φ) :
    Surjective (primaryComponent.map P φ) := by
  rintro ⟨y, hy⟩
  obtain ⟨b, rfl⟩ := hf y
  simp only [primaryComponent_mem, mem_torsionBySet_iff, SetLike.coe_sort_coe, Subtype.forall] at hy
  obtain ⟨n, hn⟩ := hy
  obtain ⟨h1, h2⟩ := by simpa [isInternal_submodule_iff_iSupIndep_and_iSup_eq_top, eq_top_iff']
    using primary_isInternal hM₂
  specialize h2 b
  rw [mem_iSup_iff_exists_dfinsupp] at h2
  obtain ⟨f, hf⟩ := h2
  use f P
  ext
  simp only [map, LinearMap.codRestrict_apply, LinearMap.domRestrict_apply, ← hf, DFinsupp.sum,
    DFinsupp.lsum_apply_apply, DFinsupp.sumAddHom_apply, LinearMap.toAddMonoidHom_coe,
    subtype_apply, map_sum]
  rw [Finset.sum_eq_add_sum_diff_singleton' P _ (by aesop), left_eq_add]
  obtain ⟨h1, h2⟩ := by simpa [isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
    using primary_isInternal hM₃
  specialize h1 P
  simp only [ne_eq, disjoint_iff, Submodule.eq_bot_iff, Submodule.mem_inf] at h1
  apply h1
  constructor
  · have := (Finset.sum_eq_add_sum_diff_singleton' (s := f.support) P (fun P ↦ φ (f P))
      (by clear h1; aesop))
    rw [← sub_eq_of_eq_add' this]
    replace hf := by simpa [DFinsupp.sumAddHom_apply, DFinsupp.sum] using congr(φ $hf)
    rw [hf]
    exact Submodule.sub_mem _ hy (primaryComponent_map_mem _ _ _)
  · rw [Submodule.mem_biSup_iff_exists_dfinsupp]
    use (DFinsupp.mapRange (fun Q : HeightOneSpectrum A ↦ primaryComponent.map Q φ) (by simp) f)
    simp only [DFinsupp.lsum_apply_apply, DFinsupp.sumAddHom_apply, DFinsupp.sum,
      DFinsupp.filter_ne_eq_erase, DFinsupp.support_erase, DFinsupp.erase_apply,
      DFinsupp.mapRange_apply, LinearMap.toAddMonoidHom_coe, subtype_apply, Finset.erase_eq]
    apply Finset.sum_congr_of_eq_on_inter
    · simp only [Finset.mem_sdiff, DFinsupp.mem_support_toFun, DFinsupp.mapRange_apply, ne_eq,
      Finset.mem_singleton, not_and, Decidable.not_not, ZeroMemClass.coe_eq_zero, ite_eq_left_iff,
      and_imp]
      grind
    · simp only [Finset.mem_sdiff, DFinsupp.mem_support_toFun, ne_eq, Finset.mem_singleton,
      DFinsupp.mapRange_apply, not_and, Decidable.not_not, and_imp]
      intro a ha hne hnfa
      by_contra!
      suffices ¬(primaryComponent.map a φ) (f a) = 0 by grind
      simpa [Subtype.ext_iff, primaryComponent.map, LinearMap.codRestrict_apply,
        LinearMap.domRestrict_apply]
    · simp only [Finset.mem_sdiff, DFinsupp.mem_support_toFun, DFinsupp.mapRange_apply, ne_eq,
      Finset.mem_singleton, and_imp]
      intro a ha hne hnfa hne
      simp [if_neg hne, map]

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
theorem torsionBySet_prime_eq_primary_torsionBySet_uniformizer [IsDedekindDomain A] :
    torsionBySet A M ↑(P.asIdeal ^ e) = (primaryComponent (torsionBySet A M
      ↑(Ideal.span {(π.val : A) ^ e})) P ).map
      (torsionBySet A M ↑(Ideal.span {(π.val : A) ^ e})).subtype := by
  have hnbot : (Ideal.span {(π.val : A) ^ e}) ≠ ⊥ := by simp [Valuation.Uniformizer.ne_zero π]
  obtain ⟨Q, hcoprime, heq⟩ := by
    simpa [← Ideal.span_singleton_pow] using Ideal.eq_prime_pow_mul_coprime hnbot P.asIdeal
  rw [← Ideal.span_singleton_pow, heq]
  ext x
  rw [Ideal.mul_eq_inf_of_coprime (Ideal.pow_sup_eq_top hcoprime),
    ← Submodule.sup_torsionBySet_ideal_eq_torsionBySet_inf _ _ (Ideal.pow_sup_eq_top hcoprime),
    primaryComponent_sup _ _ _ (Submodule.disjoint_torsionBySet_ideal _ _
    (Ideal.pow_sup_eq_top hcoprime)), primaryComponent_torsion_of_coprime M P Q hcoprime]
  aesop

variable (M) in
/-- Given a uniformizer `π`, this is the A-linear map induced by multiplication on the left
  by `π`. It maps `torsionBySet A M (π) ^ (e + 1)` to `torsionBySet A M (π) ^ e`. -/
def torsionBySet_mul_uniformizer_pow_succ :
    torsionBySet A M ↑(Ideal.span {(π.val : A) ^ (e + 1)}) →ₗ[A]
    torsionBySet A M ↑(Ideal.span {(π.val : A) ^ (e)}) where
  toFun x := ⟨(π.val : A) • x, torsionBySet.mul_mem_span_singleton e x⟩
  map_add' x y := by simp
  map_smul' a x := by simpa using smul_comm π.val a (x : M)

theorem torsionBySet_mul_uniformizer_pow_succ_surj [DivisibleBy M A] :
    Surjective (torsionBySet_mul_uniformizer_pow_succ M P π e) := by
  unfold torsionBySet_mul_uniformizer_pow_succ
  intro ⟨y, hy⟩
  obtain ⟨a, ha⟩ := smul_right_surj_of_divisibleBy M A (π.ne_zero) y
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

theorem primaryComponent.map_ker_torsionBySet_mul_uniformizer_pow_succ :
    ((primaryComponent.map P (torsionBySet_mul_uniformizer_pow_succ M P π e)).ker.map
      (Submodule.subtype _)).map (Submodule.subtype _) = (primaryComponent
        (torsionBySet A M ↑(Ideal.span {(π.val : A)})) P).map (Submodule.subtype _) := by
  rw [primaryComponent.map_ker_eq, ← torsionBySet_mul_uniformizer_pow_succ_ker_eq _ π e]
  ext x
  simp_all only [mem_map, primaryComponent_mem, mem_torsionBySet_iff, SetLike.coe_sort_coe,
    subtype_apply, Subtype.exists, SetLike.mk_smul_mk, mk_eq_zero, LinearMap.mem_ker,
    exists_and_left, exists_prop, exists_eq_right_right, exists_and_right, exists_eq_right]

theorem primaryComponent.map_ker_torsionBySet_mul_uniformizer_pow_succ_card :
    Nat.card (primaryComponent.map P (torsionBySet_mul_uniformizer_pow_succ M P π e)).ker =
    Nat.card (primaryComponent (torsionBySet A M ↑(Ideal.span {(π.val : A)})) P) := by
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
    apply primaryComponent.map_surjective _ _ _ _ _ _
      (torsionBySet_mul_uniformizer_pow_succ_surj P π e) <;>
        exact IsTorsion.torsionBySet _ (by simp [Valuation.Uniformizer.ne_zero π])

theorem Submodule.card_torsionBySet_prime_pow_eq [DivisibleBy M A] :
    Nat.card (Submodule.torsionBySet A M (P.asIdeal ^ e : Ideal A))
      = (Nat.card (Submodule.torsionBySet A M P.asIdeal)) ^ e := by
  induction e with
      | zero => simp
      | succ n ih => rw [torsionBySet.prime_pow_succ_card, ih, ← pow_succ]

end IsDedekindDomain

end Pprimary
