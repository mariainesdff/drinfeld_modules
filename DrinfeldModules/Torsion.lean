import DrinfeldModules.Basic
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.LinearAlgebra.AffineSpace.Combination
import Mathlib.Algebra.Module.LocalizedModule.AtPrime
import Mathlib.LinearAlgebra.Quotient.Defs
import Mathlib.RingTheory.DedekindDomain.Factorization

set_option autoImplicit false -- DO NOT DELETE BEFORE PRing

/-
TODO:
- Figure out a better way to take the max `n` for `∀ x ∈ s, ∃ n, ...`.
- Why does this proof work with `simp` but not `rfl`.
  ```
    show ↥(Ideal.Primary.map P (mulByUnifπ M e π)).ker =
      (Ideal.Primary.map P (mulByUnifπ M e π)).toAddMonoidHom.ker by simp
  ```

Note :
- Aesop was pretty useful in this file - because the proofs use set-like objects.
  It was, however, sometimes really slow. Why?

-/

section Valuation

-- theorem Valuation.Uniformizer.ne_zero{Γ : Type u_1} [LinearOrderedCommGroupWithZero Γ] {A : Type u_2} [Ring A] {v : Valuation A Γ} [hv : v.IsRankOneDiscrete] (π : v.Uniformizer) :
-- ↑π.val ≠ 0

end Valuation

section PPRimaryComponent

variable {A M K : Type*} [CommRing A] [Field K] [Algebra A K]
  [IsFractionRing A K] (P : IsDedekindDomain.HeightOneSpectrum A)

section CommRing

section AddCommMonoid

variable [AddCommMonoid M] [Module A M]

open Set Function Submodule Module

theorem Submodule.sup_torsionBySet_ideal_eq_torsionBySet_inf {R M : Type*} [CommSemiring R]
    [AddCommMonoid M] [Module R M] (P Q : Ideal R) (hc : P ⊔ Q = ⊤) :
    torsionBySet R M ↑(P) ⊔ torsionBySet R M ↑(Q) = torsionBySet R M ↑(P ⊓ Q) := by
  let map : Fin 2 → Ideal R | 0 => P | 1 => Q
  have heq := Submodule.iSup_torsionBySet_ideal_eq_torsionBySet_iInf
    (p := map) (M := M) (S := ⊤) ?_
  · have : ⨆ i, ⨆ (_ : i = 0 ∨ i = 1), torsionBySet R M ↑(map i) =
        torsionBySet R M ↑(map 0) ⊔ torsionBySet R M ↑(map 1) := iSup_pair
    simpa [Finset.top_eq_univ, Finset.univ_fin2, Fin.isValue, coe_iInf, this] using heq
  · aesop (add norm [Finset.univ_fin2, Set.pairwise_pair, map, sup_comm])

theorem Submodule.disjoint_torsionBySet_ideal {R M : Type*} [CommSemiring R]
    [AddCommMonoid M] [Module R M] (P Q : Ideal R) (hc : P ⊔ Q = ⊤) :
    Disjoint (torsionBySet R M ↑(P)) (torsionBySet R M ↑(Q)) := by
  let map : Fin 2 → Ideal R | 0 => P | 1 => Q
  have heq := Submodule.supIndep_torsionBySet_ideal (p := map) (M := M) (S := ⊤) ?_
  · simpa [Finset.top_eq_univ, Finset.univ_fin2, Fin.isValue, map] using heq
  · aesop (add norm [Finset.univ_fin2, Set.pairwise_pair, map, sup_comm])

theorem Ideal.mul_eq_inf_of_coprime_finset {R ι : Type*} [CommSemiring R] {p : ι → Ideal R}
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

theorem pi_mul_pow_mem_π (e : ℕ) {π : A} (x : torsionBySet A M ↑(Ideal.span {π ^ (e + 1)})) :
    (π • (x : M)) ∈ (torsionBySet A M ↑(Ideal.span {π ^ (e)})) := by
  obtain ⟨x, hx⟩ := x
  simp_all only [mem_torsionBySet_iff, SetLike.coe_sort_coe, Subtype.forall]
  intro a ha
  rw [mem_torsionBySet_iff] at hx
  rw [smul_smul a π x]
  refine hx ⟨a * π, ?_⟩
  simpa [← Ideal.span_singleton_pow] using Ideal.mul_mem_mul ha (Ideal.mem_span_singleton_self π)

theorem torsion_prime_pow_le (i j : ℕ) (h : i ≤ j) :
    torsionBySet A M ↑(P.asIdeal ^ i) ≤ torsionBySet A M ↑(P.asIdeal ^ j) := by
  refine torsionBySet_le_torsionBySet_of_subset ?_
  simpa using Ideal.pow_le_pow_right h

--  TODO rename to `primary`.
variable (M)
/--
The `P`-primary component of a module `M`. -/
def IsDedekindDomain.HeightOneSpectrum.Primary := (⨆ i : ℕ, torsionBySet A M ↑(P.asIdeal ^ i))

@[simp]
theorem IsDedekindDomain.HeightOneSpectrum.Primary_mem (x : M) :
    x ∈ P.Primary M ↔ ∃ n, x ∈ torsionBySet A M ↑(P.asIdeal ^ n) := by
  simp only [Primary, mem_torsionBySet_iff, SetLike.coe_sort_coe, Subtype.forall]
  constructor
  · intro a
    rw [Submodule.mem_iSup_of_directed] at a
    · simpa using a
    · simp [Directed]
      intro x y
      use max x y
      aesop (add safe torsion_prime_pow_le)
  · aesop (add norm Submodule.mem_iSup)

theorem IsDedekindDomain.HeightOneSpectrum.Primary_map_mem
    {M₂ M₃ : Type*} [AddCommGroup M₂] [AddCommGroup M₃] [Module A M₂]
    [Module A M₃] (φ : M₂ →ₗ[A] M₃) (c : Primary M₂ P) : φ c ∈ Primary M₃ P := by
  simp_all only [Primary_mem, mem_torsionBySet_iff, SetLike.coe_sort_coe,
  Subtype.forall]
  obtain ⟨val, property⟩ := c
  simp_all only
  simp_all only [Primary_mem, mem_torsionBySet_iff, SetLike.coe_sort_coe, Subtype.forall]
  obtain ⟨w, h⟩ := property
  use w
  intro a ha
  specialize h a ha
  rw [← LinearMap.map_smul φ a val]
  simp_all

-- TODO rename
def IsDedekindDomain.HeightOneSpectrum.Primary.map {M₂ M₃ : Type*} [AddCommGroup M₂] [AddCommGroup M₃] [Module A M₂]
    [Module A M₃] (φ : M₂ →ₗ[A] M₃) : P.Primary M₂ →ₗ[A] P.Primary M₃ :=
  (φ.domRestrict (P.Primary M₂)).codRestrict (P.Primary M₃) (fun c ↦
    by simpa only [LinearMap.domRestrict_apply] using Primary_map_mem P φ c)

theorem IsDedekindDomain.HeightOneSpectrum.Primary.map_ker_eq  (M₂ M₃ : Type*) [AddCommGroup M₂]
    [AddCommGroup M₃] [Module A M₂] [Module A M₃] (φ : M₂ →ₗ[A] M₃) :
    (Primary.map P φ).ker.map (Primary M₂ P).subtype =
      (P.Primary φ.ker).map φ.ker.subtype := by
  aesop (add norm [map, Subtype.ext_iff])

end AddCommMonoid

section AddCommGroup

variable [AddCommGroup M] [Module A M]

@[simp]
theorem Submodule.disjoint_add_eq_zero {N₁ N₂ : Submodule A M} (hD : Disjoint N₁ N₂)
    (x y : M) (hx : x ∈ N₁) (hy : y ∈ N₂) : x + y = 0 ↔ x = 0 ∧ y = 0 := by
  aesop (add norm [disjoint_def, add_eq_zero_iff_eq_neg])

theorem Submodule.disjoint_sum_eq_zero {ι : Type*} [DecidableEq ι] {n : ι → Submodule A M}
    {m : ι → M} (s : Finset ι) (hD : s.SupIndep fun i => n i) (hmem : ∀ i ∈ s, m i ∈ n i) :
    ∑ x ∈ s, m x = 0 ↔ ∀ x ∈ s, m x = 0 := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s hns ih =>
    rw [Finset.sum_insert hns]
    specialize ih (Finset.SupIndep.subset hD (by simp : s ⊆ insert a s)) (by simp_all)
    simp_all only [Finset.mem_insert, forall_eq_or_imp, ← ih]
    rw [Submodule.disjoint_add_eq_zero (A := A)
      (N₂ := ⨆ x ∈ s, n x) ?_ (m a) (∑ x ∈ s, m x) (hmem.1) (sum_mem_biSup hmem.2)]
    rw [Finset.supIndep_iff_disjoint_erase] at hD
    specialize hD a (by simp)
    rwa [Finset.erase_insert hns, Finset.sup_eq_iSup s fun i => n i] at hD


end AddCommGroup

end CommRing

section IsDedekindDomain

variable [AddCommGroup M] [Module A M]
variable [IsDedekindDomain A]

-- Maybe this is in the updated version
-- (π : (P.intValuation).Uniformizer)

-- #synth Valuation.IsRankOneDiscrete (P.valuation K)

open Function Submodule Module IsDedekindDomain

@[simp]
theorem IsDedekindDomain.HeightOneSpectrum.pow_sup_pow_eq_top (P Q : HeightOneSpectrum A)
    (hPQ : P ≠ Q) (n m : ℕ) : P.asIdeal ^ n ⊔ Q.asIdeal ^ m = ⊤ := by
  apply Ideal.pow_sup_pow_eq_top'
  refine Ideal.IsMaximal.coprime_of_ne P.isMaximal Q.isMaximal
    (by simpa [HeightOneSpectrum.ext_iff] using hPQ)

open DirectSum IsDedekindDomain Submodule Module HeightOneSpectrum Set

variable {e : ℕ} (h0 : e ≠ 0) --{π : A} (hπ : π ∈ P.asIdeal) (hπ2 : π ∉ P.asIdeal ^ 2)

theorem Ideal.iInf_heightOneSpectrum_factorization (I : Ideal A) (h0 : I ≠ 0) :
    I = ⨅ i : HeightOneSpectrum A, i.maxPowDividing I := by
  nth_rw 1 [← Ideal.finprod_heightOneSpectrum_factorization h0]
  classical
  rw [finprod_def, dif_pos (Ideal.finite_mulSupport h0), Ideal.mul_eq_inf_of_coprime_finset]
  · ext x
    constructor
    · simp only [Finite.mem_toFinset, mem_mulSupport, one_eq_top, ne_eq, Submodule.mem_iInf]
      intro h i
      by_cases i.maxPowDividing I = ⊤ <;> simp_all
    · aesop
  · intro x hx y hy hxy
    apply IsDedekindDomain.HeightOneSpectrum.pow_sup_pow_eq_top _ _ hxy

set_option maxHeartbeats 0 in
theorem iSup_Primary_eq_top (h : IsTorsion A M) :
    ⨆ P : HeightOneSpectrum A, P.Primary M = ⊤ := by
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

open Classical

variable (A M) in
theorem primary_iSupIndep :
    iSupIndep fun P : HeightOneSpectrum A => Primary M P := by
  rw [iSupIndep_iff_finset_sum_eq_zero_imp_eq_zero]
  intro s p h d
  by_cases hNempt : s.Nonempty
  · simp only [Primary_mem] at h
    have (n : ℕ) := supIndep_torsionBySet_ideal (S := s) (R := A) (M := M) (p := fun P => P.asIdeal ^ n) ?_
    · intro i hs
      rw [Subtype.forall'] at h
      rw [Classical.skolem] at h
      obtain ⟨f, hf⟩ := h
      let m := (s.attach.sup fun i => f i)
      have m_prop : ∀ i : s, f i ≤ m := by
        intro i
        apply Finset.le_sup (s.mem_attach i)
      rw [← Finset.sum_attach s p,
        Submodule.disjoint_sum_eq_zero (M := M) (A := A)
          (n := (fun Pr : HeightOneSpectrum A ↦ torsionBySet A M ↑(Pr.asIdeal ^ m)) ∘
          (Function.Embedding.subtype (fun x ↦ x ∈ s)))] at d
      · simpa using d ⟨i, hs⟩
      · specialize this m
        rw [Finset.supIndep_iff_disjoint_erase] at ⊢ this
        simp only [Finset.mem_attach, forall_const, Subtype.forall]
        intro a b
        convert this a b
        rw [← Finset.sup_map,
          Finset.map_erase, Embedding.subtype_apply, Finset.attach_map_val]
      · simp only [Subtype.forall, Finset.mem_attach, forall_const] at ⊢ hf
        intro P hP
        specialize hf P hP
        apply torsion_prime_pow_le P (f ⟨P, hP⟩) m (m_prop _) hf
    · intro P hP Q hQ hPQ
      rw [IsDedekindDomain.HeightOneSpectrum.pow_sup_pow_eq_top P Q hPQ]
  · simp_all

theorem primary_isInternal (h : IsTorsion A M) :
    IsInternal (fun P : HeightOneSpectrum A ↦ P.Primary M) := by
  rw [isInternal_submodule_iff_iSupIndep_and_iSup_eq_top fun P => Primary M P]
  refine ⟨primary_iSupIndep A M, iSup_Primary_eq_top h⟩

open Classical

-- TODO : PR this
-- A version of `prod_eq_mul_prod_diff_singleton'` like
-- `prod_eq_single` is to `prod_eq_single_of_mem`.
@[to_additive]
theorem Finset.prod_eq_mul_prod_diff_singleton' {ι M : Type*} [CommMonoid M] [DecidableEq ι]
    {s : Finset ι} (i : ι) (f : ι → M) (h : i ∉ s → f i = 1) : ∏ x ∈ s, f x = f i * ∏ x ∈ s \ {i}, f x := by
  by_cases hs : i ∈ s
  · convert (s.prod_inter_mul_prod_diff {i} f).symm
    simp [hs]
  · simp_all
    apply Finset.prod_congr <;> aesop

open Classical

-- TODO: Think about and clean this proof
theorem IsDedekindDomain.HeightOneSpectrum.Primary.map_surjective (M₂ M₃ : Type*)
    [AddCommGroup M₂] [AddCommGroup M₃] [Module A M₂] [Module A M₃]
    (hM₂ : IsTorsion A M₂) (hM₃ : IsTorsion A M₃) (φ : M₂ →ₗ[A] M₃) (hf : Surjective φ) :
    Surjective (Primary.map P φ) := by
  rintro ⟨y, hy⟩
  obtain ⟨b, rfl⟩ := hf y
  simp only [Primary_mem, mem_torsionBySet_iff, SetLike.coe_sort_coe, Subtype.forall] at hy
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
    rw [add_comm] at this
    rw [← sub_eq_of_eq_add this]
    obtain hf' := congr(φ $hf)
    simp [DFinsupp.lsum_apply_apply, DFinsupp.sumAddHom_apply, DFinsupp.sum] at hf'
    rw [hf']
    apply Submodule.sub_mem _ hy (Primary_map_mem _ _ _)
  · rw [Submodule.mem_biSup_iff_exists_dfinsupp]
    use (DFinsupp.mapRange (fun Q : HeightOneSpectrum A ↦ Primary.map Q φ) (by simp) f)
    rw [DFinsupp.lsum_apply_apply]
    rw [DFinsupp.sumAddHom_apply, DFinsupp.sum]
    simp
    rw [Finset.erase_eq]
    apply Finset.sum_congr_of_eq_on_inter
    · intro a ha hne
      simp
      simp at ha
      intro h
      simp at hne
      by_cases hfa : f a = 0
      · simp [hfa]
      · grind
    · simp
      intro a ha hne hnfa
      by_contra!
      suffices ¬(Primary.map a φ) (f a) = 0 by grind
      rw [Subtype.ext_iff]
      simpa [Primary.map, LinearMap.codRestrict_apply, LinearMap.domRestrict_apply]
    · simp
      intro a ha hne hnfa hne
      rw [if_neg hne]
      rfl

-- #check (valuation K P).integer
-- #check π.val

-- TODO : add `Ideal.span_singleton_le_iff_mem` to simp set.
@[simp]
theorem uniformizer_count (π : A) (hπ : π ∈ P.asIdeal) (hπ2 : π ∉ P.asIdeal ^ 2) :
    Multiset.count P.asIdeal (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {(π : A)})) = 1 := by
  rw [Ideal.count_normalizedFactors_eq] <;> aesop (add norm Ideal.span_singleton_le_iff_mem)

-- Do we need this?
theorem primary_of_torsion_eq_inf (I : Ideal A) :
    (P.Primary (torsionBySet A M ↑I)).map (Submodule.subtype _) =
    (P.Primary M) ⊓ (torsionBySet A M ↑I) := by
  ext x : 1
  simp_all only [mem_map, Primary_mem, mem_torsionBySet_iff, SetLike.coe_sort_coe, Subtype.forall,
    subtype_apply, Subtype.exists, SetLike.mk_smul_mk, mk_eq_zero, exists_and_left, exists_prop,
    exists_eq_right_right, mem_inf]

theorem primary_torsion_disjoin (I : Ideal A) (hD : P.asIdeal ⊔ I = ⊤) :
    P.Primary (torsionBySet A M ↑I) = ⊥ := by
  apply Submodule.map_injective_of_injective (Submodule.subtype_injective (torsionBySet A M ↑I))
  simp [primary_of_torsion_eq_inf]
  have (n : ℕ) : Disjoint (torsionBySet A M ↑(P.asIdeal ^ n)) (torsionBySet A M ↑I) :=
    Submodule.disjoint_torsionBySet_ideal _ _ (M := M) (Ideal.pow_sup_eq_top hD)
  ext x
  simp only [mem_inf, Primary_mem, mem_torsionBySet_iff, SetLike.coe_sort_coe, Subtype.forall,
    mem_bot]
  constructor
  · rintro ⟨⟨n, hn⟩, h₂⟩
    specialize this n
    simp_all only [disjoint_def, mem_torsionBySet_iff, SetLike.coe_sort_coe, Subtype.forall,
      smul_zero, implies_true]
  · simp_all

set_option maxHeartbeats 0 in
theorem primary_sup (N₁ N₂ : Submodule A M) (hD : Disjoint N₁ N₂) :
    (P.Primary ↥(N₁ ⊔ N₂)).map (N₁ ⊔ N₂).subtype = ((P.Primary N₁).map
      N₁.subtype) ⊔ (P.Primary N₂).map N₂.subtype := by
  ext x
  simp_all only [ mem_map, Primary_mem, mem_torsionBySet_iff, SetLike.coe_sort_coe, Subtype.forall,
    subtype_apply, Subtype.exists, SetLike.mk_smul_mk, mk_eq_zero, exists_and_left, exists_prop,
    exists_eq_right_right]
  apply Iff.intro
  · intro a
    obtain ⟨left, right⟩ := a
    obtain ⟨w, h⟩ := left
    rw [Submodule.mem_sup] at ⊢ right
    obtain ⟨y, hy, z, hz, rfl⟩ := right
    simp at h
    refine ⟨y, ?_, z, ?_, rfl⟩
    · simp [hy]
      use w
      intro a ha
      specialize h a ha
      rw [Submodule.disjoint_add_eq_zero hD (a • y) (a • z) ?_ ?_] at h
      · simp_all
      · exact Submodule.smul_mem N₁ a hy
      · exact Submodule.smul_mem N₂ a hz
    · simp [hz]
      use w
      intro a ha
      specialize h a ha
      rw [Submodule.disjoint_add_eq_zero hD (a • y) (a • z) ?_ ?_] at h
      · simp_all
      · exact Submodule.smul_mem N₁ a hy
      · exact Submodule.smul_mem N₂ a hz
  · intro a
    rw [Submodule.mem_sup] at a
    obtain ⟨y, hy, z, hz, rfl⟩ := a
    simp at hz hy
    obtain ⟨⟨n₁, hy⟩, hymem⟩ := hy
    obtain ⟨⟨n₂, hz⟩, hzmem⟩ := hz
    apply And.intro
    · use (max n₁ n₂)
      intro a ha
      specialize hy a (Ideal.pow_le_pow_right (by simp : n₁ ≤ max n₁ n₂) ha)
      specialize hz a (Ideal.pow_le_pow_right (by simp : n₂ ≤ max n₁ n₂) ha)
      simp_all
    · rw [Submodule.mem_sup]; use y, hymem, z, hzmem


/--
Let `P` be a maximal ideal of `A` and `π ∈ P - P²`, then
`torsionBySet A M ↑(P ^ e) = P.Primary (torsionBySet A M ↑(Ideal.span π ^ e))` -/
theorem l135 [IsDedekindDomain A] (π : A) (hP : π ∈ P.asIdeal) (hP2 : π ∉ P.asIdeal ^ 2) :
    torsionBySet A M ↑(P.asIdeal ^ e) = (P.Primary (torsionBySet A M ↑(Ideal.span {π ^ e}))).map
      (torsionBySet A M ↑(Ideal.span {π ^ e})).subtype := by
  have hnbot : (Ideal.span {π ^ e}) ≠ ⊥ := by simp [uniformizer_ne_zero _ _ hP hP2]
  have := Ideal.eq_prime_pow_mul_coprime hnbot P.asIdeal
  simp [← Ideal.span_singleton_pow, uniformizer_count P hP hP2] at this
  obtain ⟨Q, hcoprime, heq⟩ := this
  rw [← Ideal.span_singleton_pow, heq]
  ext x
  rw [Ideal.mul_eq_inf_of_coprime (Ideal.pow_sup_eq_top hcoprime)]
  rw [← Submodule.sup_torsionBySet_ideal_eq_torsionBySet_inf _ _ (Ideal.pow_sup_eq_top hcoprime)]
  rw [primary_sup, primary_torsion_disjoin M P Q hcoprime]
  · simp_all only [ne_eq, Ideal.span_singleton_eq_bot, pow_eq_zero_iff', not_and, Decidable.not_not,
      mem_torsionBySet_iff, SetLike.coe_sort_coe, Subtype.forall, Submodule.map_bot, bot_le, sup_of_le_left, mem_map,
      Ideal.Primary_mem, subtype_apply, Subtype.exists, SetLike.mk_smul_mk, mk_eq_zero, exists_and_left, exists_prop,
      exists_eq_right_right, iff_and_self]
    intro a
    apply Exists.intro
    · intro a_1 b
      apply a
      exact b
  · apply Submodule.disjoint_torsionBySet_ideal
    apply (Ideal.pow_sup_eq_top hcoprime)

-- def mulByUnif : torsionBySet A M ↑(P.asIdeal ^ e) →ₗ[A] torsionBySet A M ↑(P.asIdeal ^ (e - 1)) where
--   toFun x := ⟨π • x, pi_mul_pow_mem P h0 hπ x⟩
--   map_add' x y := by simp
--   map_smul' a x := by simpa using smul_comm π a (x : M)

variable {π : A}

-- TODO : rename
variable (π e M) in
def mulByUnifπ : torsionBySet A M ↑(Ideal.span {π ^ (e + 1)}) →ₗ[A] torsionBySet A M ↑(Ideal.span {π ^ (e)}) where
  toFun x := ⟨π • x, pi_mul_pow_mem_π e x⟩
  map_add' x y := by simp
  map_smul' a x := by simpa using smul_comm π a (x : M)

set_option maxHeartbeats 0 in
theorem mulByUnifπ_surj (hπ : π ∈ P.asIdeal) (hπ2 : π ∉ P.asIdeal^2) [DivisibleBy M A] :
    Surjective ⇑(mulByUnifπ M e π) := by
  unfold mulByUnifπ
  intro y
  have := smul_right_surj_of_divisibleBy M A (n := π) (uniformizer_ne_zero P π hπ hπ2)
  specialize this y
  obtain ⟨a, ha⟩ := this
  use ⟨a, ?_⟩
  · simp_all
  · obtain ⟨y, hy⟩ := y
    simp
    intro b hb
    simp at hy
    simp_all
    subst ha
    simp_all
    rw [Ideal.mem_span_singleton'] at hb
    obtain ⟨w, rfl⟩ := hb
    rw [pow_succ]
    rw [← mul_assoc]
    specialize hy (w * π ^ e) (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self (π ^ e)))
    rwa [mul_smul]

theorem mulByUnifπ_ker_eq : ((mulByUnifπ M e π)).ker.map (Submodule.subtype _) =
    torsionBySet A M (Ideal.span {π}) := by
  ext x
  simp_all only [mulByUnifπ, mem_map, LinearMap.mem_ker, LinearMap.coe_mk, AddHom.coe_mk, mk_eq_zero, subtype_apply,
    Subtype.exists, mem_torsionBySet_iff, Subtype.forall, Ideal.mem_span_singleton', forall_exists_index,
    forall_apply_eq_imp_iff, mul_smul, exists_and_left, exists_prop, exists_eq_right_right, SetLike.coe_sort_coe]
  constructor
  · simp_all only [smul_zero, implies_true]
  · intro h
    specialize h 1
    cases e <;> simp_all [pow_succ, mul_smul]

theorem Ideal.Primary.map_ker_mulByUnifπ [IsDedekindDomain A] : (((Primary.map P (mulByUnifπ M e π)).ker).map (Submodule.subtype _)).map (Submodule.subtype _) =
    (Primary (↥(torsionBySet A M ↑(Ideal.span {π}))) P).map (Submodule.subtype _) := by
  rw [Primary.map_ker_eq, ← mulByUnifπ_ker_eq (e := e) (π := π)]
  ext x
  simp_all only [mem_map, Primary_mem, mem_torsionBySet_iff, SetLike.coe_sort_coe, Subtype.forall,
    subtype_apply, Subtype.exists, SetLike.mk_smul_mk, mk_eq_zero, LinearMap.mem_ker, exists_and_left, exists_prop,
    exists_eq_right_right, exists_and_right, exists_eq_right]

theorem Nat.card_submodule_map_subtype (N₁ : Submodule A M) (N₂ : Submodule A N₁) :
    Nat.card (Submodule.map N₁.subtype N₂) = Nat.card N₂ := by
  rw [← coe_setOf, SetLike.setOf_mem_eq, map_coe, card_image_of_injective (by simp),
    SetLike.coe_sort_coe]

theorem Ideal.Primary.map_ker_mulByUnifπ_card [IsDedekindDomain A] : Nat.card (Primary.map P (mulByUnifπ M e π)).ker =
    Nat.card (Primary (↥(torsionBySet A M ↑(Ideal.span {π}))) P) := by
  simpa only [Nat.card_submodule_map_subtype] using
    congr(Nat.card $(Ideal.Primary.map_ker_mulByUnifπ (M := M) P (e := e) (π := π)))

attribute [-simp] Primary_mem mem_torsionBySet_iff mem_map

-- surely there is a better proof of this (or it alreayd exsits)
theorem IsTorsion.torsionBySet [IsDomain A] (I : Ideal A) (hs : I ≠ ⊥) :
    IsTorsion A ↥(torsionBySet A M I) := by
  rintro ⟨a, ha⟩
  simp only [Submodule.torsionBySet, mem_sInf, mem_image, SetLike.mem_coe, forall_exists_index,
    and_imp, forall_apply_eq_imp_iff₂, mem_torsionBy_iff, ne_eq, SetLike.mk_smul_of_tower_mk,
    mk_eq_zero, Subtype.exists, Submonoid.mk_smul, mem_nonZeroDivisors_iff_ne_zero,
    exists_prop, Submodule.eq_bot_iff] at ha hs ⊢
  push_neg at hs
  obtain ⟨y, hmem, h0⟩ := hs
  use y, h0, ha y hmem

theorem torsionBySet.prime_pow_succ_card (e : ℕ) [IsDedekindDomain A] [DivisibleBy M A] :
    Nat.card (torsionBySet A M ↑(P.asIdeal ^ (e + 1))) =
    Nat.card (torsionBySet A M ↑(P.asIdeal ^ e)) * Nat.card (torsionBySet A M ↑P.asIdeal) := by
  obtain ⟨π, hπ, hπ2⟩ := exists_uniformizer P
  rw [l135 M P hπ hπ2]
  rw [l135 M P hπ hπ2]
  have := l135 M P hπ hπ2 (e := 1)
  rw [pow_one, pow_one] at this
  rw [this]
  clear this
  simp only [Nat.card_submodule_map_subtype]
  rw [← Ideal.Primary.map_ker_mulByUnifπ_card M P (e := e) (π := π)]
  rw [← Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective
    ((Ideal.Primary.map P (mulByUnifπ M e π)).toAddMonoidHom) _).toEquiv]
  · -- Note: replacing `simp` by `rfl` here breaks this!! This is quite weird.
    rw [show ↥(Ideal.Primary.map P (mulByUnifπ M e π)).ker =
      ((Ideal.Primary.map P (mulByUnifπ M e π)).toAddMonoidHom).ker by simp,
      ← AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup]
  · simp only [LinearMap.toAddMonoidHom_coe]
    apply Ideal.Primary.map_surjective _ _ _ ?_ ?_ _ (mulByUnifπ_surj M P hπ hπ2) <;>
      exact IsTorsion.torsionBySet _ _ (by simp [uniformizer_ne_zero _ _ hπ hπ2])

-- GOAL:
example [IsDedekindDomain A] (e : ℕ) (h0 : e ≠ 0) [DivisibleBy M A] :
  Nat.card (Submodule.torsionBySet A M (P.asIdeal ^ e : Ideal A))
    = (Nat.card (Submodule.torsionBySet A M P.asIdeal)) ^ e := by
  rcases e with _ | e
  · simp_all
  · clear h0
    induction e with
    | zero => simp
    | succ n ih =>
      rw [Nat.pow_add_one (Nat.card ↥(torsionBySet A M ↑P.asIdeal)) (n + 1)]
      rw [← ih, torsionBySet.prime_pow_succ_card]

end IsDedekindDomain

end PPRimaryComponent
