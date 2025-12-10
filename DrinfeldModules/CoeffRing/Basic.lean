import DrinfeldModules.ForMathlib.FieldTheory.RatFunc.Basic
import DrinfeldModules.CoeffRing.Defs
import DrinfeldModules.ForMathlib.NumberTheory.FunctionField.Rosen.PrimeDegreeFinite
import DrinfeldModules.ForMathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.Algebra.Polynomial.Degree.CardPowDegree
import Mathlib.NumberTheory.ClassNumber.Finite

/-
TODO :
- add `Algebra.self_mem_adjoin_singleton` to simp set
-/

set_option autoImplicit false -- DO NOT DELETE BEFORE PRing

section adjoin

noncomputable section

-- TODO : PR this (`A[a] → A(↑a)`) with the other two maps (`A[a] → A[↑a]`) and (`A(a) → A(↑a)`).

open IntermediateField

variable {A B C : Type*} [Field A] [CommRing B] [Field C] [Algebra A B] [Algebra B C] [Algebra A C]

variable [IsScalarTower A B C] (a : B)

variable (C) in
def RingHom.adjoin_algebraMapEquiv [FaithfulSMul B C] :
    Algebra.adjoin A {a} ≃+* Algebra.adjoin A {(algebraMap B C) a} := by
  apply RingEquiv.ofBijective (RingHom.ofAlgebra.adjoin_algebraMap a)
  refine (Function.bijective_iff_existsUnique ⇑(ofAlgebra.adjoin_algebraMap a)).mpr ?_
  intro y
  induction y using Algebra.adjoin_singleton_induction with | f p =>
  use ⟨p.aeval a, by simp⟩
  constructor
  · ext
    simp [Polynomial.aeval_algebraMap_apply]
  · intro y hy
    simp_all [Subtype.eq_iff, Polynomial.aeval_algebraMap_apply]

-- `A[a] → A[↑a]`
-- `A(a) → A(↑a)`

-- `A[a] → A(↑a)`
-- Xavier: How should we PR this? (Is there a more general statement that would subsume this?)
-- I think this is ok, but it should be in the `IntermediateField` namespace (added)
noncomputable def RingHom.algebraAdjoinAdjoinAlgebraMap :
    Algebra.adjoin A {a} →+* A⟮((algebraMap B C) a)⟯ := by
  apply RingHom.comp _ (RingHom.ofAlgebra.adjoin_algebraMap (A := A) (C := C) a)
  exact (Subalgebra.inclusion <| algebra_adjoin_le_adjoin A {((algebraMap B C) a)}).toRingHom

instance algebraAdjoinAdjoin.algebraMap : Algebra (Algebra.adjoin A {a}) A⟮(algebraMap B C) a⟯ :=
  RingHom.toAlgebra (RingHom.algebraAdjoinAdjoinAlgebraMap _)

instance : SMul (Algebra.adjoin A {a}) A⟮(algebraMap B C) a⟯ :=
  (algebraAdjoinAdjoin.algebraMap _).toSMul

instance : IsScalarTower (Algebra.adjoin A {a}) A⟮(algebraMap B C) a⟯ C :=
  IsScalarTower.of_algebraMap_eq' (by rfl)

end

end adjoin

section Polynomial

variable (R : Type*) [CommRing R]

variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]

variable (L : Type*) [Field L] [Algebra R L] {v : Valuation L Γ}

open Polynomial in
lemma valuation_aeval_monomial_le_valuation_pow
  (hv : ∀ a : R, a ≠ 0 → v (algebraMap R L a) ≤ 1) (w : L) (n : ℕ) {a : R} (ha : a ≠ 0) :
    v ((monomial n a).aeval w) ≤ (v w) ^ n := by
  simp [← C_mul_X_pow_eq_monomial, map_mul, map_pow]
  refine mul_le_of_le_one_left' (hv a ha)

open Polynomial in
theorem valuation_aeval_le_valuation_X_pow_natDegree_of_one_lt_valuation_X (w : L)
    (hpos : 1 < v w) (hv : ∀ a : R, a ≠ 0 → v (algebraMap R L a) ≤ 1)
    {p : Polynomial R} : v (p.aeval w) ≤ v w ^ p.natDegree := by
  nth_rw 1 [as_sum_range p, map_sum]
  apply Valuation.map_sum_le _
  · intro i hi
    simp
    refine mul_le_of_le_one_of_le ?_ ?_
    · by_cases h : p.coeff i = 0
      · simp_all
      · apply hv _ h
    · refine pow_le_pow_right₀ ?_ ?_
      · exact hpos.le
      · exact Finset.mem_range_succ_iff.mp hi

end Polynomial

universe u

noncomputable section

open IsDedekindDomain.HeightOneSpectrum Polynomial WithZero

variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]

-- NOTE: I have changed `Type*` to `Type u` because of problems with universes (TODO: generalize)
variable (Fq : Type*) [Field Fq] (F : Type u) [Field F] (v : Valuation F Γ)

variable {F}

lemma RatFunc.denom_eq_one_of_adic_valuations_le_one {K : Type*} [Field K] (B : Type*) [CommRing B]
    [Algebra B (RatFunc K)] [DecidableEq (RatFunc K)] [Fintype K]
    (hB : ∀ (x : B) (w : Valuation (RatFunc K) ℤᵐ⁰) [IsTrivialOnConstants K w] [w.IsRankOneDiscrete]
      (_ : ¬ w.IsEquiv (FunctionField.inftyValuation K)), w (algebraMap B (RatFunc K) x) ≤ 1) :
    ∀ (x : B), (algebraMap B (RatFunc K) x).denom = 1 := by
  revert hB
  contrapose!
  rintro ⟨b, hb1⟩
  have hb0 : ((algebraMap B (RatFunc K)) b).denom ≠ 0 :=
    RatFunc.denom_ne_zero ((algebraMap B (RatFunc K)) b)
  obtain ⟨p, hp_irred, hp_dvd⟩ :
      ∃ p, Irreducible p ∧ p ∣ ((algebraMap B (RatFunc K)) b).denom := by
    apply WfDvdMonoid.exists_irreducible_factor _ hb0
    rwa [(RatFunc.monic_denom _).isUnit_iff]
  set mp : IsDedekindDomain.HeightOneSpectrum K[X] :=
    ofPrime (Ideal.prime_span_singleton_iff.mpr hp_irred.prime)
  have hmp : mp.asIdeal = Ideal.span {p} := rfl
  use b, mp.valuation _
  rw [← RatFunc.num_div_denom ((algebraMap B (RatFunc K)) b), Valuation.map_div,
    div_eq_mul_inv]
  have : 1 ≤ mp.valuation _ ((algebraMap _ (RatFunc K)) ((algebraMap B (RatFunc K)) b).num) := by
    rw [← not_lt, valuation_lt_one_iff_dvd, hmp, span_singleton_dvd_span_singleton_iff_dvd]
    exact fun this ↦ Irreducible.not_isUnit hp_irred
      (IsCoprime.isUnit_of_dvd' (RatFunc.isCoprime_num_denom _) this hp_dvd)
  rw [eq_of_le_of_ge (valuation_le_one mp _) this, one_mul,
    one_lt_inv₀ (by simp [Valuation.pos_iff, hb0]), valuation_lt_one_iff_dvd, hmp,
    span_singleton_dvd_span_singleton_iff_dvd]
  exact ⟨inferInstance, isRankOneDiscrete_valuation _ mp,
    RatFunc.adicValuation_not_isEquiv_infty_valuation mp, hp_dvd⟩

open Function Multiplicative Set Valuation

lemma polynomial_isCoeffRing [DecidableEq (RatFunc Fq)] [Fintype Fq] :
    IsCoeffRing Fq (FunctionField.inftyValuation Fq) Fq[X] where
  reg p w hw htw hwv := by
    obtain ⟨u, hu, _⟩ := RatFunc.valuation_isEquiv_adic_of_not_isEquiv_infty_of_fintype hwv
    rw [Valuation.IsEquiv.le_one_iff_le_one hu]
    exact valuation_le_one u p
  univ B _ _ hB := by
    have hdenom : ∀ (x : B), (algebraMap B (RatFunc Fq) x).denom = 1 := by
      apply RatFunc.denom_eq_one_of_adic_valuations_le_one _
      convert hB
    have hnum (x : B) : (algebraMap B (RatFunc Fq) x).num = (algebraMap B (RatFunc Fq) x) := by
      conv_rhs => rw [← RatFunc.num_div_denom (algebraMap B (RatFunc Fq) x)]
      simp only [hdenom, _root_.map_one, div_one, RatFunc.coePolynomial]
    set f : B →+* Fq[X] := {
      toFun x       := (algebraMap B (RatFunc Fq) x).num
      map_one'      := by simp only [_root_.map_one, RatFunc.num_one]
      map_mul' x y  :=  by simpa using RatFunc.mul_num_of_denom_eq_one (hdenom x) (hdenom y)
      map_zero'     := by simp only [_root_.map_zero, RatFunc.num_zero]
      map_add' x y  := by simpa using RatFunc.add_num_of_denom_eq_one (hdenom x) (hdenom y)
    } with hf
    use f
    ext x
    simp only [hf, RingHom.coe_comp, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
      Function.comp_apply]
    rw [← RatFunc.coePolynomial, hnum x]

section ClassGroup

variable [Algebra Fq F]

-- def w : Valuation (RatFunc Fq) ℤᵐ⁰ where
--   toFun f         := v (algebraMap (RatFunc Fq) F f)
--   map_zero'       := by simp
--   map_one'        := by simp
--   map_mul'        := by simp
--   map_add_le_max' := by simp

-- omit [Algebra Fq F] [Fintype Fq] [FunctionField Fq F] in
-- lemma w_def (f : RatFunc Fq) : w Fq v f = v (algebraMap (RatFunc Fq) F f) := rfl

open IntermediateField

variable [v.IsRankOneDiscrete]

--TODO: reorganize file

variable [Fintype Fq]

lemma Polynomial.aeval_pole_injective :
    Injective (aeval (R := Fq) (coeffRing.pole Fq v)).toRingHom:= by
  set x := coeffRing.pole Fq v with hx_def
  rw [RingHom.injective_iff_ker_eq_bot, RingHom.ker_eq_bot_iff_eq_zero]
  intro p hp
  by_cases hd : p.natDegree = 0
  · rw [eq_C_of_natDegree_eq_zero hd] at hp ⊢
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C, _root_.map_eq_zero] at hp
    rwa [C_eq_zero]
  · by_contra hp0
    have hp_val : v ((aeval x.val).toRingHom p) = 0 := by simp_all
    have h1 : v ((algebraMap Fq F) p.leadingCoeff) = 1 :=
      FiniteField.valuation_algebraMap_eq_one _ _ (leadingCoeff_ne_zero.mpr hp0)
    have hpv0 : v x ≠ 0 := ne_of_gt (lt_trans zero_lt_one
      (IsCoeffRing.exists_pole Fq v (coeffRing Fq v)).choose_spec)
    have hvd : ∀ {d : ℕ} (hd : d ∈ p.support),
        v ((algebraMap Fq F) (p.coeff d) * x ^ d) = v x ^ d := by
      intro d hd
      rw [Valuation.map_mul, _root_.map_pow, FiniteField.valuation_algebraMap_eq_one _ _
        (mem_support_iff.mp hd), one_mul]
    have hlc : v ((algebraMap Fq F) (p.coeff p.natDegree) * x ^ p.natDegree) =
        (v x) ^ p.natDegree := hvd (natDegree_mem_support_of_nonzero hp0)
    have hp_val' : v ((aeval x.val).toRingHom p) =
        v ((algebraMap Fq F) p.leadingCoeff * x ^ p.natDegree) := by
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_def, eval₂_def]
      apply map_sum_eq_of_lt _ (natDegree_mem_support_of_nonzero hp0)
      intro d hd
      have hd' : d ∈ p.support := by
        rw [← Finset.mem_coe] at hd ⊢
        exact mem_of_subset_of_mem (by simp only [Finset.coe_sdiff, diff_subset]) hd
      rw [hvd hd', hlc, pow_lt_pow_iff_right₀ ]
      · simp only [Finset.mem_sdiff, mem_support_iff, ne_eq, Finset.mem_singleton] at hd
        exact lt_of_le_of_ne (le_natDegree_of_mem_supp d hd') hd.2
      · exact (IsCoeffRing.exists_pole Fq v (coeffRing Fq v)).choose_spec
    simp only [h1, Valuation.map_mul, one_mul, Valuation.map_pow] at hp_val'
    rw [hp_val', pow_eq_zero_iff hd] at hp_val
    exact absurd hp_val hpv0

lemma Polynomial.aeval_algebraMap_pole_injective :
    Injective (aeval (R := Fq) (algebraMap _ F (coeffRing.pole Fq v))).toRingHom:= by
  intro a₁ a₂ h
  apply Polynomial.aeval_pole_injective Fq v (FaithfulSMul.algebraMap_injective _ F _)
  simpa [Polynomial.aeval_algebraMap_apply] using h

-- TODO: rename
set_option linter.unusedSectionVars false in --TODO: remove
lemma Polynomial.transcendental_pole : Transcendental Fq (coeffRing.pole Fq v) :=
    transcendental_iff_injective.mpr (Polynomial.aeval_pole_injective ..)

-- TODO: rename
lemma Polynomial.transcendental_algebraMap_pole : Transcendental Fq (algebraMap _ F (coeffRing.pole Fq v)) :=
    transcendental_iff_injective.mpr (Polynomial.aeval_algebraMap_pole_injective _ _)

-- TODO: rename
abbrev R_aux : Subalgebra Fq (coeffRing Fq v) := Algebra.adjoin Fq {(coeffRing.pole Fq v)}

abbrev K_aux : IntermediateField Fq F :=
  IntermediateField.adjoin Fq {algebraMap (coeffRing Fq v) F (coeffRing.pole Fq v)}

def Polynomial.algEquiv_R_aux :
    Fq[X] ≃ₐ[Fq] (R_aux Fq v) :=
  ((Transcendental.equivPolynomialRangeAEval _ (Polynomial.transcendental_pole _ _))).trans
    ((Algebra.equivRangeAevalAdjoinSingleton (R := Fq) (coeffRing.pole Fq v)))

set_option linter.unusedSectionVars false in
lemma val_le_one_of_not_isEquiv (x : Algebra.adjoin Fq {(coeffRing.pole Fq v).val} )
    {v' : Valuation F Γ} [IsTrivialOnConstants Fq v'] [v'.IsRankOneDiscrete] (hv' : ¬v'.IsEquiv v) :
    v' ((Algebra.adjoin Fq {(coeffRing.pole Fq v).val} ).val.toRingHom x) ≤ 1 := by
  have hx : x.val ∈ Algebra.adjoin Fq {(coeffRing.pole Fq v).val}  := x.2
  simp only [Algebra.adjoin_singleton_eq_range_aeval, AlgHom.mem_range] at hx
  obtain ⟨p, hp⟩ := hx
  have heq : ((Algebra.adjoin Fq {(coeffRing.pole Fq v).val} ).val.toRingHom x) = (x : F) := rfl
  rw [heq, ← hp]
  simp only [Polynomial.aeval_def, Polynomial.eval₂_def]
  apply Valuation.map_sum_le
  intro n hn
  rw [Valuation.map_mul, Valuation.map_pow]
  have h1 : v' ((algebraMap Fq F) (p.coeff n)) = 1 :=
    FiniteField.valuation_algebraMap_eq_one _ _ (Polynomial.mem_support_iff.mp hn)
  rw [h1, one_mul]
  exact pow_le_one₀ zero_le' ((coeffRing.pole Fq v).prop v' hv')

#check integralClosure (coeffRing Fq v) F

example (w : Valuation F Γ) [w.IsRankOneDiscrete] [IsTrivialOnConstants Fq w] (hw : ¬w.IsEquiv v) :
    algebraMap _ F (coeffRing.pole Fq v) ∈ w.integer := by
  simp only [integer, Subring.mem_mk, Subsemiring.mem_mk, Submonoid.mem_mk, Subsemigroup.mem_mk,
    mem_setOf_eq]
  apply IsCoeffRing.reg Fq (v := v) _ _ hw


lemma R_aux_le_integer (w : Valuation F Γ) [w.IsRankOneDiscrete] [IsTrivialOnConstants Fq w]
    (hw : ¬w.IsEquiv v) : ((R_aux Fq v).toSubring.map (algebraMap _ F)) ≤ w.integer := by
  intro x hx
  simp_all
  obtain ⟨hx, hhx'⟩ := hx
  exact hx w hw

lemma R_aux_le_integer_apply (w : Valuation F Γ) [w.IsRankOneDiscrete] [IsTrivialOnConstants Fq w]
    (hw : ¬w.IsEquiv v) (x : R_aux Fq v) :
    w (algebraMap _ F x) ≤ 1 := by
  apply R_aux_le_integer (Γ := Γ) Fq (w := w) (v := v) hw _
  use x
  exact ⟨Subtype.coe_prop x, rfl⟩

theorem integralClosure_R_aux_le_integer (w : Valuation F Γ) [w.IsRankOneDiscrete]
    [IsTrivialOnConstants Fq w] (hw : ¬w.IsEquiv v) :
    (integralClosure (R_aux Fq v) F).toSubring ≤ w.integer := by
  intro x hx
  simp [integer]
  rw [Subalgebra.mem_toSubring] at hx
  rw [show
      (x ∈ integralClosure (↥(R_aux Fq v)) F) =
        ∃ p, p.Monic ∧ eval₂ (algebraMap (↥(R_aux Fq v)) F) x p = 0
      from rfl] at hx
  obtain ⟨p, hpm, heq⟩ := hx
  have hdeg : 1 ≤ p.natDegree := by
    by_contra!
    simp [] at this
    rw [Polynomial.natDegree_eq_zero] at this
    obtain ⟨a, rfl⟩ := this
    simp at heq
    grind [Polynomial.Monic.ne_zero_of_C]
  by_contra!
  rw [← Polynomial.eraseLead_add_C_mul_X_pow p] at heq
  simp [-Polynomial.eraseLead_add_C_mul_X_pow] at heq
  replace heq : eval₂ (algebraMap (↥(R_aux Fq v)) F) x p.eraseLead =
    - (algebraMap (↥(R_aux Fq v)) F) p.leadingCoeff * x ^ p.natDegree := by grind
  replace heq := congr(w $heq)
  simp [Monic.leadingCoeff hpm] at heq
  obtain hle := valuation_aeval_le_valuation_X_pow_natDegree_of_one_lt_valuation_X (R_aux Fq v)
    (Γ := Γ) F x this (fun _ _ ↦ R_aux_le_integer_apply Fq v w hw _) (p := p.eraseLead)
  simp [aeval] at hle
  rw [heq, pow_le_pow_iff_right₀ this] at hle
  replace hle := le_trans hle (p.eraseLead_natDegree_le)
  grind

theorem integralClosure_R_aux_le_iInf_integer  :
    (integralClosure (R_aux Fq v) F).toSubring ≤
      ⨅ (x : { w : Valuation F Γ // w.IsRankOneDiscrete ∧ IsTrivialOnConstants Fq w ∧
            ¬ w.IsEquiv v }) , x.val.integer := by
  rw [le_iInf_iff]
  rintro ⟨w, _, _, hw⟩
  apply integralClosure_R_aux_le_integer Fq (hw := hw)

theorem iInf_integer_eq_coeffRing :
    ⨅ (x : { w : Valuation F Γ // w.IsRankOneDiscrete ∧ IsTrivialOnConstants Fq w ∧
      ¬ w.IsEquiv v }) , x.val.integer = (coeffRing Fq v).toSubring := by
  ext x
  constructor
  · intro hx
    rw [Subring.mem_iInf] at hx
    intro w ht hd hw
    exact hx ⟨w, hd, ht, hw⟩
  · intro hx
    rw [Subring.mem_iInf]
    rintro ⟨w, _, _, hw⟩
    exact hx w hw




-- I am not sure if Rosen 14.5 is the easiest proof.
instance inst_isIntegralClosure :
    IsIntegralClosure (coeffRing Fq v) (R_aux Fq v) F where
  algebraMap_injective := (injective_codRestrict Subtype.property).mp fun ⦃a₁ a₂⦄ a => a
  isIntegral_iff := by
    intro x
    refine ⟨fun hx ↦ ?_, fun ⟨y, hy⟩ ↦ ?_⟩
    · sorry
    · sorry

/- We are working with the following extensions.
     `Fq(↑p)`
    /      |
`Fq[p] ≃ Fq[↑p]`
-/

instance : Algebra (R_aux Fq v) (RatFunc Fq) :=
  ((algebraMap _ _).comp (Polynomial.algEquiv_R_aux Fq v).symm.toRingHom).toAlgebra

instance : SMul (R_aux Fq v) (RatFunc Fq) := Algebra.toSMul

instance : Algebra (R_aux Fq v) (K_aux Fq v) := by
  unfold R_aux K_aux
  apply RingHom.toAlgebra
  apply RingHom.algebraAdjoinAdjoinAlgebraMap (coeffRing.pole Fq v)

instance : Algebra (Algebra.adjoin Fq {algebraMap _ F (coeffRing.pole Fq v)}) (K_aux Fq v) := by
  unfold K_aux
  apply RingHom.toAlgebra
  exact (Subalgebra.inclusion <| algebra_adjoin_le_adjoin _ {((algebraMap _ _) _)}).toRingHom

instance : IsFractionRing (R_aux Fq v) (K_aux Fq v) := by
  rw [IsFractionRing.isFractionRing_iff_of_base_ringEquiv (K_aux Fq v)
    (RingHom.adjoin_algebraMapEquiv (A := Fq) F (coeffRing.pole Fq v))]
  convert algebraAdjoinAdjoin.instIsFractionRingSubtypeMemSubalgebraAdjoinAdjoin Fq
      {(algebraMap (↥(coeffRing Fq v)) F) (coeffRing.pole Fq v)}
  rw [Algebra.compHom_algebraMap_eq (↥(K_aux Fq v))
      (RingHom.adjoin_algebraMapEquiv F (coeffRing.pole Fq v)).toRingHom]
  simp [RingHom.comp_assoc]
  rfl

instance : IsScalarTower (R_aux Fq v) (K_aux Fq v) F :=
  inferInstance

def RatFunc.ringEquiv_K_aux : RatFunc Fq ≃+* (K_aux Fq v) :=
  IsFractionRing.ringEquivOfRingEquiv (Polynomial.algEquiv_R_aux Fq v).toRingEquiv

section IsNoetherian

-- TODO: PR these generalizations

theorem isNoetherian_of_surjective' {R S M P : Type*} [Semiring R] [Semiring S] (σ : R →+* S)
    [RingHomSurjective σ]
    [AddCommMonoid M] [AddCommMonoid P] [Module R M] [Module S P] (f : M →ₛₗ[σ] P)
    (hf : LinearMap.range f = ⊤) [IsNoetherian R M] :
    IsNoetherian S P :=
  ⟨fun s =>
    have : (s.comap f).map f = s := Submodule.map_comap_eq_self <| hf.symm ▸ le_top
    this ▸ (IsNoetherian.noetherian _).map _⟩

theorem isNoetherian_of_linearEquiv' {R S M P : Type*} [Semiring R] [Semiring S] (σ : R →+* S)
    {σ' : S →+* R} [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
    [AddCommMonoid M] [AddCommMonoid P] [Module R M] [Module S P] (f : M ≃ₛₗ[σ] P)
    [IsNoetherian R M]  : IsNoetherian S P :=
  isNoetherian_of_surjective' σ f.toLinearMap f.range

theorem LinearEquiv.isNoetherian_iff' {R S M P : Type*} [Semiring R] [Semiring S] (σ : R →+* S)
    {σ' : S →+* R} [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
    [AddCommMonoid M] [AddCommMonoid P] [Module R M] [Module S P] (f : M ≃ₛₗ[σ] P) :
     IsNoetherian R M ↔ IsNoetherian S P :=
  ⟨fun _ ↦ isNoetherian_of_linearEquiv' σ f, fun _ ↦ isNoetherian_of_linearEquiv' σ' f.symm⟩

end IsNoetherian

local instance {R S : Type*} [CommRing S] [CommRing R] (e : R ≃+* S) :
    RingHomInvPair e.toRingHom e.symm.toRingHom where
  comp_eq := by simp
  comp_eq₂ := by simp

def RingHom.toLinearMap {R S : Type*} [CommRing S] [CommRing R] (e : R ≃+* S) :
    R ≃ₛₗ[e.toRingHom] S where
  toFun r        := e r
  map_add' r r'  := by simp
  map_smul' r r' := by simp
  invFun s       := e.symm s
  left_inv r     := by simp
  right_inv s    := by simp

-- TODO: PR
lemma Ring.dimensionLEOne_iff {R : Type*} [CommRing R] :
    Ring.DimensionLEOne R ↔ ∀ {p : Ideal R}, p ≠ ⊥ → p.IsPrime → p.IsMaximal :=
  ⟨fun _ _ a a_1 ↦ Ring.DimensionLEOne.maximalOfPrime a a_1, fun h ↦ ⟨h⟩⟩

theorem RingEquiv.dimensionLEOne {R S : Type*} [CommRing R] [CommRing S]
    [hS : Ring.DimensionLEOne S] (e : R ≃+* S) :
    Ring.DimensionLEOne R where
  maximalOfPrime {P} hP_ne hP_prime := by
    rw [← Ideal.map_comap_eq_self_of_equiv e.symm P,
      Ideal.isMaximal_map_iff_of_bijective _ e.symm.bijective]
    apply (Ring.dimensionLEOne_iff.mp hS) ?_ (P.comap_isPrime e.symm)
    simp [Ideal.map_eq_bot_iff_of_injective e.injective, hP_ne]

theorem RingEquiv.isNoetherianRing {R S : Type*} [CommRing R] [CommRing S]
    [hS : IsNoetherianRing S] (e : R ≃+* S) :
    IsNoetherianRing R := by
  rw [isNoetherianRing_iff, LinearEquiv.isNoetherian_iff' e.toRingHom (RingHom.toLinearMap e)]
  exact hS

theorem RingEquiv.isIntegral_of {R S : Type*} [CommRing R] [CommRing S]
    (hS : ∀ {x : FractionRing S}, IsIntegral S x → ∃ y, (algebraMap S (FractionRing S)) y = x)
    (e : R ≃+* S) {x : FractionRing R} (hx : IsIntegral R x) :
    ∃ y, (algebraMap R (FractionRing R)) y = x := by
  set e' : FractionRing R ≃+* FractionRing S := IsFractionRing.ringEquivOfRingEquiv e with he'
  have hx' : IsIntegral S (e' x) := by
    let : Algebra R S := e.toRingHom.toAlgebra
    have heq (r : R) : (algebraMap R S) r = e r := rfl
    have (r : R) : (algebraMap R (FractionRing S)) r =
        (algebraMap S (FractionRing S)) (algebraMap R S r) := rfl
    rw [he', RingEquiv.isIntegral_iff e.symm]
    · let f : FractionRing R ≃ₐ[R] FractionRing S :=
      { e' with
        commutes' r := by  simp [he', this, heq] }
      exact (isIntegral_algEquiv f).mpr hx
    · ext s
      simp [this, heq, apply_symm_apply]
  obtain ⟨y', hy'⟩ := hS hx'
  use e.symm y'
  rw [← IsFractionRing.ringEquivOfRingEquiv_algebraMap (K := FractionRing S) e.symm, hy', he',
    ← IsFractionRing.ringEquivOfRingEquiv_symm, symm_apply_apply]

theorem RingEquiv.isDedekindDomain {R S : Type*} [CommRing S] [hS : IsDedekindDomain S]
    [CommRing R] (e : R ≃+* S) : IsDedekindDomain R := by
  rw [isDedekindDomain_iff R (FractionRing R)]
  refine ⟨MulEquiv.isDomain _ (e : R ≃* S), RingEquiv.isNoetherianRing e,
    RingEquiv.dimensionLEOne e, ?_⟩
  rw [isDedekindDomain_iff S (FractionRing S)] at hS
  exact RingEquiv.isIntegral_of hS.2.2.2 e

instance : IsDedekindDomain (R_aux Fq v) :=
  (Polynomial.algEquiv_R_aux Fq v).symm.isDedekindDomain

instance inst_algebra : Algebra (R_aux Fq v) (coeffRing Fq v) := by
  exact (R_aux Fq v).toAlgebra

instance : SMul (R_aux Fq v) (coeffRing Fq v) := (inst_algebra Fq v).toSMul

instance inst_isScalarTower : IsScalarTower (R_aux Fq v) (coeffRing Fq v) F :=
  IsScalarTower.subalgebra Fq (coeffRing Fq v) F (R_aux Fq v)

local instance : Algebra (RatFunc Fq) (K_aux Fq v) :=
  (RatFunc.ringEquiv_K_aux Fq v).toRingHom.toAlgebra

variable [Algebra (RatFunc Fq) F] [FunctionField Fq F] [IsScalarTower Fq (RatFunc Fq) F]

local instance : FiniteDimensional (K_aux Fq v) F := by
  unfold K_aux
  apply FunctionField.finiteDimensional_of_transcendental
  apply Polynomial.transcendental_algebraMap_pole

variable [Algebra.IsSeparable (K_aux Fq v) F]

instance coeffRing_isDedekindDomain : IsDedekindDomain ↥(coeffRing Fq v) :=
  IsIntegralClosure.isDedekindDomain (R_aux Fq v) (K_aux Fq v) F (coeffRing Fq v)

set_option linter.unusedSectionVars false -- TODO: remove
include Fq in
lemma IsCoeffRing.isDedekindDomain [IsRankOneDiscrete v] (A : Type u) [CommRing A]
    [Algebra A F] [FaithfulSMul A F] [IsCoeffRing Fq v A] : IsDedekindDomain A :=
  (isCoeffRingEquivCoeffRing Fq v A).isDedekindDomain

instance : Algebra.IsIntegral ↥(R_aux Fq v) ↥(coeffRing Fq v) :=
  --exact IsIntegralClosure.isIntegral_algebra _ F -- slower?
  Algebra.isIntegral_def.mpr fun x ↦ IsIntegralClosure.isIntegral _ F x

instance inst_isAlgebraic :
    Algebra.IsAlgebraic (R_aux Fq v) (coeffRing Fq v) := Algebra.IsIntegral.isAlgebraic

def Equiv.EuclideanDomain {R S : Type*} [EuclideanDomain S] [Nontrivial R] [CommRing R]
    (f : R ≃+* S) : EuclideanDomain R :=
  EuclideanDomain.mk (fun s s' ↦ f.symm (EuclideanDomain.quotient (f s) (f s')))
    (fun _ ↦ by simp only [_root_.map_zero, EuclideanDomain.quotient_zero])
    (fun s s' ↦ f.symm (EuclideanDomain.remainder (f s) (f s')))
    (by
      intro s s'
      have hs : s = f.symm (f s) := EquivLike.inv_apply_eq.mp rfl
      have hs' : s' = f.symm (f s') := EquivLike.inv_apply_eq.mp rfl
      nth_rewrite 1 [hs']
      nth_rewrite 3 [hs]
      simp only [← _root_.map_mul, ← _root_.map_add, EuclideanDomain.quotient_mul_add_remainder_eq])
    (fun s s' ↦ EuclideanDomain.r (f s) (f s'))
    (RelEmbedding.wellFounded (RelEmbedding.mk f.toEquiv.toEmbedding (by aesop))
      (EuclideanDomain.r_wellFounded))
    (by
      intro _ _ hs'
      rw [RingEquiv.apply_symm_apply]
      exact EuclideanDomain.remainder_lt _ ((RingEquiv.map_ne_zero_iff f).mpr hs'))
    (by
      simp only [map_mul]
      exact fun _ _ h ↦ EuclideanDomain.mul_left_not_lt _ ((RingEquiv.map_ne_zero_iff f).mpr h))

instance : EuclideanDomain ↥(R_aux Fq v) :=
  Equiv.EuclideanDomain (S := Fq[X]) (Polynomial.algEquiv_R_aux Fq v).symm

-- TODO: generalize to R ≃+* S

def abv : AbsoluteValue ↥(R_aux Fq v) ℤ where
  toFun r  := Polynomial.cardPowDegree ((Polynomial.algEquiv_R_aux Fq v).symm r)
  map_mul' := by simp
  nonneg'  := by simp
  eq_zero' := by simp
  add_le' r s := by
    rw [map_add]
    exact AbsoluteValue.add_le cardPowDegree ((algEquiv_R_aux Fq v).symm r)
        ((algEquiv_R_aux Fq v).symm s)

-- This should follow from Polynomial.cardPowDegreeIsAdmissible.

def habv : (abv Fq v).IsAdmissible (R := R_aux Fq v) where
  map_lt_map_iff' {r} {s} := sorry
  card x := sorry
  exists_partition' := sorry

-- Almost there, but need transcendental_pole for the right type.
instance : Infinite ↥(R_aux Fq v) := by
  apply Transcendental.infinite (R := Fq)
  swap
  · use coeffRing.pole Fq v
    exact Algebra.self_mem_adjoin_singleton Fq (coeffRing.pole Fq v)
  · by_contra!
    simp [Transcendental] at this
    apply Polynomial.transcendental_pole Fq v
    apply IsAlgebraic.algebraMap this

set_option pp.instances true in
instance fintype_classGroup' :
    Fintype (ClassGroup (coeffRing Fq v)) := by
  classical
  exact ClassGroup.fintypeOfAdmissibleOfFinite (K_aux Fq v) F (habv Fq v)

/- def AlgEquiv.classGroupEquiv  {R P P' : Type*} [CommRing R] {S : Submonoid R} [CommRing P]
    [IsDomain P] [Algebra R P] [CommRing P'] [IsDomain P'] [Algebra R P'] (g : P ≃ₐ[R] P')  :
    ClassGroup P ≃* ClassGroup P' := by
  let f : FractionalIdeal S P ≃+* FractionalIdeal S P' := FractionalIdeal.mapEquiv g
  let f : FractionalIdeal (nonZeroDivisors P) P ≃+* FractionalIdeal (nonZeroDivisors P') P' := by
    sorry
  sorry
  /- simp only [ClassGroup]
  refine
    QuotientGroup.congr (toPrincipalIdeal R (FractionRing R)).range
      (toPrincipalIdeal S (FractionRing S)).range ?e ?he
  · exact Units.mapEquiv (FractionalIdeal.equiv_of_ringEquiv f)
  · sorry
  --refine Units.mapEquiv ?e.h -/ -/

def RingEquiv.classGroupEquiv  {P P' : Type*} [CommRing P] [IsDomain P] [CommRing P'] [IsDomain P']
    (g : P ≃+* P') : ClassGroup P ≃* ClassGroup P' := by
  sorry

include Fq in
lemma finite_classGroup [IsRankOneDiscrete v] (A : Type u) [CommRing A] [IsDomain A]
    [Algebra A F] [FaithfulSMul A F] [IsCoeffRing Fq v A] :
    Finite (ClassGroup A) :=
  Finite.of_equiv _ (RingEquiv.classGroupEquiv (isCoeffRingEquivCoeffRing Fq v A)).symm.toEquiv

-- TODO: add namespaces in this file

def IsCoeffRing.classNumber [IsRankOneDiscrete v] (A : Type u) [CommRing A] [IsDomain A]
    [Algebra A F] [FaithfulSMul A F] [IsCoeffRing Fq v A] : ℕ :=
  Nat.card (ClassGroup A)

-- I am surprised we do not have this.
def IsCoeffRing.isDomain [IsRankOneDiscrete v] (A : Type u) [CommRing A] [Algebra A F]
  [FaithfulSMul A F] [IsCoeffRing Fq v A] : IsDomain A := sorry

end ClassGroup

section IsFractionRing

variable [Fintype Fq] [Algebra Fq F] [Algebra (RatFunc Fq) F] [FunctionField Fq F]
    [IsScalarTower Fq (RatFunc Fq) F] [v.IsRankOneDiscrete] {A : Type u} [CommRing A] [Algebra A F]
    [FaithfulSMul A F] [IsCoeffRing Fq v A]

variable {Fq v} in
instance inst_isFractionRing  : IsFractionRing (coeffRing Fq v) F :=
  letI : FiniteDimensional (↥(K_aux Fq v)) F := by exact
    instFiniteDimensionalSubtypeMemIntermediateFieldK_aux Fq v
  IsIntegralClosure.isFractionRing_of_finite_extension
    (R_aux Fq v) (K_aux Fq v) F (coeffRing Fq v)


def IsCoeffRing.isFractionRing : IsFractionRing A F := by
  rw [IsFractionRing.isFractionRing_iff_of_base_ringEquiv F (isCoeffRingEquivCoeffRing Fq v A)]
  convert inst_isFractionRing
  congr 1
  simp only [RingEquiv.toRingHom_eq_coe, Algebra.algebraMap_self, Subalgebra.toSubsemiring_subtype,
    RingHomCompTriple.comp_eq]
  ext x
  obtain ⟨y, hy⟩ := (isCoeffRingEquivCoeffRing Fq v A).surjective x
  rw [show x = isCoeffRingEquivCoeffRing Fq v A y by rw [hy]]
  simp only [RingHom.coe_comp, RingHom.coe_coe, comp_apply, RingEquiv.symm_apply_apply,
    Subalgebra.coe_val]
  rw [isCoeffRingEquivCoeffRing_apply]
  all_goals aesop

end IsFractionRing
