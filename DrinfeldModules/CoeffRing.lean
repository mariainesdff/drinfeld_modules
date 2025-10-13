import DrinfeldModules.ForMathlib.NumberTheory.FunctionField.Ostrowski
import Mathlib.NumberTheory.ClassNumber.Finite
import Mathlib.RingTheory.Valuation.Discrete.Basic

set_option autoImplicit false -- DO NOT DELETE BEFORE PRing

noncomputable section

open WithZero

/- TODO : probably PR this.-/
section RatFunc

variable {K : Type} [Field K] {x y : RatFunc K}

theorem RatFunc.mul_denom_eq_one (hx : x.denom = 1) (hy : y.denom = 1) :
    (x * y).denom = 1 := by
  apply Polynomial.Monic.eq_one_of_isUnit (RatFunc.monic_denom _) (isUnit_of_dvd_one _)
  convert RatFunc.denom_mul_dvd x y
  simp only [hx, hy, mul_one]

theorem RatFunc.mul_num_of_denom_eq_one (hx : x.denom = 1) (hy : y.denom = 1) :
    (x * y).num = x.num * y.num := by
  simpa [mul_one, hx, hy, RatFunc.mul_denom_eq_one hx hy] using RatFunc.num_denom_mul x y

theorem RatFunc.add_denom_eq_one (hx : x.denom = 1) (hy : y.denom = 1) :
    (x + y).denom = 1 := by
  apply Polynomial.Monic.eq_one_of_isUnit (RatFunc.monic_denom _) (isUnit_of_dvd_one _)
  convert RatFunc.denom_add_dvd x y
  simp only [hx, hy, mul_one]

theorem RatFunc.add_num_of_denom_eq_one (hx : x.denom = 1) (hy : y.denom = 1) :
    (x + y).num = x.num + y.num := by
  simpa [mul_one, hx, hy, RatFunc.add_denom_eq_one hx hy] using RatFunc.num_denom_add x y

open IsDedekindDomain.HeightOneSpectrum Multiplicative Polynomial Valuation
--TODO: move
instance [DecidableEq (RatFunc K)] : IsRankOneDiscrete (FunctionField.inftyValuation K) := sorry
/- where
/- TODO : Can we optimize this?-/ -- Yes, you can use IsRankOneDiscreteOfExistsUniformizer.
  surj := by
    rw [Function.Surjective]
    rintro (- | m)
    · use 0
      simp only [FunctionField.inftyValuation_apply, FunctionField.inftyValuationDef,
      ↓reduceIte]
      rfl
    use (RatFunc.X^(toAdd m : ℤ) : RatFunc K)
    rw [FunctionField.inftyValuation_apply, FunctionField.inftyValuation.X_pow K (toAdd m)]
    rfl -/

/- TODO: Rename -/
lemma coeffRing_univ_denom (B : Type) [CommRing B] [Algebra B (RatFunc K)]
    [DecidableEq (RatFunc K)]
    (hB : ∀ (x : B) (w : Valuation (RatFunc K) ℤᵐ⁰)
      (_ : ¬ w.IsEquiv (FunctionField.inftyValuation K)), w (algebraMap B (RatFunc K) x) ≤ 1) :
    ∀ (x : B), (algebraMap B (RatFunc K) x).denom = 1 := by
  revert hB
  sorry
  /- contrapose!
  rintro ⟨b, hb⟩
  have hb0 : ((algebraMap B (RatFunc K)) b).denom ≠ 0 :=
    RatFunc.denom_ne_zero ((algebraMap B (RatFunc K)) b)
  use b
  obtain ⟨p, hpi, hpdvd⟩ := WfDvdMonoid.exists_irreducible_factor
    (mt (fun hb ↦ (Monic.eq_one_of_isUnit (RatFunc.monic_denom _) hb)) hb) hb0
  set mp := IsDedekindDomain.HeightOneSpectrum.ofPrime (R := K[X]) (by sorry) --hpi.prime
  use mp.valuation _
  refine ⟨RatFunc.adicValuation_not_isEquiv_infty_valuation mp, ?_⟩
  rw [← RatFunc.num_div_denom ((algebraMap B (RatFunc K)) b), Valuation.map_div,
    div_eq_mul_inv]
  have : 1 ≤ mp.valuation _ ((algebraMap _ (RatFunc K)) ((algebraMap B (RatFunc K)) b).num) := by
    sorry/- rw [← not_lt, valuation_lt_one_iff_dvd, --IsDedekindDomain.HeightOneSpectrum.ofIrreducible_element_asIdeal,
        span_singleton_dvd_span_singleton_iff_dvd]
    exact fun this ↦ Irreducible.not_isUnit hpi
      (IsCoprime.isUnit_of_dvd' (RatFunc.isCoprime_num_denom _) this hpdvd) -/
  rw [eq_of_le_of_ge (valuation_le_one mp _) this, one_mul,
    one_lt_inv₀ (by simp [Valuation.pos_iff, hb0]), valuation_lt_one_iff_dvd,
    /- IsDedekindDomain.HeightOneSpectrum.ofIrreducible_element_asIdeal, span_singleton_dvd_span_singleton_iff_dvd-/]
  sorry --exact hpdvd -/

end RatFunc

open Function Multiplicative Set Valuation

section CoeffRing

-- NOTE: I have changed `Type*` to `Type` because of problems with universes (TODO: revert)
variable (Fq : Type) [Field Fq] [Fintype Fq] (F : Type) [Field F] [Algebra (RatFunc Fq) F]
  [FunctionField Fq F] (v : Valuation F ℤᵐ⁰)

def coeffRing : Subring F where
  carrier   := {x : F | ∀ (w : Valuation F ℤᵐ⁰) (_ : ¬ w.IsEquiv v), w x ≤ 1}
  mul_mem'  := fun hx hy w hw ↦ by
    simp only [mem_setOf_eq, _root_.map_mul] at hx hy ⊢
    exact mul_le_one₀ (hx w hw) (WithZero.zero_le _) (hy w hw)
  one_mem'  := by simp [mem_setOf_eq, _root_.map_one, le_refl, implies_true]
  add_mem' ha hb w hw := le_trans (w.map_add _ _) (max_le (ha w hw) (hb w hw))
  zero_mem' := by simp [mem_setOf_eq, _root_.map_zero, zero_le', implies_true]
  neg_mem'  := by simp [mem_setOf_eq, Valuation.map_neg, imp_self, implies_true]

-- Q : Is this the right universal property?
class IsCoeffRing (A : Type) [CommRing A] [Algebra A F] : Prop where
  /- Injectivity. -/
  inj : Injective (algebraMap A F)
  /- Regularity condition. -/
  reg : ∀ (x : A) (w : Valuation F ℤᵐ⁰) (_ : ¬ w.IsEquiv v), w (algebraMap A F x) ≤ 1
  /- Universal condition. -/
  univ : ∀ (B : Type) [CommRing B] [Algebra B F],
    (∀ (x : B) (w : Valuation F ℤᵐ⁰) (_ : ¬ w.IsEquiv v), w (algebraMap B F x) ≤ 1) →
    ∃ (f : B →+* A), algebraMap B F = (algebraMap A F).comp f

lemma IsCoeffRing.exists_nontrivial
    /- [IsNontrivial v] or  (hv : ∃ x : F, v x ≠ 0 ∧ v x ≠ 1) instead of IsRankOneDiscrete?-/
    [IsRankOneDiscrete v] (A : Type) [CommRing A] [Algebra A F]
    [IsCoeffRing F v A] :
    ∃ a : A, v (algebraMap A F a) ≠ 0 ∧ v (algebraMap A F a) ≠ 1 := sorry

lemma coeffRing_isCoeffRing : IsCoeffRing F v (coeffRing F v) where
  inj := FaithfulSMul.algebraMap_injective (↥(coeffRing F v)) F
  reg  := by
    rintro ⟨x, hx⟩ w hw hwv
    simp only [coeffRing, ← Subring.mem_carrier, mem_setOf_eq] at hx
    exact hx w hw hwv
  univ := fun B _ _ hB ↦ by
    use RingHom.codRestrict (algebraMap B F) (coeffRing F v) hB; rfl

lemma polynomialRing_isCoeffRing [DecidableEq (RatFunc Fq)] :
    IsCoeffRing (RatFunc Fq) (FunctionField.inftyValuation Fq) (Polynomial Fq) where
  inj := RatFunc.algebraMap_injective Fq
  reg p w hw hwv := by
   sorry/-  obtain ⟨u, rfl⟩ := RatFunc.OstrowskiFqT_regular _ hwv
    exact IsDedekindDomain.HeightOneSpectrum.valuation_le_one u p -/
  univ B _ _ hB := by
    have hdenom : ∀ (x : B), (algebraMap B (RatFunc Fq) x).denom = 1 := coeffRing_univ_denom _ hB
    have hnum (x : B) : (algebraMap B (RatFunc Fq) x).num = (algebraMap B (RatFunc Fq) x) := by
      conv_rhs => rw [← RatFunc.num_div_denom (algebraMap B (RatFunc Fq) x)]
      simp only [hdenom, _root_.map_one, div_one, RatFunc.coePolynomial]
    set f : B →+* Polynomial Fq := {
      toFun     := fun x ↦ (algebraMap B (RatFunc Fq) x).num
      map_one'  := by simp only [_root_.map_one, RatFunc.num_one]
      map_mul'  := fun x y ↦ by simpa using RatFunc.mul_num_of_denom_eq_one (hdenom x) (hdenom y)
      map_zero' := by simp only [_root_.map_zero, RatFunc.num_zero]
      map_add'  := fun x y ↦ by simpa using RatFunc.add_num_of_denom_eq_one (hdenom x) (hdenom y)
    } with hf
    use f
    ext x
    simp only [hf, RingHom.coe_comp, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
      Function.comp_apply]
    rw [← RatFunc.coePolynomial, hnum x]

section Injective

-- TODO: PR
theorem Function.Injective.right_cancellable {α β γ : Sort*} {f : β → γ} (hf : Injective f)
    {g₁ g₂ : α → β} :
    f ∘ g₁ = f ∘ g₂ ↔ g₁ = g₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  ext x
  by_contra hx
  have h' : f ∘ g₁ ≠ f ∘ g₂ := by
    simp only [ne_eq, funext_iff, comp_apply, not_forall]
    exact ⟨x, fun a => hx (hf a)⟩
  exact h' h

-- TODO: PR
theorem RingHom.Injective.right_cancellable {α β γ : Type*} [Ring α] [Ring β] [Ring γ]
    {f : β →+* γ} (hf : Injective f) {g₁ g₂ : α →+* β} :
    f.comp g₁ = f.comp g₂ ↔ g₁ = g₂ := by
  simp only [comp, mk.injEq, MonoidHom.mk.injEq, OneHom.mk.injEq]
  rw [Function.Injective.right_cancellable hf]
  simp only [DFunLike.coe_fn_eq]

end Injective

section ClassGroup

variable {F}

-- NOTE: I have changed `Type*` to `Type` because of problems with universes (TODO: revert)
def isCoeffRingEquivCoeffRing /- [IsRankOneDiscrete v]  -/(A : Type) [CommRing A] [Algebra A F]
    [hA: IsCoeffRing F v A] : A ≃+* (coeffRing F v) := by
  refine RingEquiv.ofBijective (RingHom.codRestrict (algebraMap A F) (coeffRing F v) hA.2) ?_
  obtain ⟨f, hf⟩ := (coeffRing_isCoeffRing F v).3 A hA.2
  obtain ⟨g, hg⟩ := hA.3 _ (coeffRing_isCoeffRing F v).2
  have hf_eq : f = (RingHom.codRestrict (algebraMap A F) (coeffRing F v) hA.2) := by
    ext; simp only [hf, RingHom.codRestrict_apply, RingHom.coe_comp, comp_apply]; rfl
  rw [← hf_eq]
  refine bijective_iff_has_inverse.mpr ⟨g, ?_, ?_⟩
  · have : g.comp f = RingHom.id _ := by
      nth_rewrite 1 [hg, RingHom.comp_assoc, ← RingHom.comp_id (algebraMap A F)] at hf
      exact ((RingHom.Injective.right_cancellable hA.inj).mp hf).symm
    rw [Function.leftInverse_iff_comp]
    simp only [RingHom.ext_iff, RingHom.coe_comp, comp_apply, RingHom.id_apply] at this
    ext x
    simpa only [comp_apply, id_eq] using this x
  · have : RingHom.id _ = f.comp g := by
      nth_rewrite 1 [hf, RingHom.comp_assoc,
        ← RingHom.comp_id (algebraMap (coeffRing F v) F)] at hg
      exact ((RingHom.Injective.right_cancellable ((coeffRing_isCoeffRing F v) ).inj).mp hg)
    rw [Function.rightInverse_iff_comp]
    simp only [RingHom.ext_iff, RingHom.id_apply, RingHom.coe_comp, comp_apply] at this
    ext x
    simpa only [comp_apply, id_eq, SetLike.coe_eq_coe] using (this x).symm

lemma isCoeffRingEquivCoeffRing_apply /- [IsRankOneDiscrete v] -/ (A : Type) [CommRing A] [Algebra A F]
    [hA: IsCoeffRing F v A] (a : A) :
    isCoeffRingEquivCoeffRing v A a = RingHom.codRestrict (algebraMap A F) (coeffRing F v) hA.2 a :=
  rfl

def w : Valuation (RatFunc Fq) ℤᵐ⁰ where
  toFun := fun f ↦ v (algebraMap (RatFunc Fq) F f)
  map_zero'       := by simp
  map_one'        := by simp
  map_mul'        := by simp
  map_add_le_max' := by simp

omit [Fintype Fq] [FunctionField Fq F] in
lemma w_def (f : RatFunc Fq) : w Fq v f = v (algebraMap (RatFunc Fq) F f) := rfl

lemma exists_pole : ∃ (x : F), x ∈ coeffRing F v ∧ v x > 1 := sorry

open IntermediateField

variable [Algebra Fq F] [IsScalarTower Fq (RatFunc Fq) F]

-- This is isomorphic to Fq[t]
--def R_aux : Subring (RatFunc Fq) := coeffRing (RatFunc Fq) (w Fq v)
abbrev R_aux : Subalgebra Fq F := Algebra.adjoin Fq {(exists_pole v).choose}

-- TODO: move
def RingEquiv.ofInjective {R S : Type*} [Ring R] [Ring S]
    {f : R →+* S} (hf : Function.Injective f) :
    R ≃+* ↥f.range :=
  RingEquiv.ofLeftInverse (hf.hasLeftInverse.choose_spec)

--TODO: reorganize file
omit [Algebra (RatFunc Fq) F] [FunctionField Fq F] [IsScalarTower Fq (RatFunc Fq) F] in
lemma Polynomial.aeval_pole_injective :
    Injective (aeval (R := Fq) (exists_pole v).choose).toRingHom:= by
  set x := (exists_pole v).choose with hx_def
  rw [RingHom.injective_iff_ker_eq_bot, RingHom.ker_eq_bot_iff_eq_zero]
  intro p hp
  by_cases hd : p.natDegree = 0
  · rw [eq_C_of_natDegree_eq_zero hd] at hp ⊢
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C, _root_.map_eq_zero] at hp
    rwa [C_eq_zero]
  · by_contra hp0
    have hp_val : v ((aeval x).toRingHom p) = 0 := by
      rw [hp, Valuation.map_zero]
    have h1 : v ((algebraMap Fq F) p.leadingCoeff) = 1 :=
      FiniteField.valuation_algebraMap_eq_one _ _ (leadingCoeff_ne_zero.mpr hp0)
    have hpv0 : v x ≠ 0 := ne_of_gt (lt_trans zero_lt_one (exists_pole v).choose_spec.2)
    have hvd : ∀ {d : ℕ} (hd : d ∈ p.support),
        v ((algebraMap Fq F) (p.coeff d) * x ^ d) = v x ^ d := by
      intro d hd
      rw [Valuation.map_mul, _root_.map_pow, FiniteField.valuation_algebraMap_eq_one _ _
        (mem_support_iff.mp hd), one_mul]
    have hlc : v ((algebraMap Fq F) (p.coeff p.natDegree) * x ^ p.natDegree) =
        (v x) ^ p.natDegree := hvd (natDegree_mem_support_of_nonzero hp0)
    have hp_val' : v ((aeval x).toRingHom p) =
        v ((algebraMap Fq F) p.leadingCoeff * x ^ p.natDegree) := by
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_def, eval₂_def]
      apply map_sum_eq_of_lt _ (natDegree_mem_support_of_nonzero hp0)
      · simp only [hlc, ne_eq, not_false_eq_true,
          pow_eq_zero_iff', not_and_of_not_left _ hpv0]
      · intro d hd
        have hd' : d ∈ p.support := by
          rw [← Finset.mem_coe] at hd ⊢
          exact mem_of_subset_of_mem (by simp only [Finset.coe_sdiff, diff_subset]) hd
        rw [hvd hd', hlc, pow_lt_pow_iff_right₀ ((exists_pole v).choose_spec.2)]
        simp only [Finset.mem_sdiff, mem_support_iff, ne_eq, Finset.mem_singleton] at hd
        exact lt_of_le_of_ne (le_natDegree_of_mem_supp d hd') hd.2
    simp only [h1, Valuation.map_mul, one_mul, Valuation.map_pow] at hp_val'
    rw [hp_val', pow_eq_zero_iff hd] at hp_val
    exact absurd hp_val hpv0

def Polynomial.ringEquiv_aeval_range :
    Polynomial Fq ≃+* (Polynomial.aeval (R := Fq) (exists_pole v).choose).range :=
  RingEquiv.ofInjective (Polynomial.aeval_pole_injective Fq v)

def Polynomial.aeval_range_ringEquiv_adjoinSingleton :
    (Polynomial.aeval (R := Fq) (exists_pole v).choose).range ≃+*
      Algebra.adjoin Fq {(exists_pole v).choose} where
  toFun     := fun r ↦ ⟨r.1, by rw [Algebra.adjoin_singleton_eq_range_aeval]; exact r.2⟩
  invFun    := fun r ↦ ⟨r.1, by rw [← Algebra.adjoin_singleton_eq_range_aeval]; exact r.2⟩
  left_inv  := fun r ↦ by simp only [Subtype.coe_eta]
  right_inv := fun r ↦ by simp only [Subtype.coe_eta]
  map_mul'  := fun r s ↦ by simp only [MulMemClass.coe_mul, MulMemClass.mk_mul_mk]
  map_add'  := fun r s ↦ by simp only [AddMemClass.coe_add, AddMemClass.mk_add_mk]

--TODO: we might want to delete R_aux and just use adjoin instead.
def Polynomial.ringEquiv_adjoinSingleton :
    Polynomial Fq ≃+* Algebra.adjoin Fq {(exists_pole v).choose} :=
  (ringEquiv_aeval_range Fq v).trans (aeval_range_ringEquiv_adjoinSingleton Fq v)

def R_aux_ringEquiv_polynomial : (R_aux Fq v) ≃+* (Polynomial Fq) :=
  (Polynomial.ringEquiv_adjoinSingleton Fq v).symm

-- TODO: reorganize file
omit [Algebra (RatFunc Fq) F] [FunctionField Fq F] [IsScalarTower Fq (RatFunc Fq) F] in
lemma val_le_one_of_not_isEquiv (x : (R_aux Fq v)) {v' : Valuation F ℤᵐ⁰} (hv' : ¬v'.IsEquiv v) :
    v' ((R_aux Fq v).val.toRingHom x) ≤ 1 := by
  have hx : x.val ∈ (R_aux Fq v) := x.2
  simp only [R_aux, Algebra.adjoin_singleton_eq_range_aeval, AlgHom.mem_range] at hx
  obtain ⟨p, hp⟩ := hx
  have heq : ((R_aux Fq v).val.toRingHom x) = (x : F) := rfl
  rw [heq, ← hp]
  simp only [Polynomial.aeval_def, Polynomial.eval₂_def]
  apply Valuation.map_sum_le
  intro n hn
  rw [Valuation.map_mul, Valuation.map_pow]
  have h1 : v' ((algebraMap Fq F) (p.coeff n)) = 1 :=
    FiniteField.valuation_algebraMap_eq_one _ _ (Polynomial.mem_support_iff.mp hn)
  rw [h1, one_mul]
  exact pow_le_one₀ (WithZero.zero_le _) ((exists_pole v).choose_spec.1 v' hv')

instance : IsDomain (coeffRing F v) := sorry

open EuclideanDomain

--TODO: move
def Equiv.EuclideanDomain {R S : Type*} [EuclideanDomain S] [Nontrivial R] [CommRing R]
    (f : R ≃+* S) : EuclideanDomain R := by
  refine EuclideanDomain.mk (fun s s' ↦ f.symm (EuclideanDomain.quotient (f s) (f s')))
    (fun _ ↦ by simp only [_root_.map_zero, EuclideanDomain.quotient_zero])
    (fun s s' ↦ f.symm (EuclideanDomain.remainder (f s) (f s'))) ?quotient_mul_add_remainder_eq ?r
      ?r_wellFounded ?remainder_lt ?mul_left_not_lt
  · intro s s'
    have hs : s = f.symm (f s) := EquivLike.inv_apply_eq.mp rfl
    have hs' : s' = f.symm (f s') := EquivLike.inv_apply_eq.mp rfl
    nth_rewrite 1 [hs']
    nth_rewrite 3 [hs]
    simp only [← _root_.map_mul, ← _root_.map_add, EuclideanDomain.quotient_mul_add_remainder_eq]
  · exact fun s s' ↦ EuclideanDomain.r (f s) (f s')
  · have := EuclideanDomain.r_wellFounded (R := S)
    apply WellFounded.intro
    intro s
    apply Acc.intro
    sorry
  · intro s s' hs'
    sorry
    /- simp only [RingEquiv.symm_apply_apply,
      EuclideanDomain.remainder_lt _ ((RingEquiv.map_ne_zero_iff f).mpr hs')] -/
  · intro s s' hs'
    sorry
    /- simp only [_root_.map_mul]
    exact EuclideanDomain.mul_left_not_lt _ ((RingEquiv.map_ne_zero_iff f.symm).mpr hs') -/

instance : EuclideanDomain ↥(R_aux Fq v) :=
  Equiv.EuclideanDomain (R_aux_ringEquiv_polynomial Fq v)

/- Old version; can probably be deleted.
-- Get inspiration from `Polynomial.instEuclideanDomain`
instance : EuclideanDomain ↥(R_aux Fq v) :=
{(inferInstance : CommRing ↥(R_aux Fq v)) with
  quotient := sorry
  remainder := sorry
  quotient_zero := sorry
  quotient_mul_add_remainder_eq := sorry
  r := sorry
  r_wellFounded := sorry
  remainder_lt := sorry
  mul_left_not_lt := sorry}
-/

instance inst_algebra : Algebra (R_aux Fq v) (coeffRing F v) :=
  (RingHom.codRestrict (Subalgebra.val (R_aux Fq v)).toRingHom (coeffRing F v)
    (fun x _ hv' ↦ val_le_one_of_not_isEquiv Fq v x hv')).toAlgebra

/- Old version; can probably be deleted.
instance inst_algebra : Algebra (R_aux Fq v) (coeffRing F v) := by
  apply RingHom.toAlgebra
  refine RingHom.codRestrict ((algebraMap (RatFunc Fq) F).comp (Subring.subtype (R_aux Fq v)))
   (coeffRing F v) ?_
  intro x v' hv'
  have hn : ¬(w Fq v').IsEquiv (w Fq v) := by
    -- by uniqueness of valuation extensions
    sorry --TODO
  exact (coeffRing_isCoeffRing (RatFunc Fq) (w Fq v)).1 x (w Fq v') hn-/

-- I am not sure if Rosen 14.5 is the easiest proof.
instance inst_isIntegralClosure : IsIntegralClosure (coeffRing F v) (R_aux Fq v) F where
  algebraMap_injective := (injective_codRestrict Subtype.property).mp fun ⦃a₁ a₂⦄ a => a
  isIntegral_iff := by
    intro x
    refine ⟨fun hx ↦ ?_, fun ⟨y, hy⟩ ↦ ?_⟩
    · sorry
    · sorry

instance : Infinite ↥(R_aux Fq v) := sorry

instance : IsDedekindDomain ↥(coeffRing F v) := sorry

instance inst : Algebra.IsAlgebraic (R_aux Fq v) (coeffRing F v) := sorry

example {R S : Type*} [CommRing R] [IsDomain R] [CommRing S]
    [IsDomain S] (f : R ≃+* S) :
    @IsFractionRing R _ (FractionRing S) _
      ((algebraMap S (FractionRing S)).comp f.toRingHom).toAlgebra := by
  letI := ((algebraMap S (FractionRing S)).comp f.toRingHom).toAlgebra
  rw [IsFractionRing.isFractionRing_iff_of_base_ringEquiv _ f]
  sorry

def FractionalIdeal.equiv_of_ringEquiv {R S : Type*} [CommRing R] [IsDomain R] [CommRing S]
    [IsDomain S] (f : R ≃+* S) :
    FractionalIdeal (nonZeroDivisors R) (FractionRing R) ≃*
      FractionalIdeal (nonZeroDivisors S) (FractionRing S) where
  toFun := sorry
  invFun := sorry
  left_inv := sorry
  right_inv := sorry
  map_mul' := sorry

def RingEquiv.classGroupEquiv {R S : Type*} [CommRing R] [IsDomain R] [CommRing S]
    [IsDomain S] (f : R ≃+* S) :
    ClassGroup R ≃* ClassGroup S := by
  simp only [ClassGroup]
  refine
    QuotientGroup.congr (toPrincipalIdeal R (FractionRing R)).range
      (toPrincipalIdeal S (FractionRing S)).range ?e ?he
  · exact Units.mapEquiv (FractionalIdeal.equiv_of_ringEquiv f)
  · sorry
  --refine Units.mapEquiv ?e.h

-- w' is an AbsoluteValue version of w
-- Need to find how to define the basis.
def fintype_classGroup' {ι : Type*} [DecidableEq ι] [Fintype ι]
  (bS : Module.Basis ι (R_aux Fq v) (coeffRing F v))
  (w' : AbsoluteValue ↥(R_aux Fq v) ℤ) :
    Fintype (ClassGroup (coeffRing F v)) := by
  classical
  have hw' : AbsoluteValue.IsAdmissible w' := sorry
  /- haveI : Algebra (FractionRing ↥(R_aux Fq v)) F := sorry
  haveI : FiniteDimensional (FractionRing ↥(R_aux Fq v)) F := sorry
  haveI : Algebra.IsSeparable (FractionRing ↥(R_aux Fq v)) F := sorry
  haveI : IsScalarTower (R_aux Fq v) (FractionRing ↥(R_aux Fq v)) F  := sorry -/
  -- I am not sure how hard this will be.
  --exact ClassGroup.fintypeOfAdmissibleOfFinite (FractionRing (R_aux Fq v)) F hw'
  exact ClassGroup.fintypeOfAdmissibleOfAlgebraic bS hw'

--TODO: add `[IsDomain A]` where needed; golf.
-- This should be immediate from the two previous defs.
def fintype_classGroup [IsRankOneDiscrete v] (A : Type) [CommRing A] [IsDomain A]
    [Algebra A F] [IsCoeffRing F v A] :
    Fintype (ClassGroup A) := by
  have hfin : Fintype (ClassGroup (coeffRing F v)) := sorry
  let iso : ClassGroup A ≃* ClassGroup (coeffRing F v) :=
    RingEquiv.classGroupEquiv (isCoeffRingEquivCoeffRing v A)
  exact Fintype.ofEquiv _ iso.toEquiv.symm

end ClassGroup

end CoeffRing
