/-
Copyright (c) 2026 María Inés de Frutos-Fernández, Xavier Généreux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: María Inés de Frutos-Fernández, Xavier Généreux
-/
import DrinfeldModules.Place.Basic
import DrinfeldModules.ForMathlib.RingTheory.DedekindDomain.HeightOneSpectrum

/-! # comapMaximalIdeal -/
/-
TODO:
- Fix names
- Think about name of `comapMaximalIdeal`

Notes:
- It would be nice if `not_is_field` was a type class - so we would not have to provide
  it in thm applications and it would automatically apply for IsDVR.
- The theorem `Valuation.HasExtension.maximalIdeal_comap_algebraMap_eq_maximalIdeal` looks
  like a special case of `comapMaximalIdeal`.
-/

section comap

open IsDedekindDomain HeightOneSpectrum ValuationSubring Valuation

variable {R S K : Type*} [CommRing R] [IsDomain R] [CommRing S] [Field K] [Algebra R K]
  [IsFractionRing R K] [Algebra S K]

lemma comap_ne_bot [FaithfulSMul S K] {f : R →+* S}
    (hf : (algebraMap S K).comp f = algebraMap R K) {I : Ideal S} (h : I ≠ ⊥) :
    I.comap f ≠ ⊥ := by
  simp only [ne_eq, Submodule.eq_bot_iff, not_forall, Ideal.mem_comap] at h ⊢
  obtain ⟨x, hx, hx0⟩ := h
  obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors R) (algebraMap S K x)
  have habS : x * f b = f a := FaithfulSMul.algebraMap_injective S K (by simpa [← hf] using hab)
  exact ⟨a, habS ▸ I.mul_mem_right (f b) hx, fun ha ↦ hx0 (by simpa [ha] using hab)⟩

lemma comap_maximalIdeal_ne_bot [IsLocalRing S] [FaithfulSMul S K] {f : R →+* S}
    (hf : (algebraMap S K).comp f = algebraMap R K)
    (h : IsLocalRing.maximalIdeal S ≠ ⊥) : (IsLocalRing.maximalIdeal S).comap f ≠ ⊥ :=
  comap_ne_bot hf h

end comap

section ValuationSubring

namespace IsDedekindDomain.HeightOneSpectrum

open IsDedekindDomain HeightOneSpectrum ValuationSubring Valuation IsLocalRing

section comapMaximalIdeal

variable {R S : Type*} [CommRing R] [IsDedekindDomain R] [CommRing S] [IsLocalRing S]

/-- Pulls back the maximal ideal of a local ring `S` along a ring hom `f : R →+* S` to a
height-one prime of `R`. When `f` is the structural inclusion of `R` into `S` this is the
*center* of `S` in `R`. -/
def comapMaximalIdeal (f : R →+* S) (hbot : (maximalIdeal S).comap f ≠ ⊥) :
    IsDedekindDomain.HeightOneSpectrum R where
  asIdeal := (maximalIdeal S).comap f
  isPrime := (maximalIdeal S).comap_isPrime f
  ne_bot  := hbot

end comapMaximalIdeal

variable {R F : Type*} [CommRing R] [IsDedekindDomain R] [Field F] [Algebra R F]
  [IsFractionRing R F] (S : ValuationSubring F)

-- TODO : Should these be global? (Probably not? MI: I agree)
-- Note : These instances are needed for `IsLocalization.AtPrime`.

/-- The `R`-algebra structure on the valuation subring of `valuation F p`, where `p` is a height
  one prime of `R` and `F` is a fraction field of `R`. -/
noncomputable local instance instAlgebraValuationSubring (p : HeightOneSpectrum R) :
    Algebra R (valuation F p).valuationSubring :=
  ((algebraMap R F).codRestrict (valuation F p).valuationSubring.toSubring
    (fun r ↦ by simpa [← mem_valuationSubring_iff] using! valuation_le_one p r)).toAlgebra

local instance instIsScalarTowerValuationSubring (p : HeightOneSpectrum R) :
    IsScalarTower R (valuation F p).valuationSubring F :=
  IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

theorem isLocalization_valuationSubring (p : HeightOneSpectrum R) :
    IsLocalization.AtPrime (p.valuation F).valuationSubring p.asIdeal := by
  have h : IsLocalization.AtPrime (valuationSubringAtPrime F p) p.asIdeal :=
    Localization.subalgebra.isLocalization_ofField _ _ _
  exact (IsLocalization.isLocalization_iff_of_ringEquiv _
    (.subringCongr (by rw [valuationSubringAtPrime_eq_valuationSubring]))).mp h

theorem valuationSubringAtPrime_comapMaximalIdeal_eq [FaithfulSMul S F]
    {f : R →+* S} (hf : (algebraMap S F).comp f = algebraMap R F) (hbot : maximalIdeal S ≠ ⊥)
    (h : (maximalIdeal S).comap f ≠ ⊥) :
    valuationSubringAtPrime F (comapMaximalIdeal f h) = S := by
  apply eq_of_le_of_ne_top _ (?_) (by contrapose! hbot; aesop)
  -- Note : classic aesop only works after contrapose...
  rintro x ⟨a, s, hs, rfl⟩
  simp only [← valuation_le_one_iff]
  simp_all [← hf, comapMaximalIdeal, valuation_eq_one_iff]

theorem valuationSubring_valuation_comapMaximalIdeal_eq [FaithfulSMul S F]
    {f : R →+* S} (hf : (algebraMap S F).comp f = algebraMap R F) (hbot : maximalIdeal S ≠ ⊥)
    (h : (maximalIdeal S).comap f ≠ ⊥) :
    ((comapMaximalIdeal f h).valuation F).valuationSubring = S := by
  rw [← valuationSubringAtPrime_eq_valuationSubring,
    valuationSubringAtPrime_comapMaximalIdeal_eq (S := S) hf hbot h]

end IsDedekindDomain.HeightOneSpectrum

section OfLE

open IsDedekindDomain ValuationSubring Valuation IsLocalRing IsDiscreteValuationRing

variable {R : Type*} {F : Type*} [CommRing R]
variable [Field F] [Algebra R F] [IsFractionRing R F]

namespace IsDedekindDomain.HeightOneSpectrum

variable (S : ValuationSubring F) [IsDiscreteValuationRing S]

/-- The height-one prime of `R` attached to a discrete valuation subring `S` of `F` containing
the image of `R`: the centre of `S` in `R`, i.e. the pullback of the maximal ideal of `S`. The
canonical map `R →+* S` is `algebraMap R F` corestricted to `S`.

**Implementation note (Xavier)**: This was initially stated using `R : Subring S` and then
`Algebra R S` but these were not as flexible as I wanted. In particular, it is not possible
to go from a local hypothesis `(hle : ∀ r : R, algebraMap R F r ∈ S)` to a local algebra instance.
Another argument is that I don't think the statement
```lean
HeightOneSpectrum R ≃ {S : ValuationSubring F //
                          IsDiscreteValuationRing S ∧ [Algebra R S] ∧ [IsScalarTower R S F]}
```
is a nice way to state the equivalence. All in all, I don't think using `Algebra R S` buys
us a lot. -/
def comapMaximalIdealOfLE [IsDomain R] (hle : ∀ r : R, algebraMap R F r ∈ S) :
    HeightOneSpectrum R :=
  comapMaximalIdeal ((algebraMap R F).codRestrict S.toSubring hle)
    (comap_maximalIdeal_ne_bot (K := F) rfl (not_a_field S))

variable [IsDedekindDomain R]
variable {S}

@[simp]
theorem valuationSubring_valuation_comapMaximalIdealOfLE (hle : ∀ r : R, algebraMap R F r ∈ S) :
    ((comapMaximalIdealOfLE S hle).valuation F).valuationSubring = S :=
  valuationSubring_valuation_comapMaximalIdeal_eq (S := S) rfl (not_a_field S)
    (comapMaximalIdealOfLE S hle).ne_bot

theorem mem_comapMaximalIdealOfLE_iff (hle : ∀ r : R, algebraMap R F r ∈ S) {r : R} :
    r ∈ (comapMaximalIdealOfLE S hle).asIdeal ↔ S.valuation (algebraMap R F r) < 1 := by
  rw [← S.valuation_lt_one_iff ⟨algebraMap R F r, hle r⟩]
  simp only [comapMaximalIdealOfLE, comapMaximalIdeal, RingHom.codRestrict, Ideal.mem_comap,
    mem_maximalIdeal, _root_.mem_nonunits_iff]
  congr!

@[simp]
theorem comapMaximalIdealOfLE_valuationSubring_valuation {p : HeightOneSpectrum R}
    (hle : ∀ r : R, algebraMap R F r ∈ (p.valuation F).valuationSubring) :
    comapMaximalIdealOfLE (p.valuation F).valuationSubring hle = p :=
  valuationSubring_valuation_injective _ (valuationSubring_valuation_comapMaximalIdealOfLE _)

variable (R F) in
/-- **Height-one primes of a Dedekind domain correspond to the DVRs of its fraction field
containing it.** Forward: the valuation subring of the adic valuation; inverse: the centre
(`comapMaximalIdealOfLE`). -/
noncomputable def equivValuationSubringLE :
    HeightOneSpectrum R ≃
      {S : ValuationSubring F //
        IsDiscreteValuationRing S ∧ ∀ r : R, algebraMap R F r ∈ S} where
  toFun p := ⟨(p.valuation F).valuationSubring, inferInstance,
    fun r ↦ (mem_valuationSubring_iff _ _).mpr (valuation_le_one p r)⟩
  invFun S :=
    have := S.2.1
    comapMaximalIdealOfLE S.1 S.2.2
  left_inv p :=
    valuationSubring_valuation_injective _ (valuationSubring_valuation_comapMaximalIdealOfLE _)
  right_inv S := by
    have := S.2.1
    exact Subtype.ext (valuationSubring_valuation_comapMaximalIdealOfLE S.2.2)

end IsDedekindDomain.HeightOneSpectrum

end OfLE

end ValuationSubring

namespace Place

open IsDedekindDomain HeightOneSpectrum

variable (k : Type*) {R F : Type*} [Field k] [CommRing R] [IsDedekindDomain R] [Field F]
  [Algebra k F] [Algebra R F] [IsFractionRing R F]

/-- The place of `F` over `k` attached to a height-one prime `p` of `R`: the place of the
adic valuation `p.valuation F`. Use the synonym `p.toPlace k` for dot notation. -/
@[reducible]
noncomputable def ofHeightOneSpectrum (p : HeightOneSpectrum R)
    [(p.valuation F).IsTrivialOn k] : Place k F :=
  ofValuation k (p.valuation F)

lemma ofHeightOneSpectrum_mem_toValuationSubring (p : HeightOneSpectrum R)
    [(p.valuation F).IsTrivialOn k] (x : F) :
    x ∈ (ofHeightOneSpectrum k p).toValuationSubring ↔ p.valuation F x ≤ 1 := by
  simp

lemma ofHeightOneSpectrum_valuation_isEquiv (p : HeightOneSpectrum R)
    [(p.valuation F).IsTrivialOn k] :
    (ofHeightOneSpectrum k p).valuation.IsEquiv (p.valuation F) := by
  simp [Valuation.isEquiv_iff_val_le_one]

/-- `p.toPlace k` is the place of `F` over `k` attached to the height-one prime `p`.
Reducible synonym for `Place.ofHeightOneSpectrum`, which is the simp normal form. -/
noncomputable abbrev _root_.IsDedekindDomain.HeightOneSpectrum.toPlace
    (p : HeightOneSpectrum R) [(p.valuation F).IsTrivialOn k] : Place k F :=
  ofHeightOneSpectrum k p

variable [Algebra k R] [IsScalarTower k R F]

/-- Version of `equivValuationSubringLE` for Place. -/
noncomputable def equivHeightOneSpectrum :
    {P : Place k F // ∀ r : R, algebraMap R F r ∈ P.toValuationSubring} ≃
      HeightOneSpectrum R where
  toFun P := comapMaximalIdealOfLE (P.1.toValuationSubring) P.2
  invFun p := ⟨p.toPlace k, by simp [valuation_le_one]⟩
  left_inv P := Subtype.ext (toValuationSubring_injective
    (valuationSubring_valuation_comapMaximalIdealOfLE P.2))
  right_inv p :=
    valuationSubring_valuation_injective _ (valuationSubring_valuation_comapMaximalIdealOfLE _)

@[simp]
theorem equivHeightOneSpectrum_apply
    (P : {P : Place k F // ∀ r : R, algebraMap R F r ∈ P.toValuationSubring}) :
    equivHeightOneSpectrum k P = comapMaximalIdealOfLE (P.1.toValuationSubring) P.2 := rfl

@[simp]
theorem equivHeightOneSpectrum_symm_apply (p : HeightOneSpectrum R) :
    ((equivHeightOneSpectrum (k := k) (F := F)).symm p).1 = ofHeightOneSpectrum k p := rfl

/-- For a given element `r`, `equivHeightOneSpectrum` maps the zeros of `r`
to the primes of `R` containing `r`. -/
noncomputable def equivHeightOneSpectrumLtOne (r : R) :
    {P : Place k F // (∀ s : R, algebraMap R F s ∈ P.toValuationSubring) ∧
        P.valuation (algebraMap R F r) < 1} ≃ -- `r` is a zero of `P`
      {p : HeightOneSpectrum R // r ∈ p.asIdeal} := -- `r` is contained in the prime `p`
  (Equiv.subtypeSubtypeEquivSubtypeInter _ _).symm.trans
    ((equivHeightOneSpectrum k).subtypeEquiv  fun P ↦ (mem_comapMaximalIdealOfLE_iff P.2).symm)

@[simp]
theorem equivHeightOneSpectrumLtOne_apply_coe (r : R)
    (P : {P : Place k F // (∀ s : R, algebraMap R F s ∈ P.toValuationSubring) ∧
        P.valuation (algebraMap R F r) < 1}) :
    (equivHeightOneSpectrumLtOne k r P : HeightOneSpectrum R) =
      comapMaximalIdealOfLE P.1.toValuationSubring P.2.1 := rfl

@[simp]
theorem equivHeightOneSpectrumLtOne_symm_apply_coe (r : R)
    (p : {p : HeightOneSpectrum R // r ∈ p.asIdeal}) :
    ((equivHeightOneSpectrumLtOne (k := k) (F := F) r).symm p : Place k F) =
      ofHeightOneSpectrum k p.1 := rfl

end Place
