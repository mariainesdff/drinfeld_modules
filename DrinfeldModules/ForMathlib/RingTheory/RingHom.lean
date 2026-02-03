import DrinfeldModules.ForMathlib.RingTheory.Noetherian.Basic
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas

-- PR these to the RingHom folder of Mathlib.
section Ring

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

-- TODO: move
theorem Ideal.comap_eq_bot_of_eq_bot {R S F : Type*} [Ring R] [Semiring S] [FunLike F R S]
    [RingHomClass F R S] (f : F) (hf : Function.Injective f) (I : Ideal S) (h : I = ⊥) :
    I.comap f = ⊥ := by
  aesop

-- Fix theorem in mathlib
theorem Ideal.eq_bot_of_comap_eq_bot' {R S F : Type*} [Ring R] [Semiring S] [FunLike F R S]
    [RingHomClass F R S] (f : F) (hf : Function.Surjective f) (I : Ideal S) (h : I.comap f = ⊥) :
    I = ⊥ := by
  ext x
  obtain ⟨y, hy⟩ := hf x
  aesop (add norm [Submodule.eq_bot_iff])

open IsDedekindDomain in
theorem RingEquiv.nontrivial {R S : Type*} [CommRing R] [CommRing S]
    [hS : Nontrivial (HeightOneSpectrum S)] (e : R ≃+* S) : Nontrivial (HeightOneSpectrum R) := by
  obtain ⟨P, Q, hpq⟩ := hS
  have : P.asIdeal.comap e ≠ ⊥ := (Ideal.eq_bot_of_comap_eq_bot' e e.surjective _).mt P.ne_bot
  use ⟨P.asIdeal.comap e, P.asIdeal.comap_isPrime e,
      (Ideal.eq_bot_of_comap_eq_bot' e e.surjective _).mt P.ne_bot⟩,
    ⟨Q.asIdeal.comap e, Q.asIdeal.comap_isPrime e,
      (Ideal.eq_bot_of_comap_eq_bot' e e.surjective _).mt Q.ne_bot⟩
  contrapose! hpq
  simp only [HeightOneSpectrum.mk.injEq] at hpq
  replace hpq := congr(Ideal.map e $hpq)
  simpa [Ideal.map_comap_of_surjective _ (e.surjective), HeightOneSpectrum.ext_iff] using hpq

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


end Ring
