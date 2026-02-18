import DrinfeldModules.ForMathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import DrinfeldModules.ForMathlib.RingTheory.Noetherian.Basic
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
section Ring

theorem RingEquiv.mem_range_algebraMap_of_isIntegral {R S : Type*} [CommRing R] [CommRing S]
    (hS : ∀ {x : FractionRing S}, IsIntegral S x → ∃ y, (algebraMap S (FractionRing S)) y = x)
    (e : R ≃+* S) {x : FractionRing R} (hx : IsIntegral R x) :
    x ∈ Set.range (algebraMap R (FractionRing R)) := by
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

-- [Mathlib.RingTheory.DedekindDomain.Dvr]
theorem IsDedekindDomain.of_ringEquiv {R S : Type*} [CommRing S] [hS : IsDedekindDomain S]
    [CommRing R] (e : R ≃+* S) : IsDedekindDomain R := by
  rw [isDedekindDomain_iff R (FractionRing R)]
  refine ⟨MulEquiv.isDomain _ (e : R ≃* S), IsNoetherianRing.of_ringEquiv e,
    Ring.DimensionLEOne.of_ringEquiv e, ?_⟩
  rw [isDedekindDomain_iff S (FractionRing S)] at hS
  exact RingEquiv.mem_range_algebraMap_of_isIntegral hS.2.2.2 e

-- Mathlib.RingTheory.PrincipalIdealDomain
/-- If `S` is an Euclidean domain and `f : R ≃+* S`, then `R` is an Euclidean domain. -/
def EuclideanDomain.of_ringEquiv {R S : Type*} [EuclideanDomain S] [Nontrivial R] [CommRing R]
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
