import DrinfeldModules.ForMathlib.RingTheory.DedekindDomain.Ideal.Lemmas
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
  refine ⟨MulEquiv.isDomain _ (e : R ≃* S), isNoetherianRing_of_ringEquiv _ e.symm,
    Ring.DimensionLEOne.of_ringEquiv e, ?_⟩
  rw [isDedekindDomain_iff S (FractionRing S)] at hS
  exact RingEquiv.mem_range_algebraMap_of_isIntegral hS.2.2.2 e

-- Mathlib.RingTheory.PrincipalIdealDomain
-- In #38723
-- Note : PRed to `EuclideanDomain.Basic` as `RingEquiv.euclideanDomain`.

/-- If `S` is a nontrivial commutative ring isomorphic to a Euclidean domain
 `R` then it is also a Euclidean domain. -/
protected abbrev RingEquiv.euclideanDomain {R S : Type*} [EuclideanDomain R] [CommRing S]
    (e : S ≃+* R) : EuclideanDomain S where
  toNontrivial := e.nontrivial
  quotient a b := e.symm (e a / e b)
  remainder a b := e.symm (e a % e b)
  r a b := EuclideanDomain.r (e a) (e b)
  r_wellFounded := InvImage.wf e EuclideanDomain.r_wellFounded
  quotient_zero a := by simp
  quotient_mul_add_remainder_eq a b := by
    apply e.injective
    simpa using EuclideanDomain.quotient_mul_add_remainder_eq (e a) (e b)
  remainder_lt a b hb := by
    have hb' : e b ≠ 0 := by simpa using hb
    simpa using EuclideanDomain.remainder_lt (e a) hb'
  mul_left_not_lt a b hb := by
    have hb' : e b ≠ 0 := by simpa using hb
    simpa using EuclideanDomain.mul_left_not_lt (e a) hb'

end Ring
