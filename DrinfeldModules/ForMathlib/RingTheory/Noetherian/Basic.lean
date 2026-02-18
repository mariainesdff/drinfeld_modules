import Mathlib.RingTheory.Noetherian.Basic

section IsNoetherian

-- TODO: PR these generalizations

theorem isNoetherian_of_surjective' {R S M P : Type*} [Semiring R] [Semiring S] (σ : R →+* S)
    [RingHomSurjective σ]
    [AddCommMonoid M] [AddCommMonoid P] [Module R M] [Module S P] (f : M →ₛₗ[σ] P)
    (hf : LinearMap.range f = ⊤) [IsNoetherian R M] :
    IsNoetherian S P :=
  ⟨fun s ↦
    have : (s.comap f).map f = s := Submodule.map_comap_eq_self <| hf.symm ▸ le_top
    this ▸ (IsNoetherian.noetherian _).map _⟩

theorem isNoetherian_of_linearEquiv' {R S M P : Type*} [Semiring R] [Semiring S] (σ : R →+* S)
    {σ' : S →+* R} [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
    [AddCommMonoid M] [AddCommMonoid P] [Module R M] [Module S P] (f : M ≃ₛₗ[σ] P)
    [IsNoetherian R M] : IsNoetherian S P :=
  isNoetherian_of_surjective' σ f.toLinearMap f.range

theorem LinearEquiv.isNoetherian_iff' {R S M P : Type*} [Semiring R] [Semiring S] (σ : R →+* S)
    {σ' : S →+* R} [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
    [AddCommMonoid M] [AddCommMonoid P] [Module R M] [Module S P] (f : M ≃ₛₗ[σ] P) :
     IsNoetherian R M ↔ IsNoetherian S P :=
  ⟨fun _ ↦ isNoetherian_of_linearEquiv' σ f, fun _ ↦ isNoetherian_of_linearEquiv' σ' f.symm⟩

theorem IsNoetherianRing.of_ringEquiv {R S : Type*} [CommRing R] [CommRing S]
    [hS : IsNoetherianRing S] (e : R ≃+* S) :
    IsNoetherianRing R := by
  have : RingHomInvPair e.toRingHom (↑e.symm) := ⟨by simp, by simp⟩
  have : RingHomInvPair (↑e.symm) e.toRingHom := ⟨by simp, by simp⟩
  rw [isNoetherianRing_iff, LinearEquiv.isNoetherian_iff' e.toRingHom (e.toSemilinearEquiv)]
  exact hS

end IsNoetherian
