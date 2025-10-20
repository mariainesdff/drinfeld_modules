import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.RingTheory.Algebraic.Integral

/-
We formalise here the first step of the set up in
Rosen's Number Theory in Function Field. (p.46)

That is, we show that, when `E` is algebraic over `F` then
`[E : F] = [E(x) : F(x)] ≤ [K : F(x)]`.

## Implementation note

In this file, I changed a few things from my previous approach of `ConstantExtensionsPR`:
- Instead of defining the Algebra explicitely like this:
  `local instance : Algebra E[X] F := (aeval (R := E) (algebraMap (RatFunc Fq) F X)).toAlgebra`,
the information that we have the diagram

                            E(X) - F
                           /   \   |
                        E[X]   Fq(X)
                        /  \    /
                       E   Fq[X]
                        \  /
                          Fq

  is encoded in the hypotheses with a combination of `Algebra`, `IsScalarTower` and
  `FaithfulSMul`.

- I use `FractionRing` because `RatFunc` is missing some instances. I think this needs to be
  fixed. (See huge list of `#synth` below.)

- From the hypotheses, most of the obvious instances that one should get are derived automatically.
  The only one that is missing is `IsScalarTower (FractionRing R) (FractionRing R') K`. I think
  it would make sense to PR this in the file with `FractionRing.liftAlgebra`.

## Comments

- Not using `IntermediateField` is much faster but then since we don't carry the information
that `E` is a subfield of `F` in the type, we can't declare that `E/Fq` is finite as an instance.
I think that's probably fine what do you think?

- I feel that using the combination of `Algebra`, `IsScalarTower` and `FaithfulSMul` kind of makes
  more sense in this case.

  What really is the difference of using something like:
  `local instance : Algebra E[X] F := (aeval (R := E) (algebraMap (RatFunc Fq) F X)).toAlgebra`
  versus a bunch of hypotheses (here a combination of `Algebra`, `IsScalarTower` and
  `FaithfulSMul`) that enforce it?

## TODO

Adapt the following proof for `RatFunc Fq` by adapting the following missing instances:

- `FractionRing.liftAlgebra Fq[X] (FractionRing E[X])`
- `OreLocalization.instIsScalarTower`
- `FractionRing.instIsScalarTower Fq[X] (FractionRing E[X])`
- `instIsScalarTowerFractionRing_drinfeldModules Fq[X] E[X] F`

-/

noncomputable section

set_option autoImplicit false -- DO NOT DELETE BEFORE PRing

open Polynomial TensorProduct nonZeroDivisors

section FractionRing

variable (R R' K : Type*) [CommRing R] [CommRing R'] [Field K] [Algebra R K] [Algebra R' K]
  [FaithfulSMul R K] [FaithfulSMul R' K] [Algebra R R'] [FaithfulSMul R R'] [IsDomain R']
  [IsDomain R] [IsScalarTower R R' K]

-- X: I think this, or its generalisation, should be PRed.
attribute [local instance] FractionRing.liftAlgebra
instance : IsScalarTower (FractionRing R) (FractionRing R') K := by
  apply IsScalarTower.of_algebraMap_eq (R := (FractionRing R))
    (S := (FractionRing R')) (A := K) (fun a ↦ ?_)
  obtain ⟨r, s, hp, hmk⟩ := IsFractionRing.div_surjective (A := R) a
  subst hmk
  simp only [map_div₀]
  suffices ∀ r, (algebraMap (FractionRing R) K) ((algebraMap R (FractionRing R)) r) =
    (algebraMap (FractionRing R') K) ((algebraMap (FractionRing R) (FractionRing R'))
    ((algebraMap R (FractionRing R)) r)) by
    rw [this, this];
  intro r
  rw [← IsScalarTower.algebraMap_apply]
  rw [← IsScalarTower.algebraMap_apply R]
  rw [← IsScalarTower.algebraMap_apply]

end FractionRing

section Finite

open Polynomial

variable (Fq F : Type*) [Field Fq] [Field F] [Algebra Fq F]

-- Set up **1**
-- variable (E : IntermediateField Fq F)
-- set_option synthInstance.maxHeartbeats 500000 -- (Needed for IntermediateField)

-- Set up **2** (using this set up makes the file a lot faster.)
variable (E : Type*) [Field E]
variable [Algebra Fq E] [Algebra E F] [IsScalarTower Fq E F]

attribute [local instance] Polynomial.algebra FractionRing.liftAlgebra
  FractionRing.isScalarTower_liftAlgebra

-- Xavier : Are these the right hypotheses? I feel like this might be too strong?
-- Can we relax some of these hypotheses?
variable [Algebra Fq[X] F] [Algebra E[X] F] [FaithfulSMul Fq[X] F] [FaithfulSMul E[X] F]
variable [IsScalarTower Fq[X] E[X] F]

variable [IsScalarTower Fq Fq[X] F] [IsScalarTower Fq E[X] F] [IsScalarTower E E[X] F]

variable [FiniteDimensional (FractionRing Fq[X]) F]

def that : Module.Finite (FractionRing Fq[X]) (FractionRing E[X]) :=
  Module.Finite.equiv (AlgEquiv.ofInjectiveField
    (IsScalarTower.toAlgHom (FractionRing Fq[X]) (FractionRing E[X]) F)).toLinearEquiv.symm

variable [Algebra.IsAlgebraic Fq E]

def FunctionField.finite_intermediateField_of_isAlgebraic : Module.Finite Fq E :=
  letI := that Fq F E ..
  letI : NoZeroSMulDivisors (FractionRing Fq[X]) (FractionRing E[X]) :=
    GroupWithZero.toNoZeroSMulDivisors
  have finrank_FracRing_FracRing :
      Module.finrank (FractionRing Fq[X]) (FractionRing E[X]) = Module.finrank Fq E := by
    have hrank := Algebra.IsAlgebraic.rank_fractionRing_polynomial (R := Fq) (S := E)
    rw [← Module.finrank_eq_rank] at hrank
    rw [Module.finrank_eq_of_rank_eq hrank.symm]
  Module.finite_of_finrank_pos (finrank_FracRing_FracRing ▸ Module.finrank_pos)

end Finite
