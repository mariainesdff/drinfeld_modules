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
  more sense in this case. Do I understand correctly that from a formalization perspective,
  declaring things with the `instance` keyword should really only be made when something is always
  true? Like it makes sense to have the `Group.toCancelMonoid` because that's always true but
  the following instance:
  `local instance : Algebra E[X] F := (aeval (R := E) (algebraMap (RatFunc Fq) F X)).toAlgebra`
  is more of a hypothesis so I guess it should be carried in hypotheses?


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
variable [Algebra Fq E] [FaithfulSMul Fq E] [Algebra E F] [FaithfulSMul E F] [IsScalarTower Fq E F]

attribute [local instance] Polynomial.algebra FractionRing.liftAlgebra
  FractionRing.isScalarTower_liftAlgebra

variable [Algebra Fq[X] F] [FaithfulSMul Fq[X] F] [Algebra E[X] F] [FaithfulSMul E[X] F]
variable [IsScalarTower Fq[X] E[X] F]
variable [IsScalarTower Fq Fq[X] F] [IsScalarTower Fq E[X] F] [IsScalarTower E E[X] F]

example : algebraMap E[X] F (X : E[X]) = algebraMap Fq[X] F (X : Fq[X]) := by
  simp [IsScalarTower.algebraMap_apply Fq[X] E[X]]

example : algebraMap E[X] F = aeval (R := E) (algebraMap Fq[X] F X) := by
  ext x <;>
    simp [IsScalarTower.algebraMap_apply Fq[X] E[X],
      IsScalarTower.algebraMap_apply E E[X]]

-- I want to know which algebra scalar tower we initially have.

#synth Algebra Fq E
#synth Algebra Fq Fq[X]
#synth Algebra Fq E[X]
#synth Algebra Fq (RatFunc E)
#synth Algebra Fq (RatFunc Fq)
#synth Algebra Fq F
#synth Algebra E E[X]
#synth Algebra E (RatFunc E)
#synth Algebra E F
#synth Algebra Fq[X] E[X]
#synth Algebra Fq[X] (RatFunc Fq)
#synth Algebra Fq[X] (RatFunc E)
#synth Algebra Fq[X] F
#synth Algebra E[X] (RatFunc E)
#synth Algebra E[X] F
#synth Algebra (RatFunc Fq) (RatFunc E)
#synth Algebra (RatFunc Fq) F
#synth Algebra (RatFunc E) F


-- ## IsScalarTower Fq ? ?

-- IsScalarTower Fq ? F

#synth IsScalarTower Fq E F
#synth IsScalarTower Fq Fq[X] F
#synth IsScalarTower Fq E[X] F
#synth IsScalarTower Fq (RatFunc Fq) F
#synth IsScalarTower Fq (RatFunc E) F

-- IsScalarTower Fq ? E(X)
#synth IsScalarTower Fq E (RatFunc E)
#synth IsScalarTower Fq Fq[X] (RatFunc E)
#synth IsScalarTower Fq E[X] (RatFunc E)
#synth IsScalarTower Fq (RatFunc Fq) (RatFunc E)

-- IsScalarTower Fq ? E[X]
#synth IsScalarTower Fq E E[X]
#synth IsScalarTower Fq Fq[X] E[X]

-- IsScalarTower Fq ? Fq(X)
#synth IsScalarTower Fq Fq[X] (RatFunc Fq)

-- # IsScalarTower E ? ?

-- IsScalarTower E ? E(X)
#synth IsScalarTower E E[X] (RatFunc E)

-- IsScalarTower E ? F
#synth IsScalarTower E E[X] F
#synth IsScalarTower E (RatFunc E) F

-- # IsScalarTower Fq[X] ? ?

-- IsScalarTower Fq[X] ? F
#synth IsScalarTower Fq[X] E[X] F
#synth IsScalarTower Fq[X] (RatFunc Fq) F
#synth IsScalarTower Fq[X] (RatFunc E) F


-- IsScalarTower Fq[X] ? E(X)
#synth IsScalarTower Fq[X] E[X] (RatFunc E)
#synth IsScalarTower Fq[X] (RatFunc Fq) (RatFunc E)

-- # IsScalarTower E[X] (RatFunc E) F

#synth IsScalarTower E[X] (RatFunc E) F

-- # IsScalarTower Fq(X) (RatFunc E) F

#synth IsScalarTower (RatFunc Fq) (RatFunc E) F

-- # What if we use FractionRing?

#synth Algebra Fq E
#synth Algebra Fq Fq[X]
#synth Algebra Fq E[X]
#synth Algebra Fq (FractionRing E[X])
#synth Algebra Fq (FractionRing Fq[X])
#synth Algebra Fq F
#synth Algebra E E[X]
#synth Algebra E (FractionRing E[X])
#synth Algebra E F
#synth Algebra Fq[X] E[X]
#synth Algebra Fq[X] (FractionRing Fq[X])
#synth Algebra Fq[X] (FractionRing E[X])
#synth Algebra Fq[X] F
#synth Algebra E[X] (FractionRing E[X])
#synth Algebra E[X] F
#synth Algebra (FractionRing Fq[X]) (FractionRing E[X])
#synth Algebra (FractionRing Fq[X]) F
#synth Algebra (FractionRing E[X]) F

-- ## IsScalarTower Fq ? ?

-- IsScalarTower Fq ? F

#synth IsScalarTower Fq E F
#synth IsScalarTower Fq Fq[X] F
#synth IsScalarTower Fq E[X] F
#synth IsScalarTower Fq (FractionRing Fq[X]) F
#synth IsScalarTower Fq (FractionRing E[X]) F
#synth Algebra (FractionRing Fq[X]) (FractionRing E[X])
#synth Algebra (FractionRing Fq[X]) F

-- IsScalarTower Fq ? E(X)
#synth IsScalarTower Fq E (FractionRing E[X])
#synth IsScalarTower Fq Fq[X] (FractionRing E[X])
#synth IsScalarTower Fq E[X] (FractionRing E[X])
#synth IsScalarTower Fq (FractionRing Fq[X]) (FractionRing E[X])

-- IsScalarTower Fq ? E[X]
#synth IsScalarTower Fq E E[X]
#synth IsScalarTower Fq Fq[X] E[X]

-- IsScalarTower Fq ? Fq(X)
#synth IsScalarTower Fq Fq[X] (FractionRing Fq[X])

-- # IsScalarTower E ? ?

#synth IsScalarTower E E[X] (FractionRing E[X])

#synth IsScalarTower E E[X] F

#synth IsScalarTower E (FractionRing E[X]) F

-- # IsScalarTower Fq[X] ? ?

-- IsScalarTower Fq[X] ? F
#synth IsScalarTower Fq[X] E[X] F
#synth IsScalarTower Fq[X] (FractionRing Fq[X]) F
#synth IsScalarTower Fq[X] (FractionRing E[X]) F


-- IsScalarTower Fq[X] ? E(X)
#synth IsScalarTower Fq[X] E[X] (FractionRing E[X])
#synth IsScalarTower Fq[X] (FractionRing Fq[X]) (FractionRing E[X])

-- # IsScalarTower E[X] (RatFunc E) F

#synth IsScalarTower E[X] (FractionRing E[X]) F

-- # IsScalarTower Fq(X) (RatFunc E) F

#synth IsScalarTower (FractionRing Fq[X]) (FractionRing E[X]) F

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
