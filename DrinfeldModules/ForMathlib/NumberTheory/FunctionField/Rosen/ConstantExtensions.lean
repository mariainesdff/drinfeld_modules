import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.NumberTheory.FunctionField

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

- Change the proof of `FractionRing.instIsScalarTower`
- Figure out a good way to find already existing instances

-/

noncomputable section

open Polynomial nonZeroDivisors

variable {Fq : Type*} [Field Fq]

section Unbundled

open Polynomial

attribute [local instance] Polynomial.algebra RatFunc.liftAlgebra RatFunc.isScalarTower_liftAlgebra

variable {E : Type*} [Field E] [Algebra Fq E]

set_option backward.isDefEq.respectTransparency false in
theorem FunctionField.FiniteDimensional_constantExtension_ratFunc (F : Type*) [Field F]
    [Algebra Fq F] [Algebra E F] [IsScalarTower Fq E F] [Algebra Fq[X] F] [Algebra E[X] F]
    [FaithfulSMul Fq[X] F] [FaithfulSMul E[X] F] [IsScalarTower Fq[X] E[X] F] [FunctionField Fq F] :
    FiniteDimensional (RatFunc Fq) (RatFunc E) :=
  Module.Finite.equiv (AlgEquiv.ofInjectiveField
    (IsScalarTower.toAlgHom (RatFunc Fq) (RatFunc E) F)).toLinearEquiv.symm

variable [Algebra.IsAlgebraic Fq E]

-- TODO: This needs to be fixed, we get two smul which are not defeq.
attribute [-instance] RatFunc.instSMulOfFractionRingPolynomial

theorem FunctionField.FiniteDimensional_constantExtension (F : Type*) [Field F] [Algebra Fq F]
    [Algebra E F] [IsScalarTower Fq E F] [Algebra Fq[X] F] [Algebra E[X] F] [FaithfulSMul Fq[X] F]
    [FaithfulSMul E[X] F] [IsScalarTower Fq[X] E[X] F] [FunctionField Fq F] :
    FiniteDimensional Fq E :=
  letI := FunctionField.FiniteDimensional_constantExtension_ratFunc (Fq := Fq) (E := E) F
  letI : NoZeroSMulDivisors (RatFunc Fq) (RatFunc E) :=
    GroupWithZero.toNoZeroSMulDivisors
    have finrank_FracRing_FracRing := RatFunc.finrank_ratFunc_ratFunc Fq E
  Module.finite_of_finrank_pos (finrank_FracRing_FracRing ▸ Module.finrank_pos)

end Unbundled

section IntermediateField

attribute [local instance] Polynomial.algebra RatFunc.liftAlgebra RatFunc.isScalarTower_liftAlgebra

variable (F : Type*) [Field F] [Algebra Fq F]
variable (E : IntermediateField Fq F)
variable [Algebra Fq[X] F] [Algebra E[X] F] [FaithfulSMul Fq[X] F] [FaithfulSMul E[X] F]
variable [IsScalarTower Fq[X] E[X] F]

variable [FunctionField Fq F]

set_option backward.isDefEq.respectTransparency false in
instance : FiniteDimensional (RatFunc Fq) (RatFunc E) :=
  FunctionField.FiniteDimensional_constantExtension_ratFunc F

set_option backward.isDefEq.respectTransparency false in
instance [Algebra.IsAlgebraic Fq E] : FiniteDimensional Fq E :=
  FunctionField.FiniteDimensional_constantExtension F

end IntermediateField
