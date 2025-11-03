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

- Change the proof of `FractionRing.instIsScalarTower`
- Figure out a good way to find already existing instances

-/

noncomputable section

set_option autoImplicit false -- DO NOT DELETE BEFORE PRing

open Polynomial nonZeroDivisors

-- TODO PR to RatFunc.
section RatFunc

attribute [local instance] RatFunc.liftAlgebra

instance (R₀ R A: Type*) [CommSemiring R₀] [CommSemiring R] [CommRing A] [IsDomain A]
    [Algebra R₀ A[X]] [SMul R₀ R] [Algebra R A[X]] [IsScalarTower R₀ R A[X]] :
    IsScalarTower R₀ R (RatFunc A) := IsScalarTower.to₁₂₄ _ _ A[X] _

instance (R₀ R K : Type*) [CommRing R] [IsDomain R] [Field K] [Algebra R[X] K]
    [FaithfulSMul R[X] K] [CommSemiring R₀] [Algebra R₀ R[X]] [SMul R₀ K]
    [IsScalarTower R₀ R[X] K] [FaithfulSMul R[X] K] : IsScalarTower R₀ (RatFunc R) K :=
  IsScalarTower.to₁₃₄ _ R[X] _ _

-- Could we generalize `IsScalarTower.to₂₃₄` to use it here?
instance myInst (A k K : Type*) [CommRing A] [IsDomain A] [Field k] [Field K] [Algebra A[X] k]
    [Algebra A[X] K] [SMul k K] [FaithfulSMul A[X] k] [FaithfulSMul A[X] K]
    [IsScalarTower A[X] k K] : IsScalarTower (RatFunc A) k K where
  smul_assoc a b c := by
    induction a using RatFunc.induction_on with | f p q hq =>
    rw [← smul_right_inj hq]
    simp_rw [← smul_assoc, Algebra.smul_def q]
    field_simp [hq]
    simp

end RatFunc

section Finite

open Polynomial

variable (Fq F : Type*) [Field Fq] [Field F] [Algebra Fq F]

-- Set up **1**
-- variable (E : IntermediateField Fq F)
-- set_option synthInstance.maxHeartbeats 500000 -- (Needed for IntermediateField)

-- Set up **2** (using this set up makes the file a lot faster.)
variable (E : Type*) [Field E]
variable [Algebra Fq E] [Algebra E F] [IsScalarTower Fq E F]

attribute [local instance] Polynomial.algebra RatFunc.liftAlgebra RatFunc.isScalarTower_liftAlgebra

-- Xavier : Are these the right hypotheses? I feel like this might be too strong?
-- Can we relax some of these hypotheses?
variable [Algebra Fq[X] F] [Algebra E[X] F] [FaithfulSMul Fq[X] F] [FaithfulSMul E[X] F]
variable [IsScalarTower Fq[X] E[X] F]

variable [IsScalarTower Fq Fq[X] F] [IsScalarTower Fq E[X] F] [IsScalarTower E E[X] F]

variable [FiniteDimensional (RatFunc Fq) F]

def RatFunc.constantExtension_finite : Module.Finite (RatFunc Fq) (RatFunc E) :=
  Module.Finite.equiv (AlgEquiv.ofInjectiveField
    (IsScalarTower.toAlgHom (RatFunc Fq) (RatFunc E) F)).toLinearEquiv.symm

variable [Algebra.IsAlgebraic Fq E]

-- TODO: This needs to be fixed, we get two smul which are not defeq.
attribute [-instance] RatFunc.instSMulOfFractionRingPolynomial

example : Module.Finite Fq E :=
  letI := RatFunc.constantExtension_finite Fq F E ..
  letI : NoZeroSMulDivisors (RatFunc Fq) (RatFunc E) :=
    GroupWithZero.toNoZeroSMulDivisors
    have finrank_FracRing_FracRing := RatFunc.finrank_ratFunc_ratFunc Fq E
  Module.finite_of_finrank_pos (finrank_FracRing_FracRing ▸ Module.finrank_pos)

end Finite
