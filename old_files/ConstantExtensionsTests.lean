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


-/

noncomputable section

set_option autoImplicit false -- DO NOT DELETE BEFORE PRing

open Polynomial TensorProduct nonZeroDivisors

-- What is the problem with this? It would be nice no?
namespace Algebra

-- @[inherit_doc] scoped[Polynomial] notation:9000 R "[X]" => Polynomial R
-- scoped macro:max K:term "⟮" xs:term,* "⟯" : term => do ``(adjoin $K $(← mkInsertTerm xs.getElems))

open Lean in
/-- Supporting function for the `F⟮x₁,x₂,...,xₙ⟯` adjunction notation. -/
private partial def mkInsertTerm {m : Type → Type} [Monad m] [MonadQuotation m]
    (xs : TSyntaxArray `term) : m Term := run 0 where
  run (i : Nat) : m Term := do
    if h : i + 1 = xs.size then
      ``(singleton $(xs[i]))
    else if h : i < xs.size then
      ``(insert $(xs[i]) $(← run (i + 1)))
    else
      ``(EmptyCollection.emptyCollection)

scoped macro:max K:term "[" xs:term,* "]" : term => do ``(adjoin $K $(← mkInsertTerm xs.getElems))

open Polynomial

variable (R A : Type*) [CommRing R] [CommRing A] [Algebra R A] (a : A)

#check R[X]
#check R[a]
#check R[X]

end Algebra

section FractionRing

variable (A : Type*) [CommRing A] [IsDomain A]
attribute [local instance] FractionRing.liftAlgebra
-- PR: -----
instance (k K : Type*) [Field k] [Field K] [Algebra A k] [Algebra A K] [Algebra k K]
    [NoZeroSMulDivisors A k] [NoZeroSMulDivisors A K] [IsScalarTower A k K] :
    IsScalarTower (FractionRing A) k K where
  smul_assoc a b c := a.ind fun ⟨a₁, a₂⟩ ↦ by
    rw [← smul_right_inj (nonZeroDivisors.coe_ne_zero a₂)]
    simp_rw [← smul_assoc, Localization.smul_mk, smul_eq_mul, Localization.mk_eq_mk',
      IsLocalization.mk'_mul_cancel_left, algebraMap_smul, smul_assoc]

end FractionRing

section RatFunc

attribute [local instance] RatFunc.liftAlgebra

instance (R₀ R A: Type*) [CommSemiring R₀] [CommSemiring R] [CommRing A] [IsDomain A]
    [Algebra R₀ A[X]] [SMul R₀ R] [Algebra R A[X]] [IsScalarTower R₀ R A[X]] :
    IsScalarTower R₀ R (RatFunc A) := IsScalarTower.to₁₂₄ _ _ A[X] _

instance (R₀ R K : Type*) [CommRing R] [IsDomain R] [Field K] [Algebra R[X] K]
    [FaithfulSMul R[X] K] [CommSemiring R₀] [Algebra R₀ R[X]] [SMul R₀ K]
    [IsScalarTower R₀ R[X] K] [FaithfulSMul R[X] K] : IsScalarTower R₀ (RatFunc R) K :=
  IsScalarTower.to₁₃₄ _ R[X] _ _

variable (A : Type*) [CommRing A] [IsDomain A]
variable (k K : Type*) [Field k] [Field K] [Algebra A[X] k] [Algebra A[X] K] [Algebra k K]
    [FaithfulSMul A[X] k] [FaithfulSMul A[X] K] [IsScalarTower A[X] k K]

#check IsScalarTower.to₂₃₄

-- Could we generalize `IsScalarTower.to₂₃₄` to use it here?
-- We need to transform `(n • p) • q = n • p • q`. Here let `f(m₁,...,mₙ)` be a surjective function
-- `M^n → N`. Then if `f` has the property that `f(m₁,...,mₙ) • p = f(m₁ • p,...,mₙ • p)`, we get
-- the result.

instance myInst : IsScalarTower (RatFunc A) k K where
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

attribute [local instance] Polynomial.algebra FractionRing.liftAlgebra
  FractionRing.isScalarTower_liftAlgebra RatFunc.liftAlgebra RatFunc.isScalarTower_liftAlgebra

-- Xavier : Are these the right hypotheses? I feel like this might be too strong?
-- Can we relax some of these hypotheses?
variable [Algebra Fq[X] F] [Algebra E[X] F] [FaithfulSMul Fq[X] F] [FaithfulSMul E[X] F]
variable [IsScalarTower Fq[X] E[X] F]

variable [IsScalarTower Fq Fq[X] F] [IsScalarTower Fq E[X] F] [IsScalarTower E E[X] F]
attribute [-instance] RatFunc.instSMulOfFractionRingPolynomial

example : IsScalarTower (FractionRing Fq[X]) (FractionRing E[X]) F :=
  instIsScalarTowerFractionRing_old_files Fq[X] (FractionRing E[X]) F

example : IsScalarTower Fq[X] (FractionRing E[X]) F :=
  FractionRing.instIsScalarTower E[X] F

example : IsScalarTower Fq[X] (RatFunc E) F := inferInstance

example : IsScalarTower (RatFunc Fq) (RatFunc E) F := by
  apply myInst Fq (RatFunc E) F

-- Sanity check
example : algebraMap E[X] F (X : E[X]) = algebraMap Fq[X] F (X : Fq[X]) := by
  simp [IsScalarTower.algebraMap_apply Fq[X] E[X]]

example [IsScalarTower E E[X] F] : algebraMap E[X] F = aeval (R := E) (algebraMap Fq[X] F X) := by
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

section FractionRing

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

end FractionRing

section RatFunc

variable [FiniteDimensional (RatFunc Fq) F]

def RatFunc.constantExtension_finite : Module.Finite (RatFunc Fq) (RatFunc E) :=
  Module.Finite.equiv (AlgEquiv.ofInjectiveField
    (IsScalarTower.toAlgHom (RatFunc Fq) (RatFunc E) F)).toLinearEquiv.symm

variable [Algebra.IsAlgebraic Fq E]

example : Module.Finite Fq E :=
  letI := RatFunc.constantExtension_finite Fq F E ..
  letI : NoZeroSMulDivisors (RatFunc Fq) (RatFunc E) :=
    GroupWithZero.toNoZeroSMulDivisors
    have finrank_FracRing_FracRing := RatFunc.finrank_ratFunc_ratFunc Fq E
  Module.finite_of_finrank_pos (finrank_FracRing_FracRing ▸ Module.finrank_pos)

end RatFunc

end Finite
