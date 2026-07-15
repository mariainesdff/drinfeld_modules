# Implementation notes

## NoZeroSMulDivisors'

```
-- TODO: move. Can we avoid it?
class _root_.NoZeroSMulDivisors' (M R : Type*) [Zero R] [SMul M R] : Prop where
  /-- If scalar multiplication yields zero, the vector was zero. -/
  eq_zero_of_smul_eq_zero : ∀ {c : M} {x : R}, c • x = 0 → x = 0
```

Xavier : I think I agree with this in general but for SKP maybe just use`(hφ : Function.Injective (φ : R → R))`? We could also add a more general case with `φ (leadingCoeff q) ≠ 0`.

María Inés: We need a class rather than an explicit hypothesis to be able to use typeclass inference.

## Slow instance synthesis in `FiniteOverAdjoinTranscendental`

The proof of the `aeval_aeval_eq_aeval_equivAdjoinOfTranscendental` and other theorem in that file are a bit slow because it used `map_add` which required
`AddHomClass` to be synthesised for the different maps. This is slow (~2.5sec)

Adding the instances in the proof in the form of
`let : AddHomClass (? →ₐ[?] ?) _ _ := ...`
does make things better but is inconvenient.

The other solution is to use less general theorems than `map_add` so that we don't chase
long synth diagrams.
Question: Why does `RingHom.map_add'` exist but not `AlgHom.map_add`.

I was using the following lemmas to speed up the proofs:
```
section AddHom

/-
These lemmas are currently used to speed up proofs.
It would be nice to be able to use `map_add` but it is quite slow.
-/

universe u v
variable {R A B : Type*} [CommSemiring R] [Semiring A] [Semiring B] [Algebra R A] [Algebra R B]

protected lemma AlgEquiv.map_add (f : A ≃ₐ[R] B) (a b : A) : f (a + b) = f a + f b :=
  map_add f a b

protected lemma AlgHom.map_add (f : A →ₐ[R] B) (a b : A) : f (a + b) = f a + f b :=
  map_add f a b

end AddHom
```

## Using isomorphisms instead of equality 

It is sometimes difficult to use equalities in certain proofs (where rewrites fail).
This can happen when, for example, rewritting a type. If something depends on
the term of the type being rewritten, lean usually fails to execute the rewrite.
In this case, it can be useful to state things in terms of an isomorphism. This needs a little bit of care, the following

```
example (x : A) [Semiring A] [Algebra R A] :
    (aeval (R := R) x).range ≃ₐ[R] adjoin R {x} := by
  rw [Algebra.adjoin_singleton_eq_range_aeval]

is hard to use. This works better because we hide all details in proofs, which get erased.

example (x : A) [Semiring A] [Algebra R A] :
    (aeval (R := R) x).range ≃ₐ[R] adjoin R {x} where
  toFun x := ⟨x.1, by rw [Algebra.adjoin_singleton_eq_range_aeval]; exact x.2⟩
  invFun x := ⟨x.1, by rw [← Algebra.adjoin_singleton_eq_range_aeval]; exact x.2⟩
  left_inv x := by simp
  right_inv x := by simp
  map_mul' x y := by simp
  map_add' x y:= by simp
  commutes' x := by simp
```

## Top level lemmas

In some proofs, it is sometimes necessary to use top-level API.
Indeed, unfolding definitions can create explosion is the term sizes which makes
the use of the simplifier really slow. This was the case in
```
theorem Bivariate.equivAdjoinOfTranscendental_swap_eq_aeval (x : A) (p : R[X][Y])
    (hx : Transcendental R x) :
    equivAdjoinOfTranscendental x hx (swap p) =
      aeval (C ⟨x, Algebra.self_mem_adjoin_singleton R x⟩) p := by
  induction p using Polynomial.induction_on' with
  | add => simp_all only [map_add]
  | monomial n a =>
    induction a using Polynomial.induction_on' with
    | add p q => simp_all only [map_add]
    | monomial => simp_all [C_mul_X_pow_eq_monomial]
```

## IsScalarTower instances

Given two Algebra instances `[Algebra A B]` and `[Algebra B C]`, instead of defining
`Algebra A C := (Algebra A B).comp (Algebra B C)` it is better to add
`[Algebra A C]` + `[IsScalarTower A B C]` as hypotheses.
Why?

## Alternative proof for `Valuation.transcendental_of_lt_one`
Instead of showing that `¬ isUnit → Trans` one could show that
every (nonzero) algebraic element is a unit.

To do this, use the relation for `w` that says that `∃p, p(w) = 0` and thus
we can write `v(aₙwⁿ) = v(∑ aᵢwⁱ)` obtaining `v(aₙwⁿ) = maxᵢ v(aᵢwⁱ)` and so
`v(w)` has to be `1`.

## Advantages of using `Prop` typed typeclass parameters.
See this [mwe](https://live.lean-lang.org/#codez=K4OwlgbgpgTgzlABMAUCgJlAZogCogLjxgHsAHQgXkThJhgE80BjAGwEM45EBbBgYQ5dcpCgAoASoUQAVBmSTAAlIgDuAC1hQUiXgxHlpuNOXYBHYEj4ARbAfFSichchUBtPoM5x7iCQF1pADl2ABcqHRo6RjRMHGtpZyQCalp6JhQ2bz0vLmsw9kRJRPlFFQ0tSJsC6WsTMnNLPVssfNDC4qdS10QPASE4NsKA4LCI3TSYlAh2GDB2ACNWJElAQII%2FQCCCEpdlNCgAD3YeMmWi9QlViS2iC8RqK%2FdPAd8LwL7cn1FNwKIbOy%2FbtQ%2FlgXtdqAsmLpmCQQABzGB7Q7HU5ic6Xa5%2Bdb3DaPfreIaYt5PfE1K4%2FZrYAmAimtUlgxAQyLQuEIibRBhAA).



##  Implementation note for ConstantExtensions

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

### Comments

- Not using `IntermediateField` is much faster but then since we don't carry the information
that `E` is a subfield of `F` in the type, we can't declare that `E/Fq` is finite as an instance.
I think that's probably fine what do you think?

- I feel that using the combination of `Algebra`, `IsScalarTower` and `FaithfulSMul` kind of makes
  more sense in this case.

  What really is the difference of using something like:
  `local instance : Algebra E[X] F := (aeval (R := E) (algebraMap (RatFunc Fq) F X)).toAlgebra`
  versus a bunch of hypotheses (here a combination of `Algebra`, `IsScalarTower` and
  `FaithfulSMul`) that enforce it?