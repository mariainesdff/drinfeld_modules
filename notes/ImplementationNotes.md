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

## Using @[congr]

In the goal
```
⊢ finrank k (ResidueField w.toValuationSubring) = finrank k (ResidueField (q.valuation F).valuationSubring)
```
Just knowing `w.toValuationSubring = (q.valuation F).valuationSubring` is not enough because a
plain `rw` does not go through because it is blocked by `Algebra k ↥(q.valuation F).valuationSubring`.
Note that the solutions discussed in `### Grind prood and rewrite in dependent types` do not 
apply here. (Explain)

At first we used
```
  change Module.finrank k (IsLocalRing.ResidueField w.toValuationSubring) =
    Module.finrank k (IsLocalRing.ResidueField (q.valuation F).valuationSubring)
  refine LinearEquiv.finrank_eq (R := k) ?_
  -- Step 1: `RingEquiv` between carriers via `subringCongr`
  let e_ring : w.toValuationSubring ≃+* (q.valuation F).valuationSubring :=
    RingEquiv.subringCongr (congrArg ValuationSubring.toSubring (by simp [q, P]))
  -- Step 2: push through residue field via `IsLocalRing.ResidueField.mapEquiv`.
  let e_resid : IsLocalRing.ResidueField w.toValuationSubring ≃+*
      IsLocalRing.ResidueField (q.valuation F).valuationSubring :=
    IsLocalRing.ResidueField.mapEquiv e_ring
  -- Step 3: promote `e_resid` to an `AlgEquiv` over `k`, then convert to `LinearEquiv`.
  exact (AlgEquiv.ofRingEquiv (R := k) (f := e_resid) (fun r => rfl)).toLinearEquiv
```

However another solution is to use a `congr` lemma. (See `ValuationSubring.finrank_residueField_congr`)
This allows us to the `rw` using `simp`.

### Grind prood and rewrite in dependent types

Note on dependent rewrites and grind in the following proof:

### The problem

Let `S₁` and `S₂` be valuation subrings of `K` and `𝔐 S` be the maximal ideal associated
to a valuation subring `S`. Note that in this example `S₁` and `S₂` are not variables which means
that the `subst` tactic does not apply out of the box.
We have the following goal:

```
⊢ ...
heq : (𝔐 S₁ : Ideal S₁) = (span {⟨π, (hmem : π ∈ S₁)⟩} : Ideal S₁)
hmem : π ∈ S₁
h_sub : S₁ = S₂
π : K
```

Using `rw [h_sub]` at `heq` successfully abstracts the 3 of the 4 occurrences of `S₁`
```
fun _a ↦ (𝔐 _a : Ideal _a) = (span {⟨π, (hmem : π ∈ S₁)⟩} : Ideal _a)
```
which misses `(hmem : π ∈ S₁)`. (TODO explain why - `hmem` is a free var., it lives elsewhere
in the context independently of heq.)

### Solutions

The solution is using the equivalent `revert + rw` / `generalize + subst` or using `grind`.

#### `revert + rw`

If we revert the hypotheses
```
heq : 𝔐 S₁ = span {⟨π, hmem⟩}
hmem : π ∈ S₁
```
we obtain the following target in the goal
```
∀ (hmem : π ∈ S₁),
  v.IsUniformizer ↑⟨π, hmem⟩ → 𝔐 S₁ = Ideal.span {⟨π, hmem⟩}
    → w.IsUniformizer π
```
and `rw [h_sub]` successfully abstracts all occurrences of `S₁`.

#### `generalize + subst`

Looking at the
second, we abstract the valuation subring `S₁` to a variable `S`:
```
generalize S₁ = S at hmem heq h_sub
```
after which the `subst` tactic will handle the proper reverting and substituting of the context.
Also note that `hmem` needs to be generalized before `heq` since it occurs in it as the
`generalize` tactic assumes it should not. (The `revert` tactic is not sensitive to order,
the distinction looks like a design decision but maybe we should ask?)

#### `grind`

The same goal as above is easily seen to be equivalent to
```
⊢ 𝔐 S₂ = Ideal.span {⟨π, h_sub ▸ hmem⟩}
heq : 𝔐 S₁ = span {⟨π, hmem⟩}
hmem : π ∈ S₁
h_sub : S₁ = S₂
```
From `h_sub`, we get two results. On one side,
```
𝔐 S₁ ≍ 𝔐 S₂
```
and on the other we have that
```
(⟨π, ...⟩ : S₁) ≍ (⟨π, ...⟩ : S₂)
```
which, unfolded looks like
```
@mk K (· ∈ S₁) π _proof1 ≍ @mk K (· ∈ S₂) π _proof2
```
which are ≍ by congruence. Indeed, `(· ∈ S₁) = (· ∈ S₂)` is derived from `h_sub`.


With these, we get
```
𝔐 S₂ ≍ 𝔐 S₁ = span {⟨π, hmem⟩} ≍ span {⟨π, h_sub ▸ hmem⟩}
```
which is an (homogenous) equality.

Here is how to recreate the goal
```
lemma IsEquiv.isUniformizer' {K Γ Γ' : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
    [LinearOrderedCommGroupWithZero Γ'] {v : Valuation K Γ} {w : Valuation K Γ'} (h : v.IsEquiv w)
    [v.IsRankOneDiscrete] [w.IsRankOneDiscrete] {π : K} (hπ : v.IsUniformizer π) :
    w.IsUniformizer π := by
  have h_sub : v.valuationSubring = w.valuationSubring := (isEquiv_iff_valuationSubring _ _).mp h
  have hmem : π ∈ v.valuationSubring := hπ.val_lt_one.le -- with mem_valuationSubring_iff
  let y := (⟨π, by simpa [h_sub] using hmem⟩ : w.valuationSubring)
  change v.IsUniformizer (⟨π, hmem⟩ : v.valuationSubring) at hπ
  have heq := hπ.is_generator
  change w.IsUniformizer y
  apply isUniformizer_of_maximalIdeal_eq_span
  grind
  -- Note this grind is doing a lot here!
  -- It is solving the goal through hEq - which I believe would be quite
  -- hard to do manually!
  -- TODO: Add note about this.
  -- NOTE (MI): The alternative proof below does not rely on HEq (as recommended).
```
Here is the online version:
https://live.lean-lang.org/#codez=JYWwDg9gTgLgBAWQIYwBYBtgCMBQOJgCmAdnAGpLoCuKwExe6hIIScAkgM4CiAjlcABuAOmCcAqsWAAzaCGAAvQlADkcAN4BpOIGTgXWoBccACoBPIgCoAvnADaAMWCF0AEziaAunYAywYoSQoAHkoF2VCFwBhCBYAcSgIKjAAdWA0AC1lCF0PHDh8nz8A4NDwqJiQeMSUtNRMhP0vdUE4IwpqWnp3XRt1AHdW8koaGDpSbR0VGwAKVEGRLj4BFr6ASjyC2wXOACUkYgBrIP8AETEAYyhCGEIvWz7hLj3D48Izzkvr241AAeBBzRmqD%2BRm2khkckUyjgP1WrQ2%2BQeXDBsig8iUUGhrQAvHAsKYNqgkIJCHBUAB9ThULDzYSCYadYgAZSpUD8AHM4DiHnSOqN6MysKziByDDjpmIlkIyTJpGSeSMxgKhRyyXAyathOBSQSiSTUCBmIM%2FoAIIjgInlDKV7OxpJ%2BtMoZPQMDJ9EIwiYcAAtJ64H1anADSA5fS%2BUyWezpdJpBsmPBTDbpoAL8h%2BABpcfHOKAwGxbOTKVgvFRM8LSYHAJfkg25IcV4eF63y50JwpJoKkKLRUKTqdLzArIPtvJrgvZsJQtp1xNJhF4NqBok4ZLZJGUKGgG0b%2ByXvseEjbEPRcHx%2BSQYDA6HjYmR%2B%2BULtlrAAHqBKOwwg7pxTswx8myhS4gA