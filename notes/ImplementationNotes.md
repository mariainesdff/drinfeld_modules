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