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
