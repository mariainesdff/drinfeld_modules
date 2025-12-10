## NoZeroSMulDivisors'

```
-- TODO: move. Can we avoid it?
class _root_.NoZeroSMulDivisors' (M R : Type*) [Zero R] [SMul M R] : Prop where
  /-- If scalar multiplication yields zero, the vector was zero. -/
  eq_zero_of_smul_eq_zero : ∀ {c : M} {x : R}, c • x = 0 → x = 0
```

Xavier : I think I agree with this in general but for SKP maybe just use`(hφ : Function.Injective (φ : R → R))`? We could also add a more general case with `φ (leadingCoeff q) ≠ 0`.

María Inés: We need a class rather than an explicit hypothesis to be able to use typeclass inference.