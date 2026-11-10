/-
Copyright (c) 2026 María Inés de Frutos-Fernández, Xavier Généreux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: María Inés de Frutos-Fernández, Xavier Généreux
-/
import DrinfeldModules.ForMathlib.Algebra.SkewPolynomial.Additive.RingFrobData
import DrinfeldModules.ForMathlib.Algebra.SkewPolynomial.AlgebraMap
import DrinfeldModules.ForMathlib.Algebra.SkewPolynomial.Coeff
import DrinfeldModules.Infrastructure.SkewPoly.Attr
import DrinfeldModules.Infrastructure.SkewPoly.FractionQF
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ext
import Mathlib.Util.AtomM.Recurse
import Mathlib.Util.AtLocation

/-!
# Normal-form tactics for `SkewPolynomial`

This file contains 3 tactics that tackle goals on skew polynomials.

Only goals composed of the following grammar are currently supported:

- (Basic operations):   `+`, `-`, `*`, `•`
- (Powers):             `^`, if the base is `X`, both closed numerals and variables are supported
- (Poly. constructors): `C`, `monomial`, `algebraMap`, `X`

* `skew_coeffs` normalises both side of an inequality, matches the powers on both sides,
   and creates a number of equality goals at the levels of coefficients for the user to prove.
   This tactuc is an analogue and inspired by `match_scalars`.
* `skew_poly (config)? [rel…]?` closes equalities of skew polynomials. It first does something
  similar to `skew_coeffs` but then tries to automatically discharge the equalities using `grind`.
  Further relations can be passed into the `[rel]?` field. If the coefficients contain fractions,
  the equalities are firstly normalized to eliminates denominators before they are passed to
  `grind`.
* `skew_poly_nf` only normalizes: both side of an equality are rewritten to the monomial form
  `C c₀ + C c₁ * X + ⋯ + C cₙ * X ^ dₙ`. The usual syntax `skew_poly_nf at h ⊢ *` is also supported
  to rewrite at the level of hypotheses.


## Design notes: discharging the coefficient identities

* `grind` pays a fixed per-call setup. The coefficient matched equalities is passed to
  `grind` as one conjunction instead of grind solving `n` goals.
* Ring-valued definitions occurring in a key (`a₂`, `tK`, …) are unfolded by `simp only`
  *before* `grind` sees the goal.
-/

namespace SkewNF

open SkewPolynomial

theorem frob_iterate_pow {R : Type*} {p k : ℕ} [CommSemiring R] [CharP R p]
    [Fact (Nat.Prime p)] [RingFrobData R p k] (n : ℕ) (c : R) :
    SkewPolynomial.φ^[n] c = c ^ (p ^ k) ^ n := by
  rw [SkewPolynomial.φ_iterate_apply, RingFrobData.smul_apply R p k]
  simp

/-! ### The twist

Rewrite rules for the twist. -/

section Twist

variable {R : Type*} [Semiring R] [MulSemiringAction (Multiplicative ℕ) R]

@[skew_twist high] theorem φ_zero : φ (0 : R) = 0 := map_zero _

@[skew_twist high] theorem φ_one : φ (1 : R) = 1 := map_one _

@[skew_twist high] theorem φ_add (a b : R) : φ (a + b) = φ a + φ b := map_add _ a b

@[skew_twist high] theorem φ_mul (a b : R) : φ (a * b) = φ a * φ b := map_mul _ a b

@[skew_twist high] theorem φ_pow (a : R) (n : ℕ) : φ (a ^ n) = φ a ^ n := map_pow _ a n

/-! #### The iterated twist -/

@[simp, skew_twist high] theorem φ_iterate_zero (c : R) : φ^[0] c = c := rfl

/-- Unfold literal iterates one step at a time; the `n + 1` pattern matches literal counts
but not symbolic ones, so symbolic iterates are left for `frob_iterate_pow`. -/
@[skew_twist high] theorem φ_iterate_succ (n : ℕ) (c : R) : φ^[n + 1] c = φ (φ^[n] c) :=
  Function.iterate_succ_apply' ..

@[skew_twist high] theorem φ_iterate_add (d : ℕ) (a b : R) :
    φ^[d] (a + b) = φ^[d] a + φ^[d] b := by
  simp only [φ_iterate_apply, smul_add]

@[skew_twist high] theorem φ_iterate_mul (d : ℕ) (a b : R) :
    φ^[d] (a * b) = φ^[d] a * φ^[d] b := by
  simp only [φ_iterate_apply, smul_mul']

@[skew_twist high] theorem φ_iterate_pow (d : ℕ) (a : R) (n : ℕ) :
    φ^[d] (a ^ n) = φ^[d] a ^ n := by
  simp only [φ_iterate_apply, smul_pow']

@[skew_twist high] theorem φ_iterate_zero' (d : ℕ) : φ^[d] (0 : R) = 0 := by
  simp only [φ_iterate_apply, smul_zero]

@[skew_twist high] theorem φ_iterate_one' (d : ℕ) : φ^[d] (1 : R) = 1 := by
  simp only [φ_iterate_apply, smul_one]

/-- Collapse nested iterates. -/
@[skew_twist] theorem φ_iterate_iterate (a b : ℕ) (c : R) : φ^[a] (φ^[b] c) = φ^[a + b] c :=
  (Function.iterate_add_apply _ a b c).symm

end Twist

@[skew_twist] theorem pow_pow {M : Type*} [Monoid M] (a : M) (m n : ℕ) :
    (a ^ m) ^ n = a ^ (m * n) :=
  (pow_mul a m n).symm

@[skew_twist] theorem zero_pow_succ {M : Type*} [MonoidWithZero M] (n : ℕ) :
    (0 : M) ^ (n + 1) = 0 := by
  rw [pow_succ, mul_zero]

/-- Unfold the `RingFrobData`-induced twist to the Frobenius power map. The `low` priority
lets the structural `skew_twist` rules distribute `φ` to atoms first. -/
@[skew_twist low] theorem φ_frob {R : Type*} {p k : ℕ} [CommSemiring R] [CharP R p]
    [Fact (Nat.Prime p)] [RingFrobData R p k] (c : R) : φ c = c ^ p ^ k := by
  simpa using frob_iterate_pow (R := R) 1 c

-- `frob_iterate_pow` unfolds a symbolic iterate of the `RingFrobData`-induced twist to a
-- Frobenius power
attribute [skew_twist low] frob_iterate_pow

/-! ### The degree-tagged evaluator -/

section EvalD

variable {R : Type*} [Semiring R] [MulSemiringAction (Multiplicative ℕ) R]

/-- Evaluate a list of (coefficient, degree) pairs as a skew polynomial. -/
noncomputable def evalD : List (R × ℕ) → SkewPolynomial R
  | [] => 0
  | (c, d) :: l => C c * X ^ d + evalD l

theorem evalD_nil : evalD ([] : List (R × ℕ)) = 0 := rfl

theorem evalD_cons (c : R) (d : ℕ) (l : List (R × ℕ)) :
    evalD ((c, d) :: l) = C c * X ^ d + evalD l := rfl

theorem single (c : R) (d : ℕ) : evalD [(c, d)] = C c * X ^ d := by
  rw [evalD_cons, evalD_nil, add_zero]

/-- Product of two tagged monomials: the left degree twists the right coefficient
(`SkewPolynomial.C_mul_X_pow`). -/
theorem single_mul_single (c c' : R) (d d' : ℕ) :
    (C c * X ^ d) * (C c' * X ^ d') = C (c * φ^[d] c') * X ^ (d + d') := by
  rw [mul_assoc, ← mul_assoc (X ^ d), ← C_mul_X_pow, mul_assoc, ← pow_add, ← mul_assoc, ← C_mul]

/-! #### Merge steps for addition -/

theorem add_nil_left (l : List (R × ℕ)) : evalD ([] : List (R × ℕ)) + evalD l = evalD l := by
  rw [evalD_nil, zero_add]

theorem add_nil_right (l : List (R × ℕ)) : evalD l + evalD ([] : List (R × ℕ)) = evalD l := by
  rw [evalD_nil, add_zero]

theorem add_left (c : R) (d : ℕ) {l₁ l₂ l : List (R × ℕ)}
    (h : evalD l₁ + evalD l₂ = evalD l) :
    evalD ((c, d) :: l₁) + evalD l₂ = evalD ((c, d) :: l) := by
  rw [evalD_cons, evalD_cons, add_assoc, h]

theorem add_right (c : R) (d : ℕ) {l₁ l₂ l : List (R × ℕ)}
    (h : evalD l₁ + evalD l₂ = evalD l) :
    evalD l₁ + evalD ((c, d) :: l₂) = evalD ((c, d) :: l) := by
  rw [evalD_cons, evalD_cons, add_left_comm, h]

theorem add_collect (c₁ c₂ : R) (d : ℕ) {l₁ l₂ l : List (R × ℕ)}
    (h : evalD l₁ + evalD l₂ = evalD l) :
    evalD ((c₁, d) :: l₁) + evalD ((c₂, d) :: l₂) = evalD ((c₁ + c₂, d) :: l) := by
  rw [evalD_cons, evalD_cons, evalD_cons, add_add_add_comm, ← h, map_add, add_mul]

/-! #### Steps for multiplication -/

theorem nil_mul (l : List (R × ℕ)) :
    evalD ([] : List (R × ℕ)) * evalD l = evalD ([] : List (R × ℕ)) := by
  rw [evalD_nil, zero_mul]

theorem entry_mul_nil (c : R) (d : ℕ) :
    (C c * X ^ d) * evalD ([] : List (R × ℕ)) = evalD ([] : List (R × ℕ)) := by
  rw [evalD_nil, mul_zero]

theorem entry_mul_cons (c : R) (d : ℕ) (c' : R) (d' : ℕ) {e : ℕ} {l₂ L' L : List (R × ℕ)}
    (hd : d + d' = e)
    (h : (C c * X ^ d) * evalD l₂ = evalD L')
    (hadd : evalD [(c * φ^[d] c', e)] + evalD L' = evalD L) :
    (C c * X ^ d) * evalD ((c', d') :: l₂) = evalD L := by
  rw [evalD_cons, mul_add, h, single_mul_single, hd, ← single, hadd]

theorem cons_mul (c : R) (d : ℕ) {l₁ l₂ L₁ L₂ L : List (R × ℕ)}
    (h₁ : (C c * X ^ d) * evalD l₂ = evalD L₁)
    (h₂ : evalD l₁ * evalD l₂ = evalD L₂)
    (h₃ : evalD L₁ + evalD L₂ = evalD L) :
    evalD ((c, d) :: l₁) * evalD l₂ = evalD L := by
  rw [evalD_cons, add_mul, h₁, h₂, h₃]

/-! #### Congruence lemmas driving the parser -/

theorem zero_congr : (0 : SkewPolynomial R) = evalD [] := rfl

theorem one_congr : (1 : SkewPolynomial R) = evalD [((1 : R), 0)] := by
  rw [single, C_1, _root_.pow_zero, mul_one]

theorem C_congr (a : R) : C a = evalD [(a, 0)] := by
  rw [single, _root_.pow_zero, mul_one]

theorem X_congr : (X : SkewPolynomial R) = evalD [((1 : R), 1)] := by
  rw [single, C_1, one_mul, pow_one]

theorem X_pow_congr (n : ℕ) : (X : SkewPolynomial R) ^ n = evalD [((1 : R), n)] := by
  rw [single, C_1, one_mul]

theorem monomial_congr (n : ℕ) (a : R) : monomial n a = evalD [(a, n)] := by
  rw [single]
  induction n with
  | zero => rw [_root_.pow_zero, mul_one, monomial_zero_left]
  | succ m ih =>
    rw [_root_.pow_succ, ← mul_assoc, ← ih, ← monomial_one_one_eq_X, monomial_mul_monomial]
    simp

theorem ofNat_congr (n : ℕ) [n.AtLeastTwo] :
    (OfNat.ofNat n : SkewPolynomial R) = evalD [((OfNat.ofNat n : R), 0)] := by
  rw [← C_congr, ← CRingHom_eq_C, map_ofNat]

theorem add_congr {x y : SkewPolynomial R} {l₁ l₂ l : List (R × ℕ)} (hx : x = evalD l₁)
    (hy : y = evalD l₂) (h : evalD l₁ + evalD l₂ = evalD l) : x + y = evalD l := by
  rw [hx, hy, h]

theorem mul_congr {x y : SkewPolynomial R} {l₁ l₂ l : List (R × ℕ)} (hx : x = evalD l₁)
    (hy : y = evalD l₂) (h : evalD l₁ * evalD l₂ = evalD l) : x * y = evalD l := by
  rw [hx, hy, h]

theorem smul_congr {x : SkewPolynomial R} {la lx L : List (R × ℕ)} (a : R)
    (hCa : C a = evalD la) (hx : x = evalD lx)
    (h : evalD la * evalD lx = evalD L) : a • x = evalD L := by
  rw [← C_mul', hCa, hx, h]

theorem pow_zero_congr (x : SkewPolynomial R) : x ^ 0 = evalD [((1 : R), 0)] := by
  rw [_root_.pow_zero, one_congr]

theorem pow_one_congr {x : SkewPolynomial R} {l : List (R × ℕ)} (hx : x = evalD l) :
    x ^ 1 = evalD l := by
  rw [pow_one, hx]

theorem pow_bit0_congr {x : SkewPolynomial R} {l L : List (R × ℕ)} {n : ℕ}
    (hn : x ^ n = evalD l) (h : evalD l * evalD l = evalD L) : x ^ (2 * n) = evalD L := by
  rw [two_mul, pow_add, hn, h]

theorem pow_bit1_congr {x : SkewPolynomial R} {lb l L L' : List (R × ℕ)} {n : ℕ}
    (hx : x = evalD lb) (hn : x ^ n = evalD l) (h : evalD l * evalD l = evalD L)
    (h' : evalD L * evalD lb = evalD L') : x ^ (2 * n + 1) = evalD L' := by
  rw [_root_.pow_succ, two_mul, pow_add, hn, hx, h, h']

/-! #### Comparison emitters -/

theorem eq_cons_cons (d : ℕ) {c₁ c₂ : R} {l₁ l₂ : List (R × ℕ)} (h₁ : c₁ = c₂)
    (h₂ : evalD l₁ = evalD l₂) : evalD ((c₁, d) :: l₁) = evalD ((c₂, d) :: l₂) := by
  rw [evalD_cons, evalD_cons, h₁, h₂]

theorem eq_cons_zero (d : ℕ) {c : R} {l₁ l₂ : List (R × ℕ)} (h₁ : c = 0)
    (h₂ : evalD l₁ = evalD l₂) : evalD ((c, d) :: l₁) = evalD l₂ := by
  rw [evalD_cons, h₁, map_zero, zero_mul, zero_add, h₂]

theorem eq_zero_cons (d : ℕ) {c : R} {l₁ l₂ : List (R × ℕ)} (h₁ : c = 0)
    (h₂ : evalD l₁ = evalD l₂) : evalD l₁ = evalD ((c, d) :: l₂) :=
  (eq_cons_zero d h₁ h₂.symm).symm

end EvalD

theorem algebraMap_congr {R : Type*} [Semiring R] [MulSemiringAction (Multiplicative ℕ) R]
    {R' : Type*} [CommSemiring R'] [Algebra R' R] [SMulCommClass (Multiplicative ℕ) R' R]
    (c : R') : algebraMap R' (SkewPolynomial R) c = evalD [(algebraMap R' R c, 0)] := by
  rw [SkewPolynomial.algebraMap_apply]
  exact C_congr _

section EvalDRing

variable {R : Type*} [Ring R] [MulSemiringAction (Multiplicative ℕ) R]

theorem neg_nil : -evalD ([] : List (R × ℕ)) = evalD ([] : List (R × ℕ)) := by
  rw [evalD_nil, neg_zero]

theorem neg_cons (c : R) (d : ℕ) {l l' : List (R × ℕ)} (h : -evalD l = evalD l') :
    -evalD ((c, d) :: l) = evalD ((-c, d) :: l') := by
  rw [evalD_cons, neg_add, evalD_cons, ← h, map_neg, neg_mul]

theorem neg_congr {x : SkewPolynomial R} {l l' : List (R × ℕ)} (hx : x = evalD l)
    (h : -evalD l = evalD l') : -x = evalD l' := by
  rw [hx, h]

theorem sub_congr {x y : SkewPolynomial R} {l₁ l₂ l₂' l : List (R × ℕ)} (hx : x = evalD l₁)
    (hy : y = evalD l₂) (hneg : -evalD l₂ = evalD l₂')
    (h : evalD l₁ + evalD l₂' = evalD l) : x - y = evalD l := by
  rw [sub_eq_add_neg, hx, hy, hneg, h]

end EvalDRing

/-! ### The tactics -/

open Lean Meta Elab Tactic
open Mathlib.Tactic (AtomM)

/-- Extract the coefficient ring from the type of a `SkewPolynomial` expression. -/
def coeffRingOf (e : Expr) : MetaM Expr := do
  let ty ← whnf (← inferType e)
  match ty.getAppFnArgs with
  | (``SkewMonoidAlgebra, args) => return args[0]!
  | (``SkewPolynomial, args) => return args[0]!
  | _ => throwError "skew tactic: not a skew polynomial{indentExpr e}"

/-- Degree-tagged entry:  coefficient and degree expressions plus the
degree's sort key. First the closed numeral degrees in ascending order `(0, val)` followed by
symbolic degrees in order of occurrence `(1, idx)`. -/
structure DEntry where
  /-- The coefficient. -/
  coeff : Expr
  /-- The degree, an `ℕ`-expression (either a literal, or the interned repr. of its defeq class). -/
  deg : Expr
  /-- The sort key. -/
  key : Nat × Nat
  deriving Inhabited

/-- Canonicalize a degree expression: evaluable degrees become literals with key `(0, value)`;
symbolic degrees are interned up to defeq and replaced by their stored representative, with
key `(1, index)`. -/
def mkDeg (d : Expr) : AtomM (Expr × (Nat × Nat)) := do
  match ← (Lean.Meta.evalNat d).run with
  | some v => return (mkNatLit v, (0, v))
  | none =>
    let (_, i, rep) ← AtomM.containsThenAdd d
    return (rep, (1, i))

/-- Add two canonical degrees, symbolic parts first; returns the canonical sum, its key, and
a proof `d₁ + d₂ = canonical`. -/
def addDeg (d₁ d₂ : Expr) : AtomM (Expr × (Nat × Nat) × Expr) := do
  match ← (Lean.Meta.evalNat d₁).run, ← (Lean.Meta.evalNat d₂).run with
  | some v₁, some v₂ =>
    return (mkNatLit (v₁ + v₂), (0, v₁ + v₂), ← mkAppM ``Eq.refl #[mkNatLit (v₁ + v₂)])
  | some 0, none =>
    let (rep, key) ← mkDeg d₂
    return (rep, key, ← mkAppM ``Nat.zero_add #[d₂])
  | none, some 0 =>
    let (rep, key) ← mkDeg d₁
    return (rep, key, ← mkAppM ``Nat.add_zero #[d₁])
  | some _, none =>
    let (rep, key) ← mkDeg (← mkAppM ``HAdd.hAdd #[d₂, d₁])
    return (rep, key, ← mkAppM ``Nat.add_comm #[d₁, d₂])
  | none, _ =>
    let (rep, key) ← mkDeg (← mkAppM ``HAdd.hAdd #[d₁, d₂])
    return (rep, key, ← mkAppM ``Eq.refl #[rep])

/-- The expression `(c, d) : R × ℕ` of an entry. -/
def DEntry.toExpr (e : DEntry) : MetaM Expr := mkAppM ``Prod.mk #[e.coeff, e.deg]

/-- Strict lexicographic comparison of sort keys. -/
def keyLt (k₁ k₂ : Nat × Nat) : Bool :=
  k₁.1 < k₂.1 || (k₁.1 == k₂.1 && k₁.2 < k₂.2)

/-- The list expression of a tagged list, over coefficient ring `R`. -/
def mkListExpr (R : Expr) (l : List DEntry) : MetaM Expr := do
  let ty ← mkAppM ``Prod #[R, mkConst ``Nat]
  mkListLit ty (← l.mapM DEntry.toExpr)

/-- The expression `evalD l`, over coefficient ring `R`. -/
def mkEvalD (R : Expr) (l : List DEntry) : MetaM Expr := do
  mkAppOptM ``evalD #[some R, none, none, some (← mkListExpr R l)]

/-- Merge two sorted tagged lists, collecting coefficients at equal degrees; returns the
merged list and a proof `evalD l₁ + evalD l₂ = evalD merged`. -/
partial def addD (R : Expr) : List DEntry → List DEntry → AtomM (List DEntry × Expr)
  | [], l₂ => do
    return (l₂, ← mkAppOptM ``add_nil_left #[some R, none, none, some (← mkListExpr R l₂)])
  | l₁, [] => do
    return (l₁, ← mkAppOptM ``add_nil_right #[some R, none, none, some (← mkListExpr R l₁)])
  | e₁ :: t₁, e₂ :: t₂ => do
    if keyLt e₁.key e₂.key then
      let (t, p) ← addD R t₁ (e₂ :: t₂)
      return (e₁ :: t, ← mkAppM ``add_left #[e₁.coeff, e₁.deg, p])
    else if keyLt e₂.key e₁.key then
      let (t, p) ← addD R (e₁ :: t₁) t₂
      return (e₂ :: t, ← mkAppM ``add_right #[e₂.coeff, e₂.deg, p])
    else
      let (t, p) ← addD R t₁ t₂
      let c ← mkAppM ``HAdd.hAdd #[e₁.coeff, e₂.coeff]
      return ({ e₁ with coeff := c } :: t,
        ← mkAppM ``add_collect #[e₁.coeff, e₂.coeff, e₁.deg, p])

/-- Multiply the tagged monomial `(c, d)` by a sorted tagged list; returns the (sorted)
product list and a proof `(C c * X ^ d) * evalD l₂ = evalD out`. -/
partial def entryMul (R f : Expr) (c d : Expr) :
    List DEntry → AtomM (List DEntry × Expr)
  | [] => do return ([], ← mkAppM ``entry_mul_nil #[c, d])
  | e :: t => do
    let (L', p) ← entryMul R f c d t
    let fc := mkApp (← mkAppM ``Nat.iterate #[f, d]) e.coeff
    let c' ← mkAppM ``HMul.hMul #[c, fc]
    let (dd, ddKey, hd) ← addDeg d e.deg
    let (L, pAdd) ← addD R [⟨c', dd, ddKey⟩] L'
    return (L, ← mkAppM ``entry_mul_cons #[c, d, e.coeff, e.deg, hd, p, pAdd])

/-- Multiply two sorted tagged lists; returns the product list and a proof
`evalD l₁ * evalD l₂ = evalD out`. -/
partial def mulD (R f : Expr) : List DEntry → List DEntry → AtomM (List DEntry × Expr)
  | [], l₂ => do
    return ([], ← mkAppOptM ``nil_mul #[some R, none, none, some (← mkListExpr R l₂)])
  | e :: t, l₂ => do
    let (L₁, p₁) ← entryMul R f e.coeff e.deg l₂
    let (L₂, p₂) ← mulD R f t l₂
    let (L, p₃) ← addD R L₁ L₂
    return (L, ← mkAppM ``cons_mul #[e.coeff, e.deg, p₁, p₂, p₃])

/-- The canonical literal `(n : R)` in `OfNat` form, as the simp lemmas expect it. -/
def mkLit (R : Expr) (n : Nat) : MetaM Expr :=
  mkAppOptM ``OfNat.ofNat #[some R, some (mkRawNatLit n), none]

/-- The entry `(1, 0)`, i.e. the constant `1`. -/
def oneEntry (R : Expr) : MetaM DEntry := do
  return ⟨← mkLit R 1, mkNatLit 0, (0, 0)⟩

/-- Negate a tagged list entrywise; returns the list and a proof
`-evalD l = evalD out`. -/
partial def negD (R : Expr) : List DEntry → AtomM (List DEntry × Expr)
  | [] => do return ([], ← mkAppOptM ``neg_nil #[some R, none, none])
  | e :: t => do
    let (t', p) ← negD R t
    let c ← mkAppM ``Neg.neg #[e.coeff]
    return ({ e with coeff := c } :: t', ← mkAppM ``neg_cons #[e.coeff, e.deg, p])

/-- Build `x ^ n = evalD …` by binary exponentiation, given `pa : x = evalD la`. -/
partial def powD (R f : Expr) (a pa : Expr) (la : List DEntry) :
    Nat → AtomM (List DEntry × Expr)
  | 0 => do return ([← oneEntry R], ← mkAppM ``pow_zero_congr #[a])
  | 1 => do return (la, ← mkAppM ``pow_one_congr #[pa])
  | n => do
    let (l, p) ← powD R f a pa la (n / 2)
    let (L, pm) ← mulD R f l l
    if n % 2 == 0 then
      return (L, ← mkAppM ``pow_bit0_congr #[p, pm])
    else
      let (L', pm') ← mulD R f L la
      return (L', ← mkAppM ``pow_bit1_congr #[pa, p, pm, pm'])

/-- Parse a `SkewPolynomial` expression into a sorted degree-tagged list, returning the list
and a proof of `e = SkewNF.evalD L`. -/
partial def parseD (R f : Expr) (e : Expr) : AtomM (List DEntry × Expr) := do
  let e ← whnfR e
  match e.getAppFnArgs with
  | (``HAdd.hAdd, #[_, _, _, _, a, b]) =>
    let (l₁, p₁) ← parseD R f a
    let (l₂, p₂) ← parseD R f b
    let (l, p) ← addD R l₁ l₂
    return (l, ← mkAppM ``add_congr #[p₁, p₂, p])
  | (``HMul.hMul, #[_, _, _, _, a, b]) =>
    let (l₁, p₁) ← parseD R f a
    let (l₂, p₂) ← parseD R f b
    let (l, p) ← mulD R f l₁ l₂
    return (l, ← mkAppM ``mul_congr #[p₁, p₂, p])
  | (``HSub.hSub, #[_, _, _, _, a, b]) =>
    let (l₁, p₁) ← parseD R f a
    let (l₂, p₂) ← parseD R f b
    let (l₂', pn) ← negD R l₂
    let (l, p) ← addD R l₁ l₂'
    return (l, ← mkAppM ``sub_congr #[p₁, p₂, pn, p])
  | (``Neg.neg, #[_, _, a]) =>
    let (la, pa) ← parseD R f a
    let (l', pn) ← negD R la
    return (l', ← mkAppM ``neg_congr #[pa, pn])
  | (``HSMul.hSMul, #[_, _, _, _, s, a]) =>
    let (lx, px) ← parseD R f a
    try
      let pCa ← mkAppM ``C_congr #[s]
      let la : List DEntry := [⟨s, mkNatLit 0, (0, 0)⟩]
      let (l, p) ← mulD R f la lx
      return (l, ← mkAppM ``smul_congr #[s, pCa, px, p])
    catch _ => throwError "skew tactic: unsupported scalar in{indentExpr e}"
  | (``HPow.hPow, #[_, _, _, _, a, n]) => do
    let a' ← whnfR a
    if a'.getAppFn.constName? == some ``SkewPolynomial.X then
      let (d, key) ← mkDeg n
      return ([⟨← mkLit R 1, d, key⟩],
        ← mkAppOptM ``X_pow_congr #[some R, none, none, some n])
    else
      let some nl ← (Lean.Meta.evalNat n).run
        | throwError
            "skew tactic: symbolic exponents are only supported on `X`; in{indentExpr e}"
      let (la, pa) ← parseD R f a
      powD R f a pa la nl
  | (``OfNat.ofNat, #[_, nExpr, _]) =>
    match nExpr.rawNatLit? with
    | some 0 => do return ([], ← mkAppOptM ``zero_congr #[some R, none, none])
    | some 1 => do
      return ([← oneEntry R], ← mkAppOptM ``one_congr #[some R, none, none])
    | some _ => do
      let c ← mkAppOptM ``OfNat.ofNat #[some R, some nExpr, none]
      return ([⟨c, mkNatLit 0, (0, 0)⟩],
        ← mkAppOptM ``ofNat_congr #[some R, none, none, some nExpr, none])
    | none => throwError "skew tactic: unsupported numeral in{indentExpr e}"
  | (``Zero.zero, _) => do return ([], ← mkAppOptM ``zero_congr #[some R, none, none])
  | (``One.one, _) => do
    return ([← oneEntry R], ← mkAppOptM ``one_congr #[some R, none, none])
  | (``SkewPolynomial.X, _) => do
    return ([⟨← mkLit R 1, mkNatLit 1, (0, 1)⟩],
      ← mkAppOptM ``X_congr #[some R, none, none])
  | (``DFunLike.coe, #[_, _, _, _, fn, a]) =>
    match fn.getAppFn.constName? with
    | some ``SkewPolynomial.C => do
      return ([⟨a, mkNatLit 0, (0, 0)⟩], ← mkAppM ``C_congr #[a])
    | some ``SkewPolynomial.monomial => do
      -- `monomial {R} (n : ℕ) [Semiring R]`: the degree is the second argument
      let #[_, nExpr, _] := fn.getAppArgs
        | throwError "skew tactic: unsupported monomial in{indentExpr e}"
      unless (← inferType nExpr).isConstOf ``Nat do
        throwError "skew tactic: unexpected signature of `monomial` in{indentExpr e}"
      let (d, key) ← mkDeg nExpr
      return ([⟨a, d, key⟩], ← mkAppM ``monomial_congr #[nExpr, a])
    | some ``algebraMap => do
      -- `algebraMap (R' : Type) (A : Type) [CommSemiring R'] [Semiring A] [Algebra R' A]`:
      -- the coefficient is `algebraMap R' R a`, rebuilt from the scalar ring `R'`
      let #[R', _, _, _, _] := fn.getAppArgs
        | throwError "skew tactic: unsupported subterm{indentExpr e}"
      let c ← mkAppM ``DFunLike.coe
        #[← mkAppOptM ``algebraMap #[some R', some R, none, none, none], a]
      let p ← mkAppOptM ``algebraMap_congr
        #[some R, none, none, none, none, none, none, some a]
      return ([⟨c, mkNatLit 0, (0, 0)⟩], p)
    | _ => throwError "skew tactic: unsupported subterm{indentExpr e}"
  | _ => throwError "skew tactic: unsupported subterm{indentExpr e}"

/-! ### Fraction-aware comparison

When coefficients are of the form `a / b` or `a * b⁻¹`, we clear the division/inverse by
multiplication on both sides.

The `qf_*` kit functions in the following way:
1. Normalize through the rules of `skew_twist` (`skew_coeffs`).
2. Parse into a triple `(N, D, pf : c * D = N)`
3. Cross multiply the corresponding goal.

The fact that `D ≠ 0` is owed by the user.

```
`key : N₁ * D₂ = N₂ * D₁` — a deterministic, denominator-free shape fixed by the parser
rather than by a simp set.
```

Note: In our examples, the coefficient ring associated to the prime ideal `(f)` of `R[X]` will
contain fractions of the form `g / f ^ n`.
-/

/-- A coefficient expression in cleared form: `pf : e * denom = num`. -/
structure QF where
  /-- The numerator; opaque to this layer — polynomial normalization is the discharger's job. -/
  num : Expr
  /-- The cleared denominator (`1` when fraction-free). -/
  denom : Expr
  /-- The invariant proof `e * denom = num`. -/
  pf : Expr

/-- One `≠ 0` obligation: the interned atom's index, the proposition, the proof — a
metavariable when deferred to a trailing side conjunct — and the deferral flag. -/
structure NZEntry where
  /-- Index in the shared `AtomM` table. -/
  idx : Nat
  /-- The proposition `atom ≠ 0`. -/
  prop : Expr
  /-- Its proof, or the pending metavariable. -/
  proof : Expr
  /-- Whether the proof is pending as a side conjunct. -/
  deferred : Bool

/-- Does `e` syntactically contain a division or an inverse? -/
def containsDiv (e : Expr) : Bool :=
  (e.find? fun s => s.isAppOf ``HDiv.hDiv || s.isAppOf ``Inv.inv).isSome

/-- Nonzeroness for a divisor: intern it, search the local context for a defeq `≠ 0`
hypothesis, otherwise defer to a metavariable that the comparison assembly turns into a
trailing side conjunct — one obligation per atom, however often it occurs. -/
def nzFor (nzRef : IO.Ref (Array NZEntry)) (K b : Expr) : AtomM Expr := do
  let (_, i, rep) ← AtomM.containsThenAdd b
  if let some e := (← nzRef.get).find? (·.idx == i) then
    return e.proof
  let prop ← mkAppM ``Ne #[rep, ← mkLit K 0]
  let fromCtx ← (← getLCtx).findDeclM? fun d => do
    if d.isImplementationDetail then return none
    else if ← isDefEq d.type prop then return some d.toExpr
    else return none
  let (proof, deferred) ← match fromCtx with
    | some p => pure (← mkExpectedTypeHint p prop, false)
    | none => do pure (← mkFreshExprMVar prop, true)
  nzRef.modify (·.push ⟨i, prop, proof, deferred⟩)
  return proof

/-- Prove `D ≠ 0` for a denominator by structural recursion on the shapes: the literal `1`,
products, powers, and interned atoms.

This allows one to replaces all the `a ^ n, ..., a ^ m ≠ 0` by `a ≠ 0`. -/
partial def proveNZ (nzRef : IO.Ref (Array NZEntry)) (K : Expr) (D : Expr) : AtomM Expr := do
  let h ← go D
  mkExpectedTypeHint h (← mkAppM ``Ne #[D, ← mkLit K 0])
where
  /-- The structural recursion. -/
  go (D : Expr) : AtomM Expr := do
    match D.getAppFnArgs with
    | (``OfNat.ofNat, #[_, n, _]) =>
      if n.rawNatLit? == some 1 then
        mkAppOptM ``one_ne_zero #[some K, none, none, none]
      else nzFor nzRef K D
    | (``HMul.hMul, #[_, _, _, _, a, b]) => mkAppM ``mul_ne_zero #[← go a, ← go b]
    | (``HPow.hPow, #[_, _, _, _, a, n]) => mkAppM ``pow_ne_zero #[n, ← go a]
    | _ => nzFor nzRef K D

/-- Read `(num, denom)` off a `qf_*` proof's type `e * D = N`. -/
def mkQF (pf : Expr) : MetaM QF := do
  let some (_, lhs, num) := (← instantiateMVars (← inferType pf)).eq?
    | throwError "skew tactic: internal error (qf)"
  match lhs.getAppFnArgs with
  | (``HMul.hMul, #[_, _, _, _, _, denom]) => return ⟨num, denom, pf⟩
  | _ => throwError "skew tactic: internal error (qf)"

/-- Is `e` the literal `1`? Cleared-form triples with denominator `1` are fraction-free. -/
def isLitOne (e : Expr) : Bool :=
  match e.getAppFnArgs with
  | (``OfNat.ofNat, #[_, n, _]) => n.rawNatLit? == some 1
  | _ => false

/-- View a denominator as `base ^ exponent`, reading a bare base as exponent `1`. -/
def powOf (D : Expr) : Expr × Expr :=
  match D.getAppFnArgs with
  | (``HPow.hPow, #[_, _, _, _, b, n]) => (b, n)
  | _ => (D, mkNatLit 1)

/-- Canonical power expression: exponent `1` renders as the bare base. -/
def mkPowD (b : Expr) (n : Nat) : MetaM Expr :=
  if n == 1 then pure b else mkAppM ``HPow.hPow #[b, mkNatLit n]

/-- The literal value of a denominator-view exponent, if any. -/
def expLit? (n : Expr) : MetaM (Option Nat) := (Lean.Meta.evalNat n).run

/-- The invariant proof of `q` with a power-shaped denominator: bare bases are bridged to
`d ^ 1` so the `d ^ a`-patterned lemmas unify. -/
def powPf (q : QF) : MetaM Expr :=
  match q.denom.getAppFnArgs with
  | (``HPow.hPow, _) => return q.pf
  | _ => mkAppM ``qf_pow_one #[q.pf]

/-- Retype a cleared-form proof `pf : e * d ^ b = N` so the exponent reads syntactically as
`n` (which must be `ℕ`-reducibly equal to `b`).  Unification cannot invert `?a + ?c =?= 4`,
so the `d ^ (a + c)`-patterned lemmas need the bigger side's exponent spelled as a sum. -/
def pfExpAs (pf d n : Expr) : MetaM Expr := do
  let some (_, lhs, N) := (← instantiateMVars (← inferType pf)).eq?
    | throwError "skew tactic: internal error (qf exp)"
  match lhs.getAppFnArgs with
  | (``HMul.hMul, #[_, _, _, _, e, _]) =>
    mkExpectedTypeHint pf
      (← mkEq (← mkAppM ``HMul.hMul #[e, ← mkAppM ``HPow.hPow #[d, n]]) N)
  | _ => throwError "skew tactic: internal error (qf exp)"

/-- Merge two cleared triples additively (`sub := true` for subtraction), keeping the
denominator minimal: equal denominators are reused, same-base powers take the maximum,
fraction-free sides add nothing; only unrelated denominators cross-multiply. -/
def qfCombine (sub : Bool) (q₁ q₂ : QF) : AtomM QF := do
  if q₁.denom == q₂.denom then
    let q ← mkQF (← mkAppM (if sub then ``qf_sub_same else ``qf_add_same) #[q₁.pf, q₂.pf])
    return { q with denom := q₁.denom }
  if isLitOne q₁.denom then
    let q ← mkQF (← mkAppM (if sub then ``qf_sub_free_left else ``qf_add_free_left)
      #[q₁.num, q₂.pf])
    return { q with denom := q₂.denom }
  if isLitOne q₂.denom then
    let q ← mkQF (← mkAppM (if sub then ``qf_sub_free_right else ``qf_add_free_right)
      #[q₁.pf, q₂.num])
    return { q with denom := q₁.denom }
  let (d₁, n₁) := powOf q₁.denom
  let (d₂, n₂) := powOf q₂.denom
  if d₁ == d₂ then
    if let (some a₁, some a₂) := (← expLit? n₁, ← expLit? n₂) then
      if a₁ ≤ a₂ then
        let sum ← mkAppM ``HAdd.hAdd #[n₁, mkNatLit (a₂ - a₁)]
        let p₂ ← pfExpAs (← powPf q₂) d₁ sum
        let q ← mkQF (← mkAppM (if sub then ``qf_sub_pow_right else ``qf_add_pow_right)
          #[← powPf q₁, p₂])
        return { q with denom := q₂.denom }
      else
        let sum ← mkAppM ``HAdd.hAdd #[n₂, mkNatLit (a₁ - a₂)]
        let p₁ ← pfExpAs (← powPf q₁) d₁ sum
        let q ← mkQF (← mkAppM (if sub then ``qf_sub_pow_left else ``qf_add_pow_left)
          #[p₁, ← powPf q₂])
        return { q with denom := q₁.denom }
  mkQF (← mkAppM (if sub then ``qf_sub else ``qf_add) #[q₁.pf, q₂.pf])

/-- Parse a normalized coefficient expression into cleared form; fraction-free subtrees are
atoms, and denominators are kept minimal (see `qfCombine`). -/
partial def parseQF (nzRef : IO.Ref (Array NZEntry)) (K : Expr) (e : Expr) : AtomM QF := do
  if !containsDiv e then
    return ⟨e, ← mkLit K 1, ← mkAppM ``qf_atom #[e]⟩
  let e' ← whnfR e
  match e'.getAppFnArgs with
  | (``HAdd.hAdd, #[_, _, _, _, a, b]) =>
    qfCombine false (← parseQF nzRef K a) (← parseQF nzRef K b)
  | (``HSub.hSub, #[_, _, _, _, a, b]) =>
    qfCombine true (← parseQF nzRef K a) (← parseQF nzRef K b)
  | (``Neg.neg, #[_, _, a]) => do
    let q ← parseQF nzRef K a
    let q' ← mkQF (← mkAppM ``qf_neg #[q.pf])
    return { q' with denom := q.denom }
  | (``HMul.hMul, #[_, _, _, _, a, b]) => do
    let q₁ ← parseQF nzRef K a
    let q₂ ← parseQF nzRef K b
    if isLitOne q₂.denom then
      let q ← mkQF (← mkAppM ``qf_mul_free_right #[q₁.pf, q₂.num])
      return { q with denom := q₁.denom }
    if isLitOne q₁.denom then
      let q ← mkQF (← mkAppM ``qf_mul_free_left #[q₁.num, q₂.pf])
      return { q with denom := q₂.denom }
    let (d₁, n₁) := powOf q₁.denom
    let (d₂, n₂) := powOf q₂.denom
    if d₁ == d₂ then
      if let (some a₁, some a₂) := (← expLit? n₁, ← expLit? n₂) then
        let q ← mkQF (← mkAppM ``qf_mul_pow #[← powPf q₁, ← powPf q₂])
        return { q with denom := ← mkPowD d₁ (a₁ + a₂) }
    mkQF (← mkAppM ``qf_mul #[q₁.pf, q₂.pf])
  | (``HPow.hPow, #[_, _, _, _, a, n]) => do
    let q ← parseQF nzRef K a
    let (d, aE) := powOf q.denom
    if let some aLit := ← expLit? aE then
      if aLit ≥ 2 then
        let q' ← mkQF (← mkAppM ``qf_pow_pow #[q.pf, n])
        if let some nLit := ← expLit? n then
          return { q' with denom := ← mkPowD d (aLit * nLit) }
        return q'
    mkQF (← mkAppM ``qf_pow #[q.pf, n])
  | (``HDiv.hDiv, #[_, _, _, _, a, b]) => do
    let qa ← parseQF nzRef K a
    let qb ← parseQF nzRef K b
    if isLitOne qb.denom then
      let hb ← proveNZ nzRef K b
      if isLitOne qa.denom then
        let q ← mkQF (← mkAppM ``qf_div_atoms #[qa.num, hb])
        return { q with denom := b }
      let (d, aE) := powOf qa.denom
      if d == b then
        if let some aLit := ← expLit? aE then
          let q ← mkQF (← mkAppM ``qf_div_pow #[← powPf qa, hb])
          return { q with denom := ← mkPowD d (aLit + 1) }
      mkQF (← mkAppM ``qf_div_free #[qa.pf, hb])
    else
      let hb ← proveNZ nzRef K b
      mkQF (← mkAppM ``qf_div #[qa.pf, qb.pf, hb])
  | (``Inv.inv, #[_, _, b]) => do
    let qb ← parseQF nzRef K b
    let hb ← proveNZ nzRef K b
    mkQF (← mkAppM ``qf_inv #[qb.pf, hb])
  | _ => return ⟨e, ← mkLit K 1, ← mkAppM ``qf_atom #[e]⟩

/-- Normalize a coefficient expression through the elaborated `skew_twist` context, so
twists are unfolded to powers before fraction parsing. -/
def normalizeCoeff (ctx : Simp.Context) (sp : Simp.SimprocsArray) (e : Expr) :
    MetaM Simp.Result :=
  (·.1) <$> Simp.main e ctx (methods := Simp.mkDefaultMethodsCore sp)

/-- One comparison step between the two sorted normal forms. -/
inductive CmpStep where
  /-- Entries at the same degree: emit `c₁ = c₂`. -/
  | pair (c₁ c₂ d : Expr)
  /-- Entries at the same degree with fractional coefficients: emit the cleared `key`,
  glued back through the normalization proofs by the cancellation lemma `glue` applied to
  `preArgs` and the key's proof. -/
  | pairQF (d : Expr) (n₁ n₂ : Simp.Result) (glue : Name) (preArgs : Array Expr)
      (keyProp : Expr)
  /-- Left-only entry at a literal degree: emit `c = 0`. -/
  | left (c d : Expr)
  /-- Left-only entry with a fractional coefficient: emit the cleared `N = 0`. -/
  | leftQF (d : Expr) (n : Simp.Result) (q : QF) (hD : Expr) (keyProp : Expr)
  /-- Right-only entry at a literal degree: emit `c = 0`. -/
  | right (c d : Expr)
  /-- Right-only entry with a fractional coefficient: emit the cleared `N = 0`. -/
  | rightQF (d : Expr) (n : Simp.Result) (q : QF) (hD : Expr) (keyProp : Expr)

/-- Refine raw comparison steps: entries whose coefficients involve divisions are normalized,
parsed into cleared form, and turned into cross-multiplied (resp. cleared-numerator) keys
with their `≠ 0` obligations. -/
def refineSteps (nzRef : IO.Ref (Array NZEntry)) (K : Expr) (ctx : Simp.Context)
    (sp : Simp.SimprocsArray) : List CmpStep → AtomM (List CmpStep)
  | [] => return []
  | .pair c₁ c₂ d :: t => do
    let rest ← refineSteps nzRef K ctx sp t
    if containsDiv c₁ || containsDiv c₂ then
      let n₁ ← normalizeCoeff ctx sp c₁
      let n₂ ← normalizeCoeff ctx sp c₂
      if containsDiv n₁.expr || containsDiv n₂.expr then
        let q₁ ← parseQF nzRef K n₁.expr
        let q₂ ← parseQF nzRef K n₂.expr
        -- minimal cancellation: shared denominators cancel outright, same-base powers
        -- cross-multiply only the gap, and only unrelated denominators cross-multiply fully
        if q₁.denom == q₂.denom then
          let hD ← proveNZ nzRef K q₁.denom
          let key ← mkEq q₁.num q₂.num
          return .pairQF d n₁ n₂ ``qf_cancel_same #[q₁.pf, q₂.pf, hD] key :: rest
        let (d₁, e₁) := powOf q₁.denom
        let (d₂, e₂) := powOf q₂.denom
        if d₁ == d₂ then
          if let (some a₁, some a₂) := (← expLit? e₁, ← expLit? e₂) then
            let hd ← proveNZ nzRef K d₁
            -- the key's gap factor must be pow-shaped even for gap `1`, to match the
            -- lemma's `d ^ ?c` slot (`d ^ 1` and `d` are not defeq in a field)
            if a₁ ≤ a₂ then
              let p₁ ← powPf q₁
              let sum ← mkAppM ``HAdd.hAdd #[e₁, mkNatLit (a₂ - a₁)]
              let p₂ ← pfExpAs (← powPf q₂) d₁ sum
              let gap ← mkAppM ``HPow.hPow #[d₁, mkNatLit (a₂ - a₁)]
              let key ← mkEq (← mkAppM ``HMul.hMul #[q₁.num, gap]) q₂.num
              return .pairQF d n₁ n₂ ``qf_cancel_pow_right #[p₁, p₂, hd] key :: rest
            else
              let sum ← mkAppM ``HAdd.hAdd #[e₂, mkNatLit (a₁ - a₂)]
              let p₁ ← pfExpAs (← powPf q₁) d₁ sum
              let p₂ ← powPf q₂
              let gap ← mkAppM ``HPow.hPow #[d₁, mkNatLit (a₁ - a₂)]
              let key ← mkEq q₁.num (← mkAppM ``HMul.hMul #[q₂.num, gap])
              return .pairQF d n₁ n₂ ``qf_cancel_pow_left #[p₁, p₂, hd] key :: rest
        let hD₁ ← proveNZ nzRef K q₁.denom
        let hD₂ ← proveNZ nzRef K q₂.denom
        let key ← mkEq (← mkAppM ``HMul.hMul #[q₁.num, q₂.denom])
          (← mkAppM ``HMul.hMul #[q₂.num, q₁.denom])
        return .pairQF d n₁ n₂ ``qf_cancel #[q₁.pf, q₂.pf, hD₁, hD₂] key :: rest
      else
        return .pair c₁ c₂ d :: rest
    else
      return .pair c₁ c₂ d :: rest
  | .left c d :: t => do
    let rest ← refineSteps nzRef K ctx sp t
    match ← refineZero c with
    | some (n, q, hD, key) => return .leftQF d n q hD key :: rest
    | none => return .left c d :: rest
  | .right c d :: t => do
    let rest ← refineSteps nzRef K ctx sp t
    match ← refineZero c with
    | some (n, q, hD, key) => return .rightQF d n q hD key :: rest
    | none => return .right c d :: rest
  | s :: t => return s :: (← refineSteps nzRef K ctx sp t)
where
  /-- Clear a zero-side coefficient when it involves divisions. -/
  refineZero (c : Expr) : AtomM (Option (Simp.Result × QF × Expr × Expr)) := do
    if !containsDiv c then return none
    let n ← normalizeCoeff ctx sp c
    if !containsDiv n.expr then return none
    let q ← parseQF nzRef K n.expr
    let hD ← proveNZ nzRef K q.denom
    let key ← mkEq q.num (← mkLit K 0)
    return some (n, q, hD, key)

/-- Walk the two sorted normal forms, collecting comparison steps. An entry unmatched on the
other side produces a `c = 0` goal (zero-padding) — for a symbolic degree this is provable
exactly when the coefficient vanishes, so misaligned degree structures surface as unprovable
coefficient goals. -/
partial def cmpSteps : List DEntry → List DEntry → List CmpStep
  | [], [] => []
  | e :: t, [] => .left e.coeff e.deg :: cmpSteps t []
  | [], e :: t => .right e.coeff e.deg :: cmpSteps [] t
  | e₁ :: t₁, e₂ :: t₂ =>
    if e₁.key == e₂.key then
      .pair e₁.coeff e₂.coeff e₁.deg :: cmpSteps t₁ t₂
    else if keyLt e₁.key e₂.key then
      .left e₁.coeff e₁.deg :: cmpSteps t₁ (e₂ :: t₂)
    else
      .right e₂.coeff e₂.deg :: cmpSteps (e₁ :: t₁) t₂

/-- The proposition of one comparison step. -/
def stepProp (R : Expr) : CmpStep → MetaM Expr
  | .pair c₁ c₂ _ => mkEq c₁ c₂
  | .pairQF _ _ _ _ _ key => return key
  | .leftQF _ _ _ _ key | .rightQF _ _ _ _ key => return key
  | .left c _ | .right c _ => do mkEq c (← mkLit R 0)

/-! #### Case names for the emitted coefficient goals

Cosmetic tags `deg_0`, `deg_1`, `deg_n` … instead of e.g. `right.right.left` for goals. -/

/-- The degree expression a comparison step talks about. -/
def CmpStep.deg : CmpStep → Expr
  | .pair _ _ d | .pairQF d .. | .left _ d | .leftQF d .. | .right _ d | .rightQF d .. => d

/-- Characters kept verbatim when sanitizing a pretty-printed expression into a goal tag —
all valid inside Lean identifiers: ASCII alphanumerics, `_`, `'`, subscript digits, and
Greek letters. -/
def isTagChar (c : Char) : Bool :=
  c.isAlphanum || c == '_' || c == '\'' ||
    (0x2080 ≤ c.val && c.val ≤ 0x2089) ||
    (0x391 ≤ c.val && c.val ≤ 0x3A9) || (0x3B1 ≤ c.val && c.val ≤ 0x3C9)

/-- Operator characters spelled out as words in goal tags, so `n + 2` reads `n_add_2`. -/
def opWord : Char → Option String
  | '+' => some "add"
  | '-' => some "sub"
  | '*' => some "mul"
  | '/' => some "div"
  | '^' => some "pow"
  | _ => none

/-- Sanitize a pretty-printed expression into an identifier fragment: operators become
words, every other non-identifier character becomes `_`, runs of `_` collapse, and the ends
are trimmed. Returns `""` when nothing survives — callers fall back to a positional name. -/
def sanitizeFragment (s : String) : String :=
  let raw := s.foldl (init := "") fun acc c =>
    if isTagChar c then acc.push c
    else match opWord c with
      | some w => acc ++ "_" ++ w ++ "_"
      | none => acc.push '_'
  String.intercalate "_" ((raw.splitOn "_").filter (· ≠ ""))

/-- Pretty-print `e` into a tag fragment; never fails (naming is cosmetic). -/
def ppFragment (e : Expr) : MetaM String := do
  try return sanitizeFragment (toString (← ppExpr e))
  catch _ => return ""

/-- The tag fragment of a degree expression: literal degrees render as their value,
symbolic degrees through `ppFragment`. -/
def degFragment (d : Expr) : MetaM String := do
  let v? ← try (Lean.Meta.evalNat d).run catch _ => pure none
  match v? with
  | some v => return toString v
  | none => ppFragment d

/-- Case names for the emitted conjuncts, in conjunct order: the coefficient identity at
degree `d` is named `deg_<d>` (literal degree) or `deg_<sanitized d>` (symbolic degree,
with positional fallback `deg_sym<i>` when sanitization yields nothing); the trailing
deferred nonzeroness obligations are named `ne_zero_<sanitized atom>` (positional fallback
`ne_zero_<i>`). Duplicates get numeric suffixes (`…_2`, `…_3`, …), so tags stay
unambiguous. -/
def conjNames (steps : List CmpStep) (nz : List NZEntry) : MetaM (Array Name) := do
  let mut bases : Array String := #[]
  for s in steps do
    let frag ← degFragment s.deg
    bases := bases.push (if frag.isEmpty then s!"deg_sym{bases.size}" else s!"deg_{frag}")
  let mut i := 0
  for e in nz do
    let atom? := if e.prop.isAppOfArity ``Ne 3 then some e.prop.appFn!.appArg! else none
    let frag ← match atom? with
      | some a => ppFragment a
      | none => pure ""
    bases := bases.push (if frag.isEmpty then s!"ne_zero_{i}" else s!"ne_zero_{frag}")
    i := i + 1
  let mut used : Array String := #[]
  let mut out : Array Name := #[]
  for b in bases do
    let mut name := b
    if used.contains name then
      let mut k := 2
      while used.contains s!"{b}_{k}" do
        k := k + 1
      name := s!"{b}_{k}"
    used := used.push name
    out := out.push (.mkSimple name)
  return out

/-- Right-nested conjunction of a nonempty list of propositions. -/
def mkConj : List Expr → MetaM Expr
  | [] => return mkConst ``True
  | [p] => return p
  | p :: ps => do mkAppM ``And #[p, ← mkConj ps]

/-- Accessor proofs for the `n` conjuncts of a right-nested conjunction proof `h`. -/
def conjAccessors (h : Expr) : Nat → MetaM (List Expr)
  | 0 => return []
  | 1 => return [h]
  | n + 2 => do
    return (← mkAppM ``And.left #[h])
      :: (← conjAccessors (← mkAppM ``And.right #[h]) (n + 1))

/-- Assemble the proof of `evalD l₁ = evalD l₂` from the comparison steps and one accessor
proof per step. -/
partial def buildCmp (R : Expr) : List CmpStep → List Expr → MetaM Expr
  | [], _ => do mkAppM ``Eq.refl #[← mkEvalD R []]
  | .pair _ _ d :: t, h :: hs => do mkAppM ``eq_cons_cons #[d, h, ← buildCmp R t hs]
  | .pairQF d n₁ n₂ glue preArgs _ :: t, h :: hs => do
    let cancel ← mkAppM glue (preArgs.push h)
    let eqc ← mkAppM ``Eq.trans #[← n₁.getProof,
      ← mkAppM ``Eq.trans #[cancel, ← mkAppM ``Eq.symm #[← n₂.getProof]]]
    mkAppM ``eq_cons_cons #[d, eqc, ← buildCmp R t hs]
  | .leftQF d n q hD _ :: t, h :: hs => do
    let z ← mkAppM ``qf_eq_zero #[q.pf, hD, h]
    let eqz ← mkAppM ``Eq.trans #[← n.getProof, z]
    mkAppM ``eq_cons_zero #[d, eqz, ← buildCmp R t hs]
  | .rightQF d n q hD _ :: t, h :: hs => do
    let z ← mkAppM ``qf_eq_zero #[q.pf, hD, h]
    let eqz ← mkAppM ``Eq.trans #[← n.getProof, z]
    mkAppM ``eq_zero_cons #[d, eqz, ← buildCmp R t hs]
  | .left _ d :: t, h :: hs => do mkAppM ``eq_cons_zero #[d, h, ← buildCmp R t hs]
  | .right _ d :: t, h :: hs => do mkAppM ``eq_zero_cons #[d, h, ← buildCmp R t hs]
  | _, [] => throwError "skew tactic: internal error"

/-- The coefficient-level twist `⇑φ` of the goal's coefficient ring, as a function
expression. -/
def mkTwist (R : Expr) : MetaM Expr := do
  mkAppM ``DFunLike.coe #[← mkAppOptM ``SkewPolynomial.φ #[some R, none, none]]

/-- The `simp only` call normalizing the emitted coefficient identities: the `skew_twist` set
(hom-distribution to atoms first, per-instance unfolding last), unit cleanup, and `ℕ`
arithmetic. -/
def coeffSimpStx : TacticM (TSyntax `tactic) :=
  `(tactic| simp only [skew_twist, one_mul, mul_one, one_pow, add_zero, zero_add, zero_mul,
    mul_zero, and_true, true_and, Nat.reducePow, Nat.reduceAdd, Nat.reduceMul])

/-- Collect the ring-valued definitions occurring in a goal — plain `def`s whose type is the
coefficient ring `R`, excluding instances, projections, matchers and `abbrev`s — as the
unfolding candidates for the discharge ladder's second and third rungs.

Definitions of any other type are left alone: a constant that reaches the goal only through
its *type* (a bundled place `p` behind `coeffRing k p.valuation`, say, or a natural number
behind `ZMod n`) would be unfolded inside types and instances, which changes the ring the
goal is stated in and makes every ambient relation inapplicable. -/
def collectUnfoldable (R : Expr) (e : Expr) : MetaM (Array Name) := do
  let env ← getEnv
  let mut out := #[]
  for c in e.getUsedConstants do
    if out.contains c then continue
    let some (.defnInfo di) := env.find? c | continue
    if di.type.isForall || di.type.isSort then continue
    if (env.getProjectionFnInfo? c).isSome then continue
    if ← Lean.Meta.isInstance c then continue
    if ← Lean.Meta.isMatcher c then continue
    if (← getReducibilityStatus c) matches .reducible then continue
    let inR ← withNewMCtxDepth do
      withReducible <| isDefEq (← inferType (← mkConstWithFreshMVarLevels c)) R
    unless inR do continue
    out := out.push c
  return out

/-- A fresh goal for the right-nested conjunction of `props`, with the accessor proofs of its
conjuncts. -/
def mkConjGoal (props : List Expr) (kind := MetavarKind.natural) :
    MetaM (Expr × List Expr) := do
  let G ← mkFreshExprMVar (← mkConj props) kind
  return (G, ← conjAccessors G props.length)

/-- Parse both sides of the goal (an equality, `Commute` or `SemiconjBy`), compare the
degree-tagged normal forms, and replace the goal by the conjunction of the coefficient
identities — or close it outright when there are none. Returns the case names of the
conjuncts in order (`deg_…` for the coefficient identities, then `ne_zero_…` for the
trailing deferred nonzeroness obligations), for `splitAndTag`, and the coefficient ring. -/
def reduceToConj : TacticM (Array Name × Expr) := do
  let g ← getMainGoal
  g.withContext do
    let tgt ← whnf (← instantiateMVars (← g.getType))
    let some (_, lhs, rhs) := tgt.eq?
      | throwError
          "skew tactic: the goal must be an equality (or `Commute`) of skew polynomials"
    let R ← coeffRingOf lhs
    let f ← mkTwist R
    let cRes ← mkSimpContext (← coeffSimpStx) (eraseLocal := false)
    let nzRef ← IO.mkRef (#[] : Array NZEntry)
    let (total, goals, names) ← AtomM.run .reducible do
      let (l₁, p₁) ← parseD R f lhs
      let (l₂, p₂) ← parseD R f rhs
      let steps ← refineSteps nzRef R cRes.ctx cRes.simprocs (cmpSteps l₁ l₂)
      let stepProps ← steps.mapM (stepProp R ·)
      let nzPending := (← nzRef.get).filter (·.deferred)
      let names ← conjNames steps nzPending.toList
      let props := stepProps ++ (nzPending.map (·.prop)).toList
      let (accs, goals) ← match props with
        | [] => pure (([] : List Expr), ([] : List MVarId))
        | _ => do
          let (G, accs) ← mkConjGoal props
          pure (accs, [G.mvarId!])
      for e in nzPending, a in accs.drop stepProps.length do
        e.proof.mvarId!.assign a
      let cmp ← buildCmp R steps (accs.take stepProps.length)
      let total ← mkAppM ``Eq.trans
        #[p₁, ← mkAppM ``Eq.trans #[cmp, ← mkAppM ``Eq.symm #[p₂]]]
      return (total, goals, names)
    g.assign total
    replaceMainGoal goals
    return (names, R)

/-- All identifier nodes in a syntax tree. -/
partial def identNodes (s : Syntax) : Array Syntax :=
  match s with
  | .ident .. => #[s]
  | .node _ _ args => args.foldl (fun a t => a ++ identNodes t) #[]
  | _ => #[]

/-- Run `t` unless all goals are already closed. -/
def runIfGoals (t : TacticM Unit) : TacticM Unit := do
  unless (← getGoals).isEmpty do t

/-- The `simp only` call rendering `evalD` normal forms as monomial sums: unfold the
evaluator, normalize coefficients through `skew_twist`, drop zero terms, bare coefficient-one
monomials, and left-associate. -/
def nfCleanupStx : TacticM (TSyntax `tactic) :=
  `(tactic| simp only [SkewNF.evalD, skew_twist, SkewPolynomial.C_0, SkewPolynomial.C_1,
    pow_zero, pow_one, zero_mul, one_mul, mul_one, zero_add, add_zero, ← add_assoc,
    Nat.reducePow, Nat.reduceAdd, Nat.reduceMul])

/-- Split the conjunction emitted by `reduceToConj` into one goal per conjunct and name
each goal after the degree it compares: `repeat' apply And.intro`, then `MVarId.setTag` in
conjunct order (the goal order of the cascade). Tags are cosmetic, so a count mismatch
skips tagging rather than failing. -/
def splitAndTag (names : Array Name) : TacticM Unit := do
  evalTactic (← `(tactic| repeat' apply And.intro))
  let gs ← getGoals
  if gs.length == names.size then
    for g in gs, n in names do
      g.setTag n

/-- Run the coefficient-normalization simp (`coeffSimpStx`) on every goal separately — the
conjunction is already split, so one elaborated simp context serves all goals, the `deg_…`
tags survive (`simpTarget` preserves them), and goals whose identity normalizes away are
closed. Simp failures on a goal (e.g. no progress) keep that goal unchanged. -/
def coeffSimpAll : TacticM Unit := do
  let cRes ← mkSimpContext (← coeffSimpStx) (eraseLocal := false)
  let mut out : Array MVarId := #[]
  for g in (← getGoals) do
    let g'? ← try
        g.withContext do (·.1) <$> simpTarget g cRes.ctx cRes.simprocs
      catch _ => pure (some g)
    if let some g' := g'? then
      out := out.push g'
  setGoals out.toList

/-- `skew_coeffs` reduces an equality of skew polynomials to one goal per coefficient,
left to be discharged by the user. See also `skew_poly_nf` and `skew_poly`. -/
elab "skew_coeffs" : tactic => do
  let (names, _) ← reduceToConj
  runIfGoals <| splitAndTag names
  runIfGoals coeffSimpAll

/-! #### The `skew_poly` discharge ladder

See the design notes in the module docstring for the measurements behind the shape. -/

/-- Discharge the goals `gs` in one batch: regroup their statements into a right-nested
conjunction, run `tac` on it, and on success assign each goal through the conjunction's
accessors. Returns whether the batch closed; on failure the goals are untouched. The goal
list is emptied on success and restored otherwise. -/
def dischargeBatched (gs : List MVarId) (tac : TSyntax `tactic) : TacticM Bool := do
  let g₀ :: _ := gs | return true
  let props ← gs.mapM fun g => do instantiateMVars (← g.getType)
  let (G, accs) ← g₀.withContext do mkConjGoal props .syntheticOpaque
  setGoals [G.mvarId!]
  let ok ← try
      evalTactic tac
      pure (← getGoals).isEmpty
    catch _ => pure false
  if ok then
    for g in gs, a in accs do
      g.assign a
    setGoals []
  else
    setGoals gs
  return ok

/-- Constants mentioned by the statements of the relations passed to `skew_poly`: a goal
deserves an atom-level attempt only when every foldable definition it contains appears here. -/
def coveredConstants (rels : Array (TSyntax ``Lean.Parser.Tactic.grindParam)) :
    TacticM NameSet := do
  let mut s : NameSet := {}
  for r in rels do
    for idStx in identNodes r.raw do
      let n? ← try pure (some (← realizeGlobalConstNoOverload idStx)) catch _ => pure none
      if let some n := n? then
        if let some ci := (← getEnv).find? n then
          s := ci.type.getUsedConstants.foldl (·.insert ·) s
  return s

/-- The default (`grind`) discharger of a `skew_poly` call. -/
structure Discharger where
  /-- The coefficient ring of the goal, delimiting the unfolding candidates
  (`collectUnfoldable`). -/
  R : Expr
  /-- The full `grind` call, with configuration and relations. -/
  tac : TSyntax `tactic
  /-- The `grind only [rels]` call, when relations were given: the relations are what close
  atom-level goals, so the ambient lemma library only widens the search of an attempt that is
  cheap exactly when it is decisive. -/
  tacOnly? : Option (TSyntax `tactic)
  /-- Constants the relations talk about (`coveredConstants`). -/
  covered : NameSet

/-- Build the discharger from the `skew_poly` syntax. -/
def Discharger.ofSyntax (R : Expr) (cfg : TSyntax ``Lean.Parser.Tactic.optConfig)
    (rels : Option (Syntax.TSepArray `Lean.Parser.Tactic.grindParam ",")) :
    TacticM Discharger := do
  match rels with
  | some rs => return {
      R
      tac := ← `(tactic| grind $cfg:optConfig [$rs,*])
      tacOnly? := some (← `(tactic| grind $cfg:optConfig only [$rs,*]))
      covered := ← coveredConstants rs.getElems }
  | none => return {
      R, tac := ← `(tactic| grind $cfg:optConfig), tacOnly? := none, covered := {} }

/-- The atom-level attempt: `grind only [rels]` when relations were given, else the full call. -/
def Discharger.atomTac (d : Discharger) : TSyntax `tactic := d.tacOnly?.getD d.tac

/-- The escalating attempt: `first | grind only [rels] | grind [rels]`. -/
def Discharger.escTac (d : Discharger) : TacticM (TSyntax `tactic) :=
  match d.tacOnly? with
  | some tOnly => `(tactic| first | $tOnly:tactic | $(d.tac):tactic)
  | none => pure d.tac

/-- Rung A: one batched `grind` over all goals as written, taken only when no goal still
contains a foldable ring-valued definition — such keys need the unfolding of rung B, and
the batched attempt would only pay `grind`'s setup to fail. -/
def Discharger.batchAsWritten (d : Discharger) : TacticM Unit := do
  let gs ← getGoals
  let foldable ← gs.anyM fun g => do
    return !(← collectUnfoldable d.R (← instantiateMVars (← g.getType))).isEmpty
  unless foldable do
    discard <| dischargeBatched gs (← d.escTac)

/-- Rung B: classify each goal by the value definitions its key still mentions. Goals with
uncovered definitions are simp-unfolded on a fresh copy — the originals survive for rung C —
and the rewritten copies regroup, together with the covered goals (folded), into one batched
`grind`. On success the originals are assigned through their copies; returns whether that
happened. -/
def Discharger.batchUnfolded (d : Discharger) : TacticM Bool := do
  let gs ← getGoals
  let mut items : Array (MVarId × Option (Expr × Array Name)) := #[]
  let mut nUncov := 0
  for g in gs do
    let names ← collectUnfoldable d.R (← instantiateMVars (← g.getType))
    if names.isEmpty || names.all d.covered.contains then
      items := items.push (g, none)
    else
      let copy ← g.withContext do
        mkFreshExprMVar (← instantiateMVars (← g.getType)) .syntheticOpaque
      items := items.push (g, some (copy, names))
      nUncov := nUncov + 1
  unless nUncov ≥ 1 && items.size ≥ 2 do
    return false
  let mut pending : Array MVarId := #[]
  for (g, info) in items do
    match info with
    | some (copy, names) =>
      let ids := names.map mkIdent
      setGoals [copy.mvarId!]
      evalTactic (← `(tactic| try simp only [$[$ids:ident],*]))
      pending := pending ++ (← getGoals).toArray
    | none => pending := pending.push g
  let proved ← dischargeBatched pending.toList d.tac
  if proved then
    for (g, info) in items do
      if let some (copy, _) := info then g.assign copy
    setGoals []
  else
    setGoals gs
  return proved

/-- The `skew_poly` failure message for the goal `g`, whose key still mentions the value
definitions `names`. -/
def throwDischargeError (g : MVarId) (caseNames : Array Name) (names : Array Name) :
    TacticM Unit := do
  let tag ← g.getTag
  let what : MessageData := if caseNames.contains tag then m!"the `{tag}`" else m!"this"
  -- render the names as a plain one-line string, namespaces stripped: the structured
  -- `Array Name` interpolation wraps at line width and prints fully-qualified constants
  let namesStr := "[" ++ String.intercalate ", "
    (names.toList.map fun n => toString (n.updatePrefix .anonymous)) ++ "]"
  throwError
    "skew_poly: `grind` could not discharge {what} coefficient identity — neither \
     as written nor after unfolding {namesStr}:{indentExpr (← g.getType)}\n\
     Run `skew_coeffs` to inspect all coefficient goals, pass missing relations \
     (`skew_poly [rel₁, …]`), raise the solver budget \
     (`skew_poly (ringSteps := …)`), or plug in a custom discharger \
     (`skew_poly (disch := tac)`).\n\
     An unprovable `c = 0` goal can also mean the degree structures of the two \
     sides do not align (an unmatched `X ^ n` term)."

/-- Rung C: each goal on its own — `first` at the atom level when its definitions are all
covered, then after unfolding them. A goal that resists raises the `skew_poly` error. -/
def Discharger.perGoal (d : Discharger) (caseNames : Array Name) : TacticM Unit := do
  let escTac ← d.escTac
  for g in (← getGoals) do
    setGoals [g]
    let names ← collectUnfoldable d.R (← instantiateMVars (← g.getType))
    let ladder ← if names.isEmpty then pure escTac
    else do
      let ids := names.map mkIdent
      if names.all d.covered.contains then
        `(tactic| first
          | $(d.atomTac):tactic
          | ((try simp only [$[$ids:ident],*]); $(d.tac):tactic))
      else
        `(tactic| ((try simp only [$[$ids:ident],*]); $(d.tac):tactic))
    try evalTactic ladder
    catch _ => throwDischargeError g caseNames names
  setGoals []

/-- `skew_poly` tackles equalities of skew polynomials. After normalizing each side of an equality,
coefficients of same power monomials are matched and discharged to grind (by default).

The supported grammar is `+`, `-`, `*`, `^`, `•`, `C`, `monomial`, `algebraMap`, `X`.

* `skew_poly [rel₁, …]` passes facts to `grind`. Relations on the coefficient ring,
  e.g. `a ^ 2 + 1 = 0` should be passed here.
* `skew_poly (ringSteps := n) …` forwards configuration to `grind`, e.g. to raise the ring
  solver's budget on large goals.
* We discharge the equalities of coefficients in two passses.
  1. A first, lazy (minimal unfold / rewrite), grind call.
  2. A second, more aggressive (using given identities e.g. `a ^ 2 + 1 = 0`), grind call.
* `skew_poly (disch := tac) …` replaces `grind` by `tac`, ran on each coefficient goal
  separately.
  Note: the `[rel…]` bracket applies only to the default `grind` discharger.

See also `skew_coeffs` (stop at one goal per coefficient, for any discharger) and
`skew_poly_nf` (normalize only). -/
syntax (name := skewPoly) "skew_poly" Lean.Parser.Tactic.optConfig
  (" (" &"disch" " := " Lean.Parser.Tactic.tacticSeq ")")?
  (" [" Lean.Parser.Tactic.grindParam,* "]")? : tactic

elab_rules : tactic
  | `(tactic| skew_poly $cfg:optConfig $[(disch := $dtac)]? $[[$rels,*]]?) => do
    let (caseNames, R) ← reduceToConj
    runIfGoals <| splitAndTag caseNames
    runIfGoals coeffSimpAll
    match dtac with
    | some t => runIfGoals <| evalTactic (← `(tactic| all_goals ($t)))
    | none =>
      let d ← Discharger.ofSyntax R cfg rels
      runIfGoals d.batchAsWritten
      runIfGoals do
        unless ← d.batchUnfolded do
          d.perGoal caseNames

/-- Parse both sides of the goal and replace it by the equality of the `evalD` normal
forms. -/
def nfGoal : TacticM Unit := do
  let g ← getMainGoal
  g.withContext do
    let tgt ← whnf (← instantiateMVars (← g.getType))
    let some (_, lhs, rhs) := tgt.eq?
      | throwError
          "skew tactic: the goal must be an equality (or `Commute`) of skew polynomials"
    let R ← coeffRingOf lhs
    let f ← mkTwist R
    let (e₁, e₂, p₁, p₂) ← AtomM.run .reducible do
      let (l₁, p₁) ← parseD R f lhs
      let (l₂, p₂) ← parseD R f rhs
      return (← mkEvalD R l₁, ← mkEvalD R l₂, p₁, p₂)
    let g' ← mkFreshExprMVar (← mkEq e₁ e₂)
    g.assign (← mkAppM ``Eq.trans #[p₁, ← mkAppM ``Eq.trans #[g', ← mkAppM ``Eq.symm #[p₂]]])
    replaceMainGoal [g'.mvarId!]

/-- Normalize one skew-polynomial expression to its monomial form as a `Simp.Result`, given
the elaborated rendering simp context. Fails on expressions that are not skew polynomials or
fall outside the parse grammar, so the recursive location driver skips them and descends into
subterms. -/
def nfExpr (clctx : Simp.Context) (clsp : Simp.SimprocsArray) (e : Expr) :
    AtomM Simp.Result := do
  let ty ← whnf (← inferType e)
  match ty.getAppFnArgs with
  | (``SkewMonoidAlgebra, _) | (``SkewPolynomial, _) => pure ()
  | _ => failure
  let R ← coeffRingOf e
  let f ← mkTwist R
  let (l, p) ← parseD R f e
  let r₁ : Simp.Result := { expr := ← mkEvalD R l, proof? := p }
  r₁.mkEqTrans (← Simp.main r₁.expr clctx (methods := Simp.mkDefaultMethodsCore clsp)).1

/-- `skew_poly_nf` normalizes skew polynomials to the form:
`C c₀ + C c₁ * X + ⋯ + C cₙ * X ^ dₙ`.

`skew_poly_nf at h`, `at h ⊢`, `at *` rewrite every skew-polynomial subterm in
place at the given locations.

See also `skew_coeffs` and `skew_poly`. -/
elab "skew_poly_nf" loc:(Lean.Parser.Tactic.location)? : tactic => do
  match loc with
  | none =>
    nfGoal
    runIfGoals do
      let stx ← nfCleanupStx
      evalTactic (← `(tactic| try $stx:tactic))
  | some l => do
    let clRes ← mkSimpContext (← nfCleanupStx) (eraseLocal := false)
    let s ← IO.mkRef {}
    let m := Mathlib.Tactic.AtomM.recurse s {} (wellBehavedDischarge := true)
      (nfExpr clRes.ctx clRes.simprocs) (fun r => pure r)
    Mathlib.Tactic.transformAtLocation (m ·) "skew_poly_nf" (expandLocation l)

end SkewNF
