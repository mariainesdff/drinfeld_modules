# Alternative definitions of the coefficient ring of a Drinfeld module

This is an archive branch with the purpose of recording alternative definitions of the coefficient ring of a
Drinfeld module.

The place-based definition (1) is the one found on master. Variants (2), (3) and (4) were carried
far enough to reproduce the `Defs`/`Basic` layer and then abandoned; they compile, but 
were never cleaned up. Their purpose here is to demonstrate feasability.

These definitions can be inspected in `DrinfeldModules/CoeffRing`. Each variant consists of a
`Defs.lean`/`Basic.lean` pair developing the corresponding definition.

1. `CoeffRing/(Defs - Basic).lean`: The definition found on master.
   It is built by quantifying over places.
   ```lean
   def coeffRing (v : Valuation F Γ) : Subalgebra k F where
     carrier := {x : F | ∀ (Q : Place k F) (_ : ¬ Q.valuation.IsEquiv v), x ∈ Q.toValuationSubring}
     ...
   ```
2. `CoeffRing/ValuationSubring/(Defs - Basic).lean`: Similar in form to the definition
   in terms of places but in an unbundled form.
   It is built by quantifying over valuation subrings with the appropriate place hypotheses.
   ```lean
   def coeffRing (R : ValuationSubring F) : Subalgebra k F where
     carrier := {x : F | ∀ (S : ValuationSubring F) [IsTrivialOn k S.valuation]
       [IsDiscreteValuationRing S] (_ : S ≠ R), x ∈ S}
     ...
   ```
3. `CoeffRing/ValuativeRel/(Defs - Basic).lean`:
   It is built by quantifying over valuative relations with the appropriate place hypotheses.
   ```lean
   def coeffRing (v : Valuation F Γ) : Subalgebra k F where
     carrier := {x : F | ∀ (w : ValuativeRel F) [IsTrivialOn k w.valuation] [w.IsRankLeOne]
       [w.IsDiscrete] [w.IsNontrivial] (_ : ¬ v.Compatible), w.valuation F x ≤ 1}
     ...
   ```
4. `CoeffRing/Valuation/(Defs - Basic).lean`:
   It is built by quantifying over valuations with the appropriate place hypotheses.
   ```lean
   def coeffRing (v : Valuation F Γ) : Subalgebra k F where
     carrier := {x : F | ∀ (w : Valuation F Γ) [IsTrivialOn k w] [w.IsRankOneDiscrete]
       (_ : ¬ w.IsEquiv v), w x ≤ 1}
   ```

TODO: Address different equivalent hypotheses (`(_ : S ≠ R)` vs `(_ : ¬ Q.valuation.IsEquiv v)`,
`x ∈ S` vs `w.valuation F x ≤ 1`).
