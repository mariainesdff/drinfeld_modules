# Alternative definitions of the coefficient ring of a Drinfeld module

This is an archive branch with purpose to record alternative definitions of the coefficient ring of a
Drinfeld module.

These definitions can be inspected in `DrinfeldModules/CoeffRing`. Each version consist of a
`Defs.lean` and `Basic.lean` development with the considered definition.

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
     carrier   := {x : F | ∀ (w : ValuativeRel F) [IsTrivialOn k w.valuation] [w.IsRankLeOne]
       [w.IsDiscrete] [w.IsNontrivial] (_ : ¬ v.Compatible), w.valuation F x ≤ 1}
     ...
   ```
4. TODO: Mention definition in terms of valuations in old_files?
