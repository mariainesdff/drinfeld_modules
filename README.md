# A direct proof that the coefficient ring contains a pole

Theorem 14.5 of Rosen states, in particular, that the coefficient ring of a Drinfeld module contains a pole. (i.e. it contains a nontrivial element.)

This can be seen as a direct consequence of the Riemann-Roch theorem which is not currently available in Mathlib. The main branch of this project takes this fact as a hypothesis as we plan to deduce it from Riemann-Roch when it becomes available.

This branch contains a direct proof that the coefficient ring of a Drinfeld module contains a pole.
The assumption used in the main project, `v.Pole (coeffRing Fq v)`, is discharged in `DrinfeldModules.CoeffRing.ExistsPole`.

It builds on three main files:

* `NumberTheory.FunctionField.Divisor`: Definition of a divisor including basic API and an induction principle for effective divisors.
* `DrinfeldModules.ForMathlib.NumberTheory.FunctionField.RiemannRochSpace`: Definion of the Riemann-Roch space `L(D)` as defined in Chapter 5 of Rosen. This files includes basic API, finite dimensionality and the proof of Exercise 5.17.
* `NumberTheory.FunctionField.ExistsPole`: A specialized version of Riemann's theorem (Rosen, Theorem 6.6) and the first part of Rosen Theorem 14.5.

The proof is a specialization and simplification of the proofs of Rosen's Theorem 6.6 and 14.5.
This is used to obtain a proof of Theorem 14.5 for `S = {P}`.

The formalization of the proof in Lean is heavily assisted by Anthropic's Claude Fable 5.1.

