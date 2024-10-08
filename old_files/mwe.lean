--import Mathlib.Algebra.GroupRingAction.Basic
import Mathlib.Algebra.Algebra.Basic

/-- The class `SmulTrivAction` of actions of `G` on `A` that are trivial on the embedding of `k`
  into `A` given by the `Algebra` structure.-/
class SmulTrivAction (G k A : Type*) [CommSemiring k] [Semiring A] [Monoid G] [SMul G A]
    [Algebra k A] : Prop where
  smul_triv : ∀ (g : G) (r : k), g • (algebraMap k A r) = algebraMap k A r

lemma SmulTrivAction.smul_triv' (G k : Type*) [CommSemiring k] [Monoid G] [SMul G k]
    [SmulTrivAction G k k] (g : G) (r : k) : g • r = r := by
  have : algebraMap k k r = r := rfl
  rw [← this, SmulTrivAction.smul_triv]
