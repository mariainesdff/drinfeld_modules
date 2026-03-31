import Mathlib.Algebra.Algebra.Subalgebra.Lattice

-- X : Should these be PRed?
-- They are not strictly needed because one can use `SetLike.coe_injective <| by simp` instead.
-- MI: we are not using them anywhere, so we don't need to PR them.

--TODO: remove file after changing uses of bot_toSubring.
section Algebra

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
  {ι : Sort*} (S : ι → Subalgebra R A)

@[simp]
theorem sInf_toSubring (S : Set (Subalgebra R A)) :
    (sInf S).toSubring = sInf (Subalgebra.toSubring '' S) :=
  SetLike.coe_injective <| by simp

@[simp]
theorem Algebra.iInf_toSubring : (iInf S).toSubring = ⨅ (i : ι), (S i).toSubring :=
  SetLike.coe_injective <| by simp

end Algebra

namespace Subalgebra

variable (A : Type*) [CommRing A] (R : Subring A)


-- This is now toSubring_bot in Mathlib, but the files where we need to modify this don't
-- currently compile.
-- TODO : PR (see #33009)
theorem bot_toSubring : (⊥ : Subalgebra R A).toSubring = R := by
  aesop (add norm mem_carrier.symm)

end Subalgebra
