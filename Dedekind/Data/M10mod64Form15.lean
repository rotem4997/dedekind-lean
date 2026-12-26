import Dedekind.FoldLink

/-! Generated file. -/

namespace Dedekind.M10mod64

open Collapse

def s15 : Gens × ℕ := (gridGens [[(0, 1)], [(2, 4), (3, 5)]], 48)
theorem s15_ok : Nat.card {f : D 10 // ∀ g ∈ s15.1, gEl 10 g • f = f} ≡ s15.2 [MOD 256] :=
  card_gridL (N := 2080) (by native_decide) (card_fixed (piv := pivLow) (by native_decide))

end Dedekind.M10mod64
