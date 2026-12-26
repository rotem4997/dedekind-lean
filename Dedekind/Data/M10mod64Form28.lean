import Dedekind.FoldLink

/-! Generated file. -/

namespace Dedekind.M10mod64

open Collapse

def s28 : Gens × ℕ := (gridGens [[(2, 4), (3, 5), (4, 5), (0, 1)]], 48)
theorem s28_ok : Nat.card {f : D 10 // ∀ g ∈ s28.1, gEl 10 g • f = f} ≡ s28.2 [MOD 256] :=
  card_gridL (N := 324) (by native_decide) (card_fixed (piv := pivLow) (by native_decide))

end Dedekind.M10mod64
