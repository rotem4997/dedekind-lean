import Dedekind.FoldLink

/-! Generated file. -/

namespace Dedekind.M10mod64

open Collapse

def s19 : Gens × ℕ := (gridGens [[(0, 1), (2, 3)], [(0, 2), (1, 3)]], 112)
theorem s19_ok : Nat.card {f : D 10 // ∀ g ∈ s19.1, gEl 10 g • f = f} ≡ s19.2 [MOD 256] :=
  card_gridL (N := 1618) (by native_decide) (card_fixed (piv := pivLow) (by native_decide))

end Dedekind.M10mod64
