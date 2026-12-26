import Dedekind.FoldLink

/-! Generated file. -/

namespace Dedekind.M10mod64

open Collapse

def s26 : Gens × ℕ := (gridGens [[(0, 1), (2, 3)], [(2, 3), (4, 5)]], 200)
theorem s26_ok : Nat.card {f : D 10 // ∀ g ∈ s26.1, gEl 10 g • f = f} ≡ s26.2 [MOD 256] :=
  card_gridL (N := 1376) (by native_decide) (card_fixed (piv := pivLow) (by native_decide))

end Dedekind.M10mod64
