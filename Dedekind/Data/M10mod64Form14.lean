import Dedekind.FoldLink

/-! Generated file. -/

namespace Dedekind.M10mod64

open Collapse

def s14 : Gens × ℕ := (gridGens [[(0, 1)], [(2, 3)]], 244)
theorem s14_ok : Nat.card {f : D 10 // ∀ g ∈ s14.1, gEl 10 g • f = f} ≡ s14.2 [MOD 256] :=
  card_gridL (N := 8790) (by native_decide) (card_fixed (piv := pivLow) (by native_decide))

end Dedekind.M10mod64
