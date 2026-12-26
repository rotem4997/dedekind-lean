import Dedekind.FoldLink

/-! Generated file. -/

namespace Dedekind.M10mod64

open Collapse

def s24 : Gens × ℕ := (gridGens [[(0, 2), (1, 3), (2, 3)]], 244)
theorem s24_ok : Nat.card {f : D 10 // ∀ g ∈ s24.1, gEl 10 g • f = f} ≡ s24.2 [MOD 256] :=
  card_gridL (N := 494) (by native_decide) (card_fixed (piv := pivLow) (by native_decide))

end Dedekind.M10mod64
