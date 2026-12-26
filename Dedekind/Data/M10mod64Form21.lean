import Dedekind.FoldLink

/-! Generated file. -/

namespace Dedekind.M10mod64

open Collapse

def s21 : Gens × ℕ := (gridGens [[(0, 2), (1, 3)], [(4, 5), (0, 3), (1, 2)]], 224)
theorem s21_ok : Nat.card {f : D 10 // ∀ g ∈ s21.1, gEl 10 g • f = f} ≡ s21.2 [MOD 256] :=
  card_gridL (N := 536) (by native_decide) (card_fixed (piv := pivLow) (by native_decide))

end Dedekind.M10mod64
