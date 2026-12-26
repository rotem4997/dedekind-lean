import Dedekind.FoldLink

/-! Generated file. -/

namespace Dedekind.M10mod64

open Collapse

def s38 : Gens × ℕ := (twGens [[(0, 1), (4, 5)]] [(4, 5)], 64)
theorem s38_ok : Nat.card {f : D 10 // ∀ g ∈ s38.1, gEl 10 g • f = f} ≡ s38.2 [MOD 256] :=
  card_twistL (N := 24302) (by native_decide) (card_fixed (piv := pivLow) (by native_decide))

end Dedekind.M10mod64
