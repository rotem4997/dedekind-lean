import Dedekind.FoldLink

/-! Generated file. -/

namespace Dedekind.M10mod64

open Collapse

def s6 : Gens × ℕ := (twGens [[(4, 5)]] [(0, 2), (1, 3)], 0)
theorem s6_ok : Nat.card {f : D 10 // ∀ g ∈ s6.1, gEl 10 g • f = f} ≡ s6.2 [MOD 256] :=
  card_twistL (N := 160948) (by native_decide) (card_fixed (piv := pivLow) (by native_decide))

end Dedekind.M10mod64
