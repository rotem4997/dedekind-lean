import Dedekind.FoldLink

/-! Generated file. -/

namespace Dedekind.M10mod64

open Collapse

def s4 : Gens × ℕ := (twGens [[(0, 2), (1, 3), (4, 5)]] [], 216)
theorem s4_ok : Nat.card {f : D 10 // ∀ g ∈ s4.1, gEl 10 g • f = f} ≡ s4.2 [MOD 256] :=
  card_twistL (N := 8600) (by native_decide) (card_fixed (piv := pivLow) (by native_decide))

end Dedekind.M10mod64
