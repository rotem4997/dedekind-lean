import Dedekind.FoldLink

/-! Generated file. -/

namespace Dedekind.M10mod64

open Collapse

def s16 : Gens × ℕ := (twGens [[(4, 5)]] [(0, 1)], 60)
theorem s16_ok : Nat.card {f : D 10 // ∀ g ∈ s16.1, gEl 10 g • f = f} ≡ s16.2 [MOD 256] :=
  card_twistL (N := 160948) (by native_decide) (card_fixed (piv := pivLow) (by native_decide))

end Dedekind.M10mod64
