import Dedekind.FoldLink

/-! Generated file. -/

namespace Dedekind.M10mod64

open Collapse

def s0 : Gens × ℕ := (twGens [[(4, 5)]] [], 80)
theorem s0_ok : Nat.card {f : D 10 // ∀ g ∈ s0.1, gEl 10 g • f = f} ≡ s0.2 [MOD 256] :=
  card_twistL (N := 160948) (by native_decide) (card_fixed (piv := pivLow) (by native_decide))

end Dedekind.M10mod64
