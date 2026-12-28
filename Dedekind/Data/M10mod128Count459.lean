import Dedekind.TwoLink

/-! Generated file. Certified fixed-point count modulo `128`, by the formula for two flipped pairs. -/

namespace Dedekind.M10mod128

open Collapse

def v459 : Gens × ℕ := (twoGens [[(2, 3), (4, 5)]] [(2, 4), (3, 5)] [(4, 5)], 4)
theorem v459_ok : Nat.card {f : D 10 // ∀ g ∈ v459.1, gEl 10 g • f = f} ≡ v459.2 [MOD 128] :=
  card_twoL128 (N := 24302) (by native_decide) (card_fixed (piv := pivLow) (by native_decide))

end Dedekind.M10mod128
