import Dedekind.TwoLink

/-! Generated file. Certified fixed-point count modulo `128`, by the formula for two flipped pairs. -/

namespace Dedekind.M10mod128

open Collapse

def v518 : Gens × ℕ := (twoGens [[(0, 1), (2, 3), (4, 5)]] [(2, 3), (4, 5)] [(4, 5)], 112)
theorem v518_ok : Nat.card {f : D 10 // ∀ g ∈ v518.1, gEl 10 g • f = f} ≡ v518.2 [MOD 128] :=
  card_twoL128 (N := 8600) (by native_decide) (card_fixed (piv := pivLow) (by native_decide))

end Dedekind.M10mod128
