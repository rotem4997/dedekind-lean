import Dedekind.TwoLink

/-! Generated file. Certified fixed-point count modulo `128`, by the formula for two flipped pairs. -/

namespace Dedekind.M10mod128

open Collapse

def v226 : Gens × ℕ := (twoGens [[(2, 3), (4, 5)]] [(0, 1)] [(4, 5)], 104)
theorem v226_ok : Nat.card {f : D 10 // ∀ g ∈ v226.1, gEl 10 g • f = f} ≡ v226.2 [MOD 128] :=
  card_twoL128 (N := 24302) (by native_decide) (card_fixed (piv := pivLow) (by native_decide))

end Dedekind.M10mod128
