import Dedekind.TwoLink

/-! Generated file. Certified fixed-point count modulo `128`, by the formula for two flipped pairs. -/

namespace Dedekind.M10mod128

open Collapse

def v458 : Gens × ℕ := (twoGens [[(0, 2), (1, 3), (4, 5)]] [(4, 5)] [(4, 5)], 120)
theorem v458_ok : Nat.card {f : D 10 // ∀ g ∈ v458.1, gEl 10 g • f = f} ≡ v458.2 [MOD 128] :=
  card_twoL128 (N := 8600) (by native_decide) (card_fixed (piv := pivLow) (by native_decide))

end Dedekind.M10mod128
