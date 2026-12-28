import Dedekind.TwoLink

/-! Generated file. Certified fixed-point count modulo `128`, by the formula for two flipped pairs. -/

namespace Dedekind.M10mod128

open Collapse

def v212 : Gens × ℕ := (twoGens [[(0, 1), (2, 3)]] [(0, 2), (1, 3)] [(0, 2), (1, 3)], 68)
theorem v212_ok : Nat.card {f : D 10 // ∀ g ∈ v212.1, gEl 10 g • f = f} ≡ v212.2 [MOD 128] :=
  card_twoL128 (N := 24302) (by native_decide) (card_fixed (piv := pivLow) (by native_decide))

end Dedekind.M10mod128
