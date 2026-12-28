import Dedekind.TwoLink

/-! Generated file. Certified fixed-point count modulo `128`, by the formula for two flipped pairs. -/

namespace Dedekind.M10mod128

open Collapse

def v81 : Gens × ℕ := (twoGens [[(0, 1), (2, 3), (4, 5)]] [(2, 3)] [], 40)
theorem v81_ok : Nat.card {f : D 10 // ∀ g ∈ v81.1, gEl 10 g • f = f} ≡ v81.2 [MOD 128] :=
  card_twoL128 (N := 8600) (by native_decide) (card_fixed (piv := pivLow) (by native_decide))

end Dedekind.M10mod128
