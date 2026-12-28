import Dedekind.TwoSym

/-! Generated file. Certified fixed-point count modulo `128`, by the formula for two flipped pairs. -/

namespace Dedekind.M10mod128

open Collapse

def v79 : Gens × ℕ := (twoGens [[(2, 3), (4, 5)]] [(4, 5)] [], 20)
theorem v79_ok : Nat.card {f : D 10 // ∀ g ∈ v79.1, gEl 10 g • f = f} ≡ v79.2 [MOD 128] :=
  card_twoLR128 (N := 24302) (sy := [[(4, 5)], [(0, 1)], [(2, 4), (3, 5)]]) (by native_decide) (card_fixed (piv := pivLow) (by native_decide))

end Dedekind.M10mod128
