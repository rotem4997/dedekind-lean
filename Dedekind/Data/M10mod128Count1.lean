import Dedekind.PairLink

/-! Generated file. Certified fixed-point count modulo `128`, by a sum over all monotone functions of six variables. -/

namespace Dedekind.M10mod128

open Collapse

def v1 : Gens × ℕ := (twGens [] [(0, 2), (1, 3)], 28)
theorem v1_ok : Nat.card {f : D 10 // ∀ g ∈ v1.1, gEl 10 g • f = f} ≡ v1.2 [MOD 128] :=
  card_bigTw128 (sy := [[(0, 1), (2, 3)], [(0, 2)]]) (N := 7581) (N6 := 7828354) (by native_decide)
    (card_fixed (piv := pivLow) (by native_decide))

end Dedekind.M10mod128
