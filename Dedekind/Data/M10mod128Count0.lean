import Dedekind.PairLink

/-! Generated file. Certified fixed-point count modulo `128`, by a sum over all monotone functions of six variables. -/

namespace Dedekind.M10mod128

open Collapse

def v0 : Gens × ℕ := (twGens [] [], 68)
theorem v0_ok : Nat.card {f : D 10 // ∀ g ∈ v0.1, gEl 10 g • f = f} ≡ v0.2 [MOD 128] :=
  card_bigTw128 (sy := [[(0, 1)], [(1, 2)], [(2, 3)], [(3, 4)]]) (N := 7581) (N6 := 7828354) (by native_decide)
    (card_fixed (piv := pivLow) (by native_decide))

end Dedekind.M10mod128
