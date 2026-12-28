import Dedekind.Quad

/-! Generated file. Certified fixed-point count modulo `128`, by a sum over pairs of functions of six variables. -/

namespace Dedekind.M10mod128

open Collapse

def v8 : Gens × ℕ := (negGens [(0, 2), (1, 3)], 116)
theorem v8_ok : Nat.card {f : D 10 // ∀ g ∈ v8.1, gEl 10 g • f = f} ≡ v8.2 [MOD 128] :=
  card_quad128 (sy := [[(0, 1), (2, 3)], [(0, 2)]]) (N := 7581) (N6 := 7828354) (by native_decide)
    (card_fixed (piv := pivLow) (by native_decide))

end Dedekind.M10mod128
