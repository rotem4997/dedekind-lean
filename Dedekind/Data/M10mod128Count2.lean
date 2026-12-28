import Dedekind.Quad

/-! Generated file. Certified fixed-point count modulo `128`, by a sum over pairs of functions of six variables. -/

namespace Dedekind.M10mod128

open Collapse

def v2 : Gens × ℕ := (negGens [], 108)
theorem v2_ok : Nat.card {f : D 10 // ∀ g ∈ v2.1, gEl 10 g • f = f} ≡ v2.2 [MOD 128] :=
  card_quad128 (sy := [[(0, 1)], [(1, 2)], [(2, 3)], [(3, 4)]]) (N := 7581) (N6 := 7828354) (by native_decide)
    (card_fixed (piv := pivLow) (by native_decide))

end Dedekind.M10mod128
