import Dedekind.Wreath

/-! Generated file. Certified fixed-point count modulo `128`, by a sum over all monotone functions of six variables. -/

namespace Dedekind.M10mod128

open Collapse

def v174 : Gens × ℕ := (wrGens [(0, 1)], 28)
theorem v174_ok : Nat.card {f : D 10 // ∀ g ∈ v174.1, gEl 10 g • f = f} ≡ v174.2 [MOD 128] :=
  card_wreath128 (sy := [[(2, 3)], [(3, 4)]]) (N := 7581) (N6 := 7828354) (by native_decide)
    (card_fixed (piv := pivLow) (by native_decide))

end Dedekind.M10mod128
