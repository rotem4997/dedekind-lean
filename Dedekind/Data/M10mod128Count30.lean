import Dedekind.PairS

/-! Generated file. Certified fixed-point count modulo `128`, by a sum over all monotone functions of six variables. -/

namespace Dedekind.M10mod128

open Collapse

def v30 : Gens × ℕ := (twGensD [(0, 2), (1, 3)], 32)
theorem v30_ok : Nat.card {f : D 10 // ∀ g ∈ v30.1, gEl 10 g • f = f} ≡ v30.2 [MOD 128] :=
  card_bigTwD128 (sy := [[(0, 1), (2, 3)], [(0, 2)]]) (N := 7581) (N6 := 7828354) (by native_decide)
    (card_fixed (piv := pivLow) (by native_decide))

end Dedekind.M10mod128
