import Dedekind.PairS

/-! Generated file. Certified fixed-point count modulo `128`, by a sum over all monotone functions of six variables. -/

namespace Dedekind.M10mod128

open Collapse

def v28 : Gens × ℕ := (twGensD [], 96)
theorem v28_ok : Nat.card {f : D 10 // ∀ g ∈ v28.1, gEl 10 g • f = f} ≡ v28.2 [MOD 128] :=
  card_bigTwD128 (sy := [[(0, 1)], [(1, 2)], [(2, 3)], [(3, 4)]]) (N := 7581) (N6 := 7828354) (by native_decide)
    (card_fixed (piv := pivLow) (by native_decide))

end Dedekind.M10mod128
