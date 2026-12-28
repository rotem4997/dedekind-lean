import Dedekind.SameOrbits
import Dedekind.Data.M10mod64Form0

/-! Generated file. This group has the same orbits on the points as a group of order 16 of the mod 64 proof. -/

namespace Dedekind.M10mod128

open Collapse

def v95 : Gens × ℕ := (wg [[(4, 5)], [(6, 8), (7, 9), (8, 9)]], 80)
theorem v95_ok : Nat.card {f : D 10 // ∀ g ∈ v95.1, gEl 10 g • f = f} ≡ v95.2 [MOD 128] :=
  card_covers (B := [[(6, 8), (7, 9)], [(6, 7)], [(8, 9)], [(4, 5)]]) (k := 5) (by native_decide)
    (M10mod64.s0_ok.of_dvd (by norm_num))

end Dedekind.M10mod128
