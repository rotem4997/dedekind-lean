import Dedekind.Cube

/-! Generated file. Certified fixed-point count modulo `128`, by a sum over a lattice of functions of six variables. -/

namespace Dedekind.M10mod128

open Collapse

def v10 : Gens × ℕ := (gridGens [[(0, 1), (2, 3), (4, 5)]], 8)
theorem v10_ok : Nat.card {f : D 10 // ∀ g ∈ v10.1, gEl 10 g • f = f} ≡ v10.2 [MOD 128] :=
  card_cube128 (sy := [[(4, 5)], [(2, 3)], [(2, 4), (3, 5)], [(0, 2), (1, 3)]]) (N := 8600) (by native_decide)
    (card_fixed (piv := pivLow) (by native_decide))

end Dedekind.M10mod128
