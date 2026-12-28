import Dedekind.Cube

/-! Generated file. Certified fixed-point count modulo `128`, by a sum over a lattice of functions of six variables. -/

namespace Dedekind.M10mod128

open Collapse

def v3 : Gens × ℕ := (gridGens [[(4, 5)]], 64)
theorem v3_ok : Nat.card {f : D 10 // ∀ g ∈ v3.1, gEl 10 g • f = f} ≡ v3.2 [MOD 128] :=
  card_cube128 (sy := [[(0, 1)], [(1, 2)], [(2, 3)]]) (N := 160948) (by native_decide)
    (card_fixed (piv := pivLow) (by native_decide))

end Dedekind.M10mod128
