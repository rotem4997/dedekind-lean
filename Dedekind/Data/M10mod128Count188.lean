import Dedekind.Klein

/-! Generated file. Certified fixed-point count modulo `128`, by a sum over a lattice of functions of six variables. -/

namespace Dedekind.M10mod128

open Collapse

def v188 : Gens × ℕ := (kleinGens [(0, 2), (1, 3)], 28)
theorem v188_ok : Nat.card {f : D 10 // ∀ g ∈ v188.1, gEl 10 g • f = f} ≡ v188.2 [MOD 128] :=
  card_klein128 (sy := [[(0, 1), (2, 3)], [(0, 2)]]) (N := 309) (N6 := 24302) (by native_decide)
    (card_fixed (piv := pivLow) (by native_decide))

end Dedekind.M10mod128
