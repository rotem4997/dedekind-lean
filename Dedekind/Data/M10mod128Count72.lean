import Dedekind.Klein

/-! Generated file. Certified fixed-point count modulo `128`, by a sum over a lattice of functions of six variables. -/

namespace Dedekind.M10mod128

open Collapse

def v72 : Gens × ℕ := (kleinGens [(0, 1)], 96)
theorem v72_ok : Nat.card {f : D 10 // ∀ g ∈ v72.1, gEl 10 g • f = f} ≡ v72.2 [MOD 128] :=
  card_klein128 (sy := [[(2, 3)], [(3, 4)]]) (N := 887) (N6 := 160948) (by native_decide)
    (card_fixed (piv := pivLow) (by native_decide))

end Dedekind.M10mod128
