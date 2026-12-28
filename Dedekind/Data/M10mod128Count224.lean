import Dedekind.Par

/-! Generated file. Certified fixed-point count modulo `128`, in pieces. -/

namespace Dedekind.M10mod128

def v224 : Gens × ℕ := ([([(0,2),(1,3)],false), ([(4,6),(5,7),(6,7)],false), ([(4,7),(5,6),(6,7)],false)], 84)
theorem v224_ok : Nat.card {f : D 10 // ∀ g ∈ v224.1, gEl 10 g • f = f} ≡ v224.2 [MOD 128] :=
  card_fixed_pieces128 (sy := [none, some [(8,9)], some [(1,3)], some [(1,3),(8,9)], some [(0,1),(2,3)], some [(0,1),(1,2),(2,3)], some [(0,1),(2,3),(8,9)], some [(0,1),(1,2),(2,3),(8,9)], none, some [(8,9)], some [(1,3)], some [(1,3),(8,9)], some [(0,1),(2,3)], some [(0,1),(1,2),(2,3)], some [(0,1),(2,3),(8,9)], some [(0,1),(1,2),(2,3),(8,9)]]) (S0 := 120) (lim := 8000000) (by native_decide)

end Dedekind.M10mod128
