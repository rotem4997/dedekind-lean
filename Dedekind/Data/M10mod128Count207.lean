import Dedekind.Par

/-! Generated file. Certified fixed-point count modulo `128`, in pieces. -/

namespace Dedekind.M10mod128

def v207 : Gens × ℕ := ([([(4,6),(5,7)],false), ([(0,1),(2,3),(8,9)],false), ([(0,3),(1,2),(8,9)],false)], 28)
theorem v207_ok : Nat.card {f : D 10 // ∀ g ∈ v207.1, gEl 10 g • f = f} ≡ v207.2 [MOD 128] :=
  card_fixed_pieces128 (sy := [none, some [(8,9)], some [(5,7)], some [(1,3)], some [(5,7),(8,9)], some [(4,5),(6,7)], some [(4,5),(5,6),(6,7)], some [(1,3),(8,9)], some [(1,3),(5,7)], some [(4,5),(6,7),(8,9)], some [(4,5),(5,6),(6,7),(8,9)], some [(1,3),(5,7),(8,9)], some [(1,3),(4,5),(6,7)], some [(1,3),(4,5),(5,6),(6,7)], some [(1,3),(4,5),(6,7),(8,9)], some [(1,3),(4,5),(5,6),(6,7),(8,9)], none, some [(8,9)], some [(5,7)], some [(1,3)], some [(5,7),(8,9)], some [(4,5),(6,7)], some [(4,5),(5,6),(6,7)], some [(1,3),(8,9)], some [(1,3),(5,7)], some [(4,5),(6,7),(8,9)], some [(4,5),(5,6),(6,7),(8,9)], some [(1,3),(5,7),(8,9)], some [(1,3),(4,5),(6,7)], some [(1,3),(4,5),(5,6),(6,7)], some [(1,3),(4,5),(6,7),(8,9)], some [(1,3),(4,5),(5,6),(6,7),(8,9)]]) (S0 := 120) (lim := 8000000) (by native_decide)

end Dedekind.M10mod128
