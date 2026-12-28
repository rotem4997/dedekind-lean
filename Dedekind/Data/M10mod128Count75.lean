import Dedekind.Par

/-! Generated file. Certified fixed-point count modulo `128`, in pieces. -/

namespace Dedekind.M10mod128

def v75 : Gens × ℕ := ([([(0,1)],false), ([(4,5),(6,7),(8,9)],true), ([(4,7),(5,6),(8,9)],true)], 20)
theorem v75_ok : Nat.card {f : D 10 // ∀ g ∈ v75.1, gEl 10 g • f = f} ≡ v75.2 [MOD 128] :=
  card_fixed_pieces128 (sy := [none, some [(8,9)], some [(5,7)], some [(2,3)], some [(5,7),(8,9)], some [(4,5),(6,7)], some [(4,5),(5,6),(6,7)], some [(2,3),(8,9)], some [(2,3),(5,7)], some [(4,5),(5,6),(6,7),(8,9)], some [(2,3),(5,7),(8,9)], some [(2,3),(4,5),(6,7)], some [(2,3),(4,5),(5,6),(6,7)], some [(2,3),(4,5),(6,7),(8,9)], some [(2,3),(4,5),(5,6),(6,7),(8,9)], none, some [(8,9)], some [(5,7)], some [(2,3)], some [(5,7),(8,9)], some [(4,5),(6,7)], some [(4,5),(5,6),(6,7)], some [(2,3),(8,9)], some [(2,3),(5,7)], some [(4,5),(5,6),(6,7),(8,9)], some [(2,3),(5,7),(8,9)], some [(2,3),(4,5),(6,7)], some [(2,3),(4,5),(5,6),(6,7)], some [(2,3),(4,5),(6,7),(8,9)], some [(2,3),(4,5),(5,6),(6,7),(8,9)]]) (S0 := 120) (lim := 8000000) (by native_decide)

end Dedekind.M10mod128
