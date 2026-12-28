import Dedekind.Par

/-! Generated file. Certified fixed-point count modulo `128`, in pieces. -/

namespace Dedekind.M10mod128

def v439 : Gens × ℕ := ([([(4,5),(8,9)],false), ([(0,1),(8,9)],false), ([(0,4),(1,5),(2,6),(3,7),(8,9)],false), ([(0,5),(1,4),(2,6),(3,7),(8,9)],false)], 64)
theorem v439_ok : Nat.card {f : D 10 // ∀ g ∈ v439.1, gEl 10 g • f = f} ≡ v439.2 [MOD 128] :=
  card_fixed_pieces128 (sy := [none, some [(8,9)], some [(3,7)], some [(2,6)], some [(3,7),(8,9)], some [(2,3),(6,7)], some [(2,3),(3,6),(6,7)], some [(2,6),(8,9)], some [(2,6),(3,7)], some [(2,7),(3,7),(6,7)], some [(2,7),(3,6)], some [(0,4),(1,5)], some [(2,3),(6,7),(8,9)], some [(2,3),(3,6),(6,7),(8,9)], some [(2,7),(3,7),(6,7),(8,9)], some [(2,7),(3,6),(8,9)], none, some [(8,9)], some [(3,7)], some [(2,6)], some [(3,7),(8,9)], some [(2,3),(6,7)], some [(2,3),(3,6),(6,7)], some [(2,6),(8,9)], some [(2,6),(3,7)], some [(2,7),(3,7),(6,7)], some [(2,7),(3,6)], some [(0,4),(1,5)], some [(2,3),(6,7),(8,9)], some [(2,3),(3,6),(6,7),(8,9)], some [(2,7),(3,7),(6,7),(8,9)], some [(2,7),(3,6),(8,9)]]) (S0 := 120) (lim := 8000000) (by native_decide)

end Dedekind.M10mod128
