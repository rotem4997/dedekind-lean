import Dedekind.Par

/-! Generated file. Certified fixed-point count modulo `128`, in pieces. -/

namespace Dedekind.M10mod128

def v190 : Gens × ℕ := ([([(2,3),(4,6),(5,7)],false), ([(0,1),(4,6),(5,7)],false), ([(0,2),(1,3)],false), ([(0,3),(1,2)],false)], 92)
theorem v190_ok : Nat.card {f : D 10 // ∀ g ∈ v190.1, gEl 10 g • f = f} ≡ v190.2 [MOD 128] :=
  card_fixed_pieces128 (sy := [none, some [(8,9)], some [(5,7)], some [(4,6)], some [(2,3)], some [(5,7),(8,9)], some [(4,5),(6,7)], some [(4,5),(5,6),(6,7)], some [(4,6),(8,9)], some [(4,7),(5,7),(6,7)], some [(4,7),(5,6)], some [(2,3),(8,9)], some [(4,5),(6,7),(8,9)], some [(4,5),(5,6),(6,7),(8,9)], some [(4,7),(5,7),(6,7),(8,9)], some [(4,7),(5,6),(8,9)], none, some [(8,9)], some [(5,7)], some [(4,6)], some [(2,3)], some [(5,7),(8,9)], some [(4,5),(6,7)], some [(4,5),(5,6),(6,7)], some [(4,6),(8,9)], some [(4,7),(5,7),(6,7)], some [(4,7),(5,6)], some [(2,3),(8,9)], some [(4,5),(6,7),(8,9)], some [(4,5),(5,6),(6,7),(8,9)], some [(4,7),(5,7),(6,7),(8,9)], some [(4,7),(5,6),(8,9)]]) (S0 := 130) (lim := 12000000) (by native_decide)

end Dedekind.M10mod128
