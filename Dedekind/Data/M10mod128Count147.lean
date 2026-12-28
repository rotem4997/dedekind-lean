import Dedekind.Par

/-! Generated file. Certified fixed-point count modulo `128`, in pieces. -/

namespace Dedekind.M10mod128

def v147 : Gens × ℕ := ([([(0,1)],false), ([(2,3),(4,6),(5,7),(6,7),(8,9)],false), ([(2,3),(4,7),(5,6),(6,7),(8,9)],false)], 120)
theorem v147_ok : Nat.card {f : D 10 // ∀ g ∈ v147.1, gEl 10 g • f = f} ≡ v147.2 [MOD 128] :=
  card_fixed_pieces128 (sy := [none, some [(8,9)], some [(6,7)], some [(2,3)], some [(6,7),(8,9)], some [(4,6),(5,7)], some [(4,6),(5,7),(6,7)], some [(2,3),(6,7)], some [(2,8),(3,9)], some [(2,8),(3,9),(8,9)], some [(2,9),(3,8),(8,9)], some [(2,9),(3,8)], some [(2,8),(3,9),(6,7)], some [(2,8),(3,9),(6,7),(8,9)], some [(2,9),(3,8),(6,7),(8,9)], some [(2,9),(3,8),(6,7)], none, some [(8,9)], some [(6,7)], some [(2,3)], some [(6,7),(8,9)], some [(4,6),(5,7)], some [(4,6),(5,7),(6,7)], some [(2,3),(6,7)], some [(2,8),(3,9)], some [(2,8),(3,9),(8,9)], some [(2,9),(3,8),(8,9)], some [(2,9),(3,8)], some [(2,8),(3,9),(6,7)], some [(2,8),(3,9),(6,7),(8,9)], some [(2,9),(3,8),(6,7),(8,9)], some [(2,9),(3,8),(6,7)]]) (S0 := 120) (lim := 8000000) (by native_decide)

end Dedekind.M10mod128
