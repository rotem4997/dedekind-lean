import Dedekind.Par

/-! Generated file. Certified fixed-point count modulo `128`, in pieces. -/

namespace Dedekind.M10mod128

def v82 : Gens × ℕ := ([([(0,1)],false), ([(4,5),(8,9)],true), ([(2,3),(4,5)],true)], 48)
theorem v82_ok : Nat.card {f : D 10 // ∀ g ∈ v82.1, gEl 10 g • f = f} ≡ v82.2 [MOD 128] :=
  card_fixed_pieces128 (sy := [none, some [(8,9)], some [(6,7)], some [(4,5)], some [(6,7),(8,9)], some [(4,5),(6,7)], some [(2,8),(3,9)], some [(2,8),(3,9),(8,9)], some [(4,5),(6,7),(8,9)], some [(2,8),(3,9),(6,7)], some [(2,8),(3,9),(6,7),(8,9)], some [(2,8),(3,9),(4,5)], some [(2,8),(3,9),(4,5),(8,9)], some [(2,8),(3,9),(4,5),(6,7)], some [(2,8),(3,9),(4,5),(6,7),(8,9)], none, some [(8,9)], some [(6,7)], some [(4,5)], some [(6,7),(8,9)], some [(4,5),(6,7)], some [(2,8),(3,9)], some [(2,8),(3,9),(8,9)], some [(4,5),(6,7),(8,9)], some [(2,8),(3,9),(6,7)], some [(2,8),(3,9),(6,7),(8,9)], some [(2,8),(3,9),(4,5)], some [(2,8),(3,9),(4,5),(8,9)], some [(2,8),(3,9),(4,5),(6,7)], some [(2,8),(3,9),(4,5),(6,7),(8,9)]]) (S0 := 120) (lim := 8000000) (by native_decide)

end Dedekind.M10mod128
