import Dedekind.Par

/-! Generated file. Certified fixed-point count modulo `128`, in pieces. -/

namespace Dedekind.M10mod128

def v616 : Gens × ℕ := ([([(2,3),(4,5),(8,9)],false), ([(0,1),(4,5),(8,9)],false), ([(0,2),(1,3),(8,9)],false), ([(0,3),(1,2),(8,9)],false)], 92)
theorem v616_ok : Nat.card {f : D 10 // ∀ g ∈ v616.1, gEl 10 g • f = f} ≡ v616.2 [MOD 128] :=
  card_fixed_pieces128 (sy := [none, some [(8,9)], some [(6,7)], some [(4,5)], some [(2,3)], some [(6,7),(8,9)], some [(4,5),(6,7)], some [(2,3),(6,7)], none, some [(8,9)], some [(6,7)], some [(4,5)], some [(2,3)], some [(6,7),(8,9)], some [(4,5),(6,7)], some [(2,3),(6,7)]]) (S0 := 120) (lim := 8000000) (by native_decide)

end Dedekind.M10mod128
