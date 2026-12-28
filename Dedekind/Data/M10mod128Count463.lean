import Dedekind.Par

/-! Generated file. Certified fixed-point count modulo `128`, in pieces. -/

namespace Dedekind.M10mod128

def v463 : Gens × ℕ := ([([(2,3),(8,9)],false), ([(0,1),(8,9)],false), ([(0,2),(1,3),(4,5),(8,9)],false), ([(0,3),(1,2),(4,5),(8,9)],false)], 124)
theorem v463_ok : Nat.card {f : D 10 // ∀ g ∈ v463.1, gEl 10 g • f = f} ≡ v463.2 [MOD 128] :=
  card_fixed_pieces128 (sy := [none, some [(8,9)], some [(6,7)], some [(4,5)], some [(6,7),(8,9)], some [(4,5),(8,9)], some [(4,5),(6,7)], some [(4,5),(6,7),(8,9)], none, some [(8,9)], some [(6,7)], some [(4,5)], some [(6,7),(8,9)], some [(4,5),(8,9)], some [(4,5),(6,7)], some [(4,5),(6,7),(8,9)]]) (S0 := 120) (lim := 8000000) (by native_decide)

end Dedekind.M10mod128
