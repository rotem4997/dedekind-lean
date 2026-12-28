import Dedekind.Split

/-! Generated file. Certified fixed-point counts modulo `2^30`. -/

namespace Dedekind.M10mod128

def v982 : Gens × ℕ := ([([(2,3),(4,7),(5,6)],false), ([(0,1),(4,6),(5,7)],false), ([(0,2),(1,3),(4,5)],false), ([(0,3),(1,2),(6,7)],false)], 803896156)
theorem v982_ok : Nat.card {f : D 10 // ∀ g ∈ v982.1, gEl 10 g • f = f} ≡ v982.2 [MOD modV] :=
  card_fixed_split (sy := [none, some [(8,9)], some [(4,5),(6,7)], some [(4,5),(6,7),(8,9)], some [(0,4),(1,5),(2,6),(3,7)], some [(0,4),(1,5),(2,6),(3,7),(4,5),(6,7)], some [(0,4),(1,5),(2,6),(3,7),(8,9)], some [(0,4),(1,5),(2,6),(3,7),(4,5),(6,7),(8,9)], none, some [(8,9)], some [(4,5),(6,7)], some [(4,5),(6,7),(8,9)], some [(0,4),(1,5),(2,6),(3,7)], some [(0,4),(1,5),(2,6),(3,7),(4,5),(6,7)], some [(0,4),(1,5),(2,6),(3,7),(8,9)], some [(0,4),(1,5),(2,6),(3,7),(4,5),(6,7),(8,9)]]) (by native_decide)

end Dedekind.M10mod128
