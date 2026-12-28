import Dedekind.Split

/-! Generated file. Certified fixed-point counts modulo `2^30`. -/

namespace Dedekind.M10mod128

def v154 : Gens × ℕ := ([([(4,6),(5,7)],false), ([(0,2),(1,3)],false), ([(0,4),(1,5),(2,6),(3,7)],false), ([(0,6),(1,7),(2,4),(3,5)],false)], 668717512)
theorem v154_ok : Nat.card {f : D 10 // ∀ g ∈ v154.1, gEl 10 g • f = f} ≡ v154.2 [MOD modV] :=
  card_fixed_split (sy := [none, some [(8,9)], some [(1,3),(5,7)], some [(1,3),(5,7),(8,9)], some [(0,1),(2,3),(4,5),(6,7)], some [(0,1),(1,2),(2,3),(4,5),(5,6),(6,7)], some [(0,1),(2,3),(4,5),(6,7),(8,9)], some [(0,1),(1,2),(2,3),(4,5),(5,6),(6,7),(8,9)], none, some [(8,9)], some [(1,3),(5,7)], some [(1,3),(5,7),(8,9)], some [(0,1),(2,3),(4,5),(6,7)], some [(0,1),(1,2),(2,3),(4,5),(5,6),(6,7)], some [(0,1),(2,3),(4,5),(6,7),(8,9)], some [(0,1),(1,2),(2,3),(4,5),(5,6),(6,7),(8,9)]]) (by native_decide)

end Dedekind.M10mod128
