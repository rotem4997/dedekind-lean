import Dedekind.Split

/-! Generated file. Certified fixed-point counts modulo `2^30`. -/

namespace Dedekind.M10mod128

def v176 : Gens × ℕ := ([([(4,6),(5,7)],false), ([(0,2),(1,3)],false), ([(0,4),(1,5),(2,6),(3,7),(8,9)],false), ([(0,6),(1,7),(2,4),(3,5),(8,9)],false)], 687385324)
theorem v176_ok : Nat.card {f : D 10 // ∀ g ∈ v176.1, gEl 10 g • f = f} ≡ v176.2 [MOD modV] :=
  card_fixed_split (sy := [none, some [(8,9)], some [(1,3),(5,7)], some [(1,3),(5,7),(8,9)], some [(0,1),(2,3),(4,5),(6,7)], some [(0,1),(1,2),(2,3),(4,5),(5,6),(6,7)], some [(0,5),(1,4),(2,7),(3,6)], some [(0,5),(1,6),(2,7),(3,4),(4,6),(5,7)], none, some [(8,9)], some [(1,3),(5,7)], some [(1,3),(5,7),(8,9)], some [(0,1),(2,3),(4,5),(6,7)], some [(0,1),(1,2),(2,3),(4,5),(5,6),(6,7)], some [(0,5),(1,4),(2,7),(3,6)], some [(0,5),(1,6),(2,7),(3,4),(4,6),(5,7)]]) (by native_decide)

end Dedekind.M10mod128
