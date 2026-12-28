import Dedekind.Split

/-! Generated file. Certified fixed-point counts modulo `2^30`. -/

namespace Dedekind.M10mod128

def v214 : Gens × ℕ := ([([(4,6),(5,7),(8,9)],false), ([(0,1),(2,3),(8,9)],false), ([(0,3),(1,2),(8,9)],false)], 885589104)
theorem v214_ok : Nat.card {f : D 10 // ∀ g ∈ v214.1, gEl 10 g • f = f} ≡ v214.2 [MOD modV] :=
  card_fixed_split (sy := [none, some [(8,9)], some [(5,7)], some [(4,6)], some [(1,3)], some [(4,5),(6,7)], some [(4,5),(5,6),(6,7)], some [(4,7),(5,7),(6,7)], some [(4,7),(5,6)], some [(1,3),(8,9)], some [(1,3),(5,7)], some [(1,3),(4,6)], some [(1,3),(4,5),(6,7)], some [(1,3),(4,5),(5,6),(6,7)], some [(1,3),(4,7),(5,7),(6,7)], some [(1,3),(4,7),(5,6)], none, some [(8,9)], some [(5,7)], some [(4,6)], some [(1,3)], some [(4,5),(6,7)], some [(4,5),(5,6),(6,7)], some [(4,7),(5,7),(6,7)], some [(4,7),(5,6)], some [(1,3),(8,9)], some [(1,3),(5,7)], some [(1,3),(4,6)], some [(1,3),(4,5),(6,7)], some [(1,3),(4,5),(5,6),(6,7)], some [(1,3),(4,7),(5,7),(6,7)], some [(1,3),(4,7),(5,6)]]) (by native_decide)

end Dedekind.M10mod128
