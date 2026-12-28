import Dedekind.Split

/-! Generated file. Certified fixed-point counts modulo `2^30`. -/

namespace Dedekind.M10mod128

def v239 : Gens × ℕ := ([([(4,6),(5,7),(8,9)],false), ([(0,1),(2,3),(4,5),(6,7),(8,9)],false), ([(0,3),(1,2),(4,5),(6,7),(8,9)],false)], 308312396)
theorem v239_ok : Nat.card {f : D 10 // ∀ g ∈ v239.1, gEl 10 g • f = f} ≡ v239.2 [MOD modV] :=
  card_fixed_split (sy := [none, some [(8,9)], some [(1,3)], some [(4,5),(6,7)], some [(4,7),(5,6)], some [(1,3),(8,9)], some [(0,1),(1,2),(2,3)], some [(1,3),(4,5),(6,7)], none, some [(8,9)], some [(1,3)], some [(4,5),(6,7)], some [(4,7),(5,6)], some [(1,3),(8,9)], some [(0,1),(1,2),(2,3)], some [(1,3),(4,5),(6,7)]]) (by native_decide)

end Dedekind.M10mod128
