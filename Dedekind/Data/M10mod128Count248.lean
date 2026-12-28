import Dedekind.Split

/-! Generated file. Certified fixed-point counts modulo `2^30`. -/

namespace Dedekind.M10mod128

def v248 : Gens × ℕ := ([([(0,2),(1,3)],false), ([(4,6),(5,7),(6,7),(8,9)],false), ([(4,7),(5,6),(6,7),(8,9)],false)], 158640604)
theorem v248_ok : Nat.card {f : D 10 // ∀ g ∈ v248.1, gEl 10 g • f = f} ≡ v248.2 [MOD modV] :=
  card_fixed_split (sy := [none, some [(8,9)], some [(6,7)], some [(1,3)], some [(6,7),(8,9)], some [(1,3),(8,9)], some [(1,3),(6,7)], some [(0,1),(2,3)], some [(0,1),(1,2),(2,3)], some [(1,3),(6,7),(8,9)], some [(0,1),(2,3),(8,9)], some [(0,1),(2,3),(6,7)], some [(0,1),(1,2),(2,3),(8,9)], some [(0,1),(1,2),(2,3),(6,7)], some [(0,1),(2,3),(6,7),(8,9)], some [(0,1),(1,2),(2,3),(6,7),(8,9)], none, some [(8,9)], some [(6,7)], some [(1,3)], some [(6,7),(8,9)], some [(1,3),(8,9)], some [(1,3),(6,7)], some [(0,1),(2,3)], some [(0,1),(1,2),(2,3)], some [(1,3),(6,7),(8,9)], some [(0,1),(2,3),(8,9)], some [(0,1),(2,3),(6,7)], some [(0,1),(1,2),(2,3),(8,9)], some [(0,1),(1,2),(2,3),(6,7)], some [(0,1),(2,3),(6,7),(8,9)], some [(0,1),(1,2),(2,3),(6,7),(8,9)]]) (by native_decide)

end Dedekind.M10mod128
