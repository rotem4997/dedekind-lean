import Dedekind.Split

/-! Generated file. Certified fixed-point counts modulo `2^30`. -/

namespace Dedekind.M10mod128

def v466 : Gens × ℕ := ([([(2,3),(8,9)],false), ([(0,1),(8,9)],false), ([(0,2),(1,3),(4,5)],true), ([(0,3),(1,2),(4,5)],true)], 594470740)
theorem v466_ok : Nat.card {f : D 10 // ∀ g ∈ v466.1, gEl 10 g • f = f} ≡ v466.2 [MOD modV] :=
  card_fixed_split (sy := [none, some [(8,9)], some [(6,7)], some [(4,5)], some [(6,7),(8,9)], some [(4,5),(8,9)], some [(4,5),(6,7)], some [(0,2),(1,3)], some [(0,2),(1,3),(2,3)], some [(4,5),(6,7),(8,9)], some [(0,2),(1,3),(6,7)], some [(0,2),(1,3),(2,3),(6,7)], some [(0,2),(1,3),(2,3),(4,5)], some [(0,2),(1,3),(4,5),(6,7)], some [(0,2),(1,3),(2,3),(4,5),(6,7)], none, some [(8,9)], some [(6,7)], some [(4,5)], some [(6,7),(8,9)], some [(4,5),(8,9)], some [(4,5),(6,7)], some [(0,2),(1,3)], some [(0,2),(1,3),(2,3)], some [(4,5),(6,7),(8,9)], some [(0,2),(1,3),(6,7)], some [(0,2),(1,3),(2,3),(6,7)], some [(0,2),(1,3),(2,3),(4,5)], some [(0,2),(1,3),(4,5),(6,7)], some [(0,2),(1,3),(2,3),(4,5),(6,7)]]) (by native_decide)

end Dedekind.M10mod128
