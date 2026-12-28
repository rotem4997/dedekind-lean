import Dedekind.Split

/-! Generated file. Certified fixed-point counts modulo `2^30`. -/

namespace Dedekind.M10mod128

def v167 : Gens × ℕ := ([([],true), ([(0,1),(2,3),(8,9)],false), ([(0,3),(1,2),(8,9)],false)], 473812664)
theorem v167_ok : Nat.card {f : D 10 // ∀ g ∈ v167.1, gEl 10 g • f = f} ≡ v167.2 [MOD modV] :=
  card_fixed_split (sy := [some [(8,9)], some [(6,7)], some [(5,6)], some [(5,7)], some [(4,5)], some [(4,6)], some [(4,7)], some [(1,3)], some [(5,6),(6,7)], some [(5,7),(6,7)], some [(4,5),(5,6)], some [(4,5),(5,7)], some [(4,6),(5,6)], some [(4,6),(6,7)], some [(4,7),(5,7)], some [(4,7),(6,7)], some [(6,7),(8,9)], some [(5,6),(8,9)], some [(5,7),(8,9)], some [(4,5),(8,9)], some [(4,5),(6,7)], some [(4,5),(5,6),(6,7)], some [(4,5),(5,7),(6,7)], some [(4,6),(5,6),(6,7)], some [(4,6),(8,9)], some [(4,6),(5,7)], some [(4,6),(5,7),(6,7)], some [(4,7),(5,7),(6,7)], some [(4,7),(8,9)], some [(4,7),(5,6),(6,7)], some [(4,7),(5,6)], some [(1,3),(8,9)], some [(1,3),(6,7)], some [(1,3),(5,6)], some [(1,3),(5,7)], some [(1,3),(4,5)], some [(1,3),(4,6)], some [(1,3),(4,7)], some [(5,6),(6,7),(8,9)], some [(5,7),(6,7),(8,9)]]) (by native_decide)

end Dedekind.M10mod128
