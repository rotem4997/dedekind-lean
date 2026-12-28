import Dedekind.Split

/-! Generated file. Certified fixed-point counts modulo `2^30`. -/

namespace Dedekind.M10mod128

def v763 : Gens × ℕ := ([([(2,3),(4,6),(5,7),(8,9)],false), ([(0,1),(4,6),(5,7),(8,9)],false), ([(0,2),(1,3),(4,6),(5,7)],false), ([(0,3),(1,2),(4,6),(5,7)],false)], 742399052)
theorem v763_ok : Nat.card {f : D 10 // ∀ g ∈ v763.1, gEl 10 g • f = f} ≡ v763.2 [MOD modV] :=
  card_fixed_split (sy := [none, some [(8,9)], some [(5,7)], some [(4,6)], some [(2,3)], some [(5,7),(8,9)], some [(4,5),(6,7)], some [(4,5),(5,6),(6,7)], some [(4,6),(8,9)], some [(4,6),(5,7)], some [(4,7),(5,7),(6,7)], some [(4,7),(5,6)], some [(4,5),(6,7),(8,9)], some [(4,5),(5,6),(6,7),(8,9)], some [(4,7),(5,7),(6,7),(8,9)], some [(4,7),(5,6),(8,9)], none, some [(8,9)], some [(5,7)], some [(4,6)], some [(2,3)], some [(5,7),(8,9)], some [(4,5),(6,7)], some [(4,5),(5,6),(6,7)], some [(4,6),(8,9)], some [(4,6),(5,7)], some [(4,7),(5,7),(6,7)], some [(4,7),(5,6)], some [(4,5),(6,7),(8,9)], some [(4,5),(5,6),(6,7),(8,9)], some [(4,7),(5,7),(6,7),(8,9)], some [(4,7),(5,6),(8,9)]]) (by native_decide)

end Dedekind.M10mod128
