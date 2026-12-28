import Dedekind.Split

/-! Generated file. Certified fixed-point counts modulo `2^30`. -/

namespace Dedekind.M10mod128

def v109 : Gens × ℕ := ([([(4,6),(5,7),(8,9)],false), ([(2,3),(8,9)],true), ([(0,1)],false)], 1013399904)
theorem v109_ok : Nat.card {f : D 10 // ∀ g ∈ v109.1, gEl 10 g • f = f} ≡ v109.2 [MOD modV] :=
  card_fixed_split (sy := [none, some [(8,9)], some [(5,7)], some [(4,6)], some [(2,3)], some [(4,5),(6,7)], some [(4,5),(5,6),(6,7)], some [(4,7),(5,7),(6,7)], some [(4,7),(5,6)], some [(2,3),(5,7)], some [(2,3),(4,6)], some [(2,3),(4,5),(6,7)], some [(2,3),(4,5),(5,6),(6,7)], some [(2,3),(4,7),(5,7),(6,7)], some [(2,3),(4,7),(5,6)], none, some [(8,9)], some [(5,7)], some [(4,6)], some [(2,3)], some [(4,5),(6,7)], some [(4,5),(5,6),(6,7)], some [(4,7),(5,7),(6,7)], some [(4,7),(5,6)], some [(2,3),(5,7)], some [(2,3),(4,6)], some [(2,3),(4,5),(6,7)], some [(2,3),(4,5),(5,6),(6,7)], some [(2,3),(4,7),(5,7),(6,7)], some [(2,3),(4,7),(5,6)]]) (by native_decide)

end Dedekind.M10mod128
