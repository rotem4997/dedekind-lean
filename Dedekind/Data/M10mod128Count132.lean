import Dedekind.Split

/-! Generated file. Certified fixed-point counts modulo `2^30`. -/

namespace Dedekind.M10mod128

def v132 : Gens × ℕ := ([([(0,1)],false), ([(4,6),(5,7),(8,9)],true), ([(2,3),(4,5),(6,7)],true)], 664711808)
theorem v132_ok : Nat.card {f : D 10 // ∀ g ∈ v132.1, gEl 10 g • f = f} ≡ v132.2 [MOD modV] :=
  card_fixed_split (sy := [none, some [(8,9)], some [(2,3)], some [(4,5),(6,7)], some [(4,6),(5,7)], some [(4,7),(5,6)], some [(4,5),(6,7),(8,9)], some [(2,8),(3,9),(5,6)], some [(2,8),(3,9),(5,6),(8,9)], some [(2,8),(3,9),(4,7)], some [(2,8),(3,9),(4,7),(8,9)], some [(2,8),(3,9),(4,5),(5,7),(6,7)], some [(2,8),(3,9),(4,5),(5,7),(6,7),(8,9)], some [(2,8),(3,9),(4,6),(5,6),(6,7)], some [(2,8),(3,9),(4,6),(5,6),(6,7),(8,9)]]) (by native_decide)

end Dedekind.M10mod128
