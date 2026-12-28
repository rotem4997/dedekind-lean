import Dedekind.Split

/-! Generated file. Certified fixed-point counts modulo `2^30`. -/

namespace Dedekind.M10mod128

def v418 : Gens × ℕ := ([([(2,3)],true), ([(0,1)],true), ([(0,2),(1,3)],true), ([(0,3),(1,2)],true)], 250502528)
theorem v418_ok : Nat.card {f : D 10 // ∀ g ∈ v418.1, gEl 10 g • f = f} ≡ v418.2 [MOD modV] :=
  card_fixed_split (sy := [some [(8,9)], some [(7,8)], some [(7,9)], some [(6,7)], some [(6,8)], some [(6,9)], some [(5,6)], some [(5,7)], some [(5,8)], some [(5,9)], some [(4,5)], some [(4,6)], some [(4,7)], some [(4,8)], some [(4,9)], some [(7,8),(8,9)], some [(7,9),(8,9)], some [(6,7),(7,8)], some [(6,7),(7,9)], some [(6,8),(7,8)], some [(6,8),(8,9)], some [(6,9),(7,9)], some [(6,9),(8,9)], some [(5,6),(6,7)], some [(5,6),(6,8)], some [(5,6),(6,9)], some [(5,7),(6,7)], some [(5,7),(7,8)], some [(5,7),(7,9)], some [(5,8),(6,8)], some [(5,8),(7,8)], some [(5,8),(8,9)], some [(5,9),(6,9)], some [(5,9),(7,9)], some [(5,9),(8,9)], some [(4,5),(5,6)], some [(4,5),(5,7)], some [(4,5),(5,8)], some [(4,5),(5,9)], some [(4,6),(5,6)]]) (by native_decide)

end Dedekind.M10mod128
