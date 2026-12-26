import Dedekind.Split

/-! Generated file. Certified fixed-point counts modulo `2^30`. -/

namespace Dedekind.M10mod64

def s1 : Gens × ℕ := ([([],true), ([(2,3)],false), ([(0,1)],false), ([(0,2),(1,3)],false), ([(0,3),(1,2)],false)], 250502528)
theorem s1_ok : Nat.card {f : D 10 // ∀ g ∈ s1.1, gEl 10 g • f = f} ≡ s1.2 [MOD modV] :=
  card_fixed_split (sy := [some [(8,9)], some [(7,8)], some [(7,9)], some [(6,7)], some [(6,8)], some [(6,9)], some [(5,6)], some [(5,7)], some [(5,8)], some [(5,9)], some [(4,5)], some [(4,6)], some [(4,7)], some [(4,8)], some [(4,9)], some [(7,8),(8,9)], some [(7,9),(8,9)], some [(6,7),(7,8)], some [(6,7),(7,9)], some [(6,8),(7,8)], some [(6,8),(8,9)], some [(6,9),(7,9)], some [(6,9),(8,9)], some [(5,6),(6,7)], some [(5,6),(6,8)], some [(5,6),(6,9)], some [(5,7),(6,7)], some [(5,7),(7,8)], some [(5,7),(7,9)], some [(5,8),(6,8)], some [(5,8),(7,8)], some [(5,8),(8,9)], some [(5,9),(6,9)], some [(5,9),(7,9)], some [(5,9),(8,9)], some [(4,5),(5,6)], some [(4,5),(5,7)], some [(4,5),(5,8)], some [(4,5),(5,9)], some [(4,6),(5,6)], some [(8,9)], some [(7,8)], some [(7,9)], some [(6,7)], some [(6,8)], some [(6,9)], some [(5,6)], some [(5,7)], some [(5,8)], some [(5,9)], some [(4,5)], some [(4,6)], some [(4,7)], some [(4,8)], some [(4,9)], some [(7,8),(8,9)], some [(7,9),(8,9)], some [(6,7),(7,8)], some [(6,7),(7,9)], some [(6,8),(7,8)], some [(6,8),(8,9)], some [(6,9),(7,9)], some [(6,9),(8,9)], some [(5,6),(6,7)], some [(5,6),(6,8)], some [(5,6),(6,9)], some [(5,7),(6,7)], some [(5,7),(7,8)], some [(5,7),(7,9)], some [(5,8),(6,8)], some [(5,8),(7,8)], some [(5,8),(8,9)], some [(5,9),(6,9)], some [(5,9),(7,9)], some [(5,9),(8,9)], some [(4,5),(5,6)], some [(4,5),(5,7)], some [(4,5),(5,8)], some [(4,5),(5,9)], some [(4,6),(5,6)]]) (by native_decide)

end Dedekind.M10mod64
