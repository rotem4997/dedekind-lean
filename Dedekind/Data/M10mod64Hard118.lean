import Dedekind.Split

/-! Generated file. Certified fixed-point counts modulo `2^30`. -/

namespace Dedekind.M10mod64

def s118 : Gens × ℕ := ([([(0,2),(1,3)],false), ([(0,3),(1,2)],false), ([(2,3),(8,9)],false), ([(2,3),(4,5)],false), ([(0,1),(8,9)],false), ([(0,1),(4,5)],false)], 1002470808)
theorem s118_ok : Nat.card {f : D 10 // ∀ g ∈ s118.1, gEl 10 g • f = f} ≡ s118.2 [MOD modV] :=
  card_fixed_split (sy := [none, some [(8,9)], some [(6,7)], some [(6,7),(8,9)], some [(4,8),(5,9)], some [(4,8),(5,9),(8,9)], some [(4,8),(5,9),(6,7)], some [(4,8),(5,9),(6,7),(8,9)], none, some [(8,9)], some [(6,7)], some [(6,7),(8,9)], some [(4,8),(5,9)], some [(4,8),(5,9),(8,9)], some [(4,8),(5,9),(6,7)], some [(4,8),(5,9),(6,7),(8,9)]]) (by native_decide)

end Dedekind.M10mod64
