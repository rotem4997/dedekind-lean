import Dedekind.Split

/-! Generated file. Certified fixed-point counts modulo `2^30`. -/

namespace Dedekind.M10mod64

def s248 : Gens × ℕ := ([([(0,2),(1,3),(2,3)],false), ([(0,3),(1,2),(2,3)],false), ([(2,3),(8,9)],false), ([(2,3),(4,5)],false), ([(0,1),(8,9)],false), ([(0,1),(4,5)],false)], 165806580)
theorem s248_ok : Nat.card {f : D 10 // ∀ g ∈ s248.1, gEl 10 g • f = f} ≡ s248.2 [MOD modV] :=
  card_fixed_split (sy := [none, some [(6,7)], some [(4,8),(5,9)], some [(4,8),(5,9),(6,7)], none, some [(6,7)], some [(4,8),(5,9)], some [(4,8),(5,9),(6,7)]]) (by native_decide)

end Dedekind.M10mod64
