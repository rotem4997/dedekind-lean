import Dedekind.Split

/-! Generated file. Certified fixed-point counts modulo `2^30`. -/

namespace Dedekind.M10mod64

def s61 : Gens × ℕ := ([([(2,3)],false), ([(0,1)],false), ([(0,2),(1,3),(6,7),(8,9)],false), ([(0,2),(1,3),(4,5),(6,7)],false), ([(0,3),(1,2),(6,7),(8,9)],false), ([(0,3),(1,2),(4,5),(6,7)],false)], 443804168)
theorem s61_ok : Nat.card {f : D 10 // ∀ g ∈ s61.1, gEl 10 g • f = f} ≡ s61.2 [MOD modV] :=
  card_fixed_split (sy := [none, some [(8,9)], some [(6,7)], some [(6,7),(8,9)], some [(4,8),(5,9)], some [(4,8),(5,9),(8,9)], some [(4,8),(5,9),(6,7)], some [(4,8),(5,9),(6,7),(8,9)], none, some [(8,9)], some [(6,7)], some [(6,7),(8,9)], some [(4,8),(5,9)], some [(4,8),(5,9),(8,9)], some [(4,8),(5,9),(6,7)], some [(4,8),(5,9),(6,7),(8,9)]]) (by native_decide)

end Dedekind.M10mod64
