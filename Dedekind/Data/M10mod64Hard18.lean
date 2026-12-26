import Dedekind.Split

/-! Generated file. Certified fixed-point counts modulo `2^30`. -/

namespace Dedekind.M10mod64

def s18 : Gens × ℕ := ([([(8,9)],false), ([(2,3)],false), ([(0,1)],false), ([(0,2),(1,3),(4,5)],true), ([(0,3),(1,2),(4,5)],true)], 1029417868)
theorem s18_ok : Nat.card {f : D 10 // ∀ g ∈ s18.1, gEl 10 g • f = f} ≡ s18.2 [MOD modV] :=
  card_fixed_split (sy := [none, some [(6,7)], some [(4,5)], some [(4,5),(6,7)], some [(0,2),(1,3)], some [(0,2),(1,3),(6,7)], some [(0,2),(1,3),(4,5),(6,7)], none, some [(6,7)], some [(4,5)], some [(4,5),(6,7)], some [(0,2),(1,3)], some [(0,2),(1,3),(6,7)], some [(0,2),(1,3),(4,5),(6,7)]]) (by native_decide)

end Dedekind.M10mod64
