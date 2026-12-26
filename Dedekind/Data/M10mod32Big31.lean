import Dedekind.Compress

/-! Generated file. Certified fixed-point counts. -/

namespace Dedekind.M10mod32

def r17 : Gens × ℕ := ([([(8,9)],false), ([(6,7)],false), ([(4,5)],false), ([(2,3)],false), ([(2,4),(3,5),(6,8),(7,9)],false), ([(2,4),(3,5),(6,9),(7,8)],false), ([(2,5),(3,4),(6,8),(7,9)],false), ([(2,5),(3,4),(6,9),(7,8)],false)], 56941419195380)
theorem r17_ok : Nat.card {f : D 10 // ∀ g ∈ r17.1, gEl 10 g • f = f} = r17.2 :=
  card_fixed_class (sy := [some [(0,1)], some [(6,8),(7,9)], some [(0,1)], some [(2,9),(3,8),(4,6),(5,7)], some [(0,1)], some [(2,4),(3,5)], some [(0,1)], none, some [(0,1)], some [(3,5),(2,4)], some [(0,1)], some [(5,7),(4,6),(3,8),(2,9)], some [(0,1)], some [(7,9),(6,8)], some [(0,1)]]) (by native_decide)

end Dedekind.M10mod32
