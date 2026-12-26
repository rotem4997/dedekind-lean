import Dedekind.Compress

/-! Generated file. Certified fixed-point counts. -/

namespace Dedekind.M10mod32

def r66 : Gens × ℕ := ([([(8,9)],false), ([(6,7)],false), ([(4,5)],false), ([(2,3)],false), ([(2,4),(3,5),(6,8),(7,9)],true), ([(2,4),(3,5),(6,9),(7,8)],true), ([(2,5),(3,4),(6,8),(7,9)],true), ([(2,5),(3,4),(6,9),(7,8)],true)], 1064460422364)
theorem r66_ok : Nat.card {f : D 10 // ∀ g ∈ r66.1, gEl 10 g • f = f} = r66.2 :=
  card_fixed_class (sy := [some [(0,1)], some [(6,8),(7,9)], some [(0,1)], some [(2,4),(3,5)], some [(0,1)], some [(6,8),(7,9)], some [(0,1)], some [(2,9),(3,8),(4,7),(5,6)], some [(0,1)], some [(2,4),(3,5)], some [(0,1)], some [(6,8),(7,9)], some [(0,1)], some [(2,4),(3,5)], some [(0,1)], none, some [(0,1)], some [(3,5),(2,4)], some [(0,1)], some [(7,9),(6,8)], some [(0,1)], some [(3,5),(2,4)], some [(0,1)], some [(5,6),(4,7),(3,8),(2,9)], some [(0,1)], some [(7,9),(6,8)], some [(0,1)], some [(3,5),(2,4)], some [(0,1)], some [(7,9),(6,8)], some [(0,1)]]) (by native_decide)

end Dedekind.M10mod32
