import Dedekind.Compress

/-! Generated file. Certified fixed-point counts. -/

namespace Dedekind.M10mod32

def r20 : Gens × ℕ := ([([],true), ([(6,7)],false), ([(4,5)],false), ([(2,3)],false), ([(0,1)],false)], 1456439996540)
theorem r20_ok : Nat.card {f : D 10 // ∀ g ∈ r20.1, gEl 10 g • f = f} = r20.2 :=
  card_fixed_class (sy := [some [(8,9)], some [(4,6),(5,7)], some [(8,9)], some [(2,4),(3,5)], some [(8,9)], some [(2,6),(3,7)], some [(8,9)], some [(4,6),(5,7)], some [(8,9)], some [(2,4),(3,5)], some [(8,9)], some [(0,3),(1,2)], some [(8,9)], some [(0,7),(1,6)], some [(8,9)], some [(4,6),(5,7)], some [(8,9)], some [(0,4),(1,5)], some [(8,9)], some [(0,6),(1,7)], some [(8,9)], some [(4,6),(5,7)], some [(8,9)], some [(2,4),(3,5)], some [(8,9)], some [(0,7),(1,6)], some [(8,9)], some [(2,6),(3,7)], some [(8,9)], some [(0,2),(1,3)], some [(8,9)], some [(0,6),(1,7)], some [(8,9)], some [(2,6),(3,7)], some [(8,9)], some [(4,6),(5,7)], some [(8,9)], some [(0,4),(1,5)], some [(8,9)], some [(2,4),(3,5)], some [(8,9)], some [(0,2),(1,3)], some [(8,9)], some [(0,4),(1,5)], some [(8,9)], some [(2,4),(3,5)], some [(8,9)], none, some [(8,9)], some [(3,5),(2,4)], some [(8,9)], some [(1,5),(0,4)], some [(8,9)], some [(1,3),(0,2)], some [(8,9)], some [(3,5),(2,4)], some [(8,9)], some [(1,5),(0,4)], some [(8,9)], some [(5,7),(4,6)], some [(8,9)], some [(3,7),(2,6)], some [(8,9)], some [(1,7),(0,6)], some [(8,9)], some [(1,3),(0,2)], some [(8,9)], some [(3,7),(2,6)], some [(8,9)], some [(1,6),(0,7)], some [(8,9)], some [(3,5),(2,4)], some [(8,9)], some [(5,7),(4,6)], some [(8,9)], some [(1,7),(0,6)], some [(8,9)], some [(1,5),(0,4)], some [(8,9)], some [(5,7),(4,6)], some [(8,9)], some [(1,6),(0,7)], some [(8,9)], some [(1,2),(0,3)], some [(8,9)], some [(3,5),(2,4)], some [(8,9)], some [(5,7),(4,6)], some [(8,9)], some [(3,7),(2,6)], some [(8,9)], some [(3,5),(2,4)], some [(8,9)], some [(5,7),(4,6)], some [(8,9)]]) (by native_decide)

end Dedekind.M10mod32
