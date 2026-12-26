import Dedekind.Compress

/-! Generated file. Certified fixed-point counts. -/

namespace Dedekind.M10mod32

def r24 : Gens × ℕ := ([([(8,9)],false), ([(0,1)],false), ([(4,5),(6,7)],true), ([(2,3),(6,7)],true), ([(2,3),(4,5)],true)], 2896581036)
theorem r24_ok : Nat.card {f : D 10 // ∀ g ∈ r24.1, gEl 10 g • f = f} = r24.2 :=
  card_fixed_class (sy := [some [(6,7)], some [(4,6),(5,7)], some [(4,5)], some [(2,4),(3,5)], some [(2,3)], some [(2,6),(3,7)], some [(6,7)], some [(4,6),(5,7)], some [(4,5)], some [(2,4),(3,5)], some [(2,3)], some [(0,8),(1,9)], some [(2,3)], some [(2,6),(3,7)], some [(6,7)], some [(4,6),(5,7)], some [(4,5)], some [(2,4),(3,5)], some [(2,3)], some [(2,6),(3,7)], some [(6,7)], some [(4,6),(5,7)], some [(4,5)], none, some [(4,5)], some [(5,7),(4,6)], some [(6,7)], some [(3,7),(2,6)], some [(2,3)], some [(3,5),(2,4)], some [(4,5)], some [(5,7),(4,6)], some [(6,7)], some [(3,7),(2,6)], some [(2,3)], some [(1,9),(0,8)], some [(2,3)], some [(3,5),(2,4)], some [(4,5)], some [(5,7),(4,6)], some [(6,7)], some [(3,7),(2,6)], some [(2,3)], some [(3,5),(2,4)], some [(4,5)], some [(5,7),(4,6)], some [(6,7)]]) (by native_decide)

end Dedekind.M10mod32
