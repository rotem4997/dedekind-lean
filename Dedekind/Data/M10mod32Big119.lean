import Dedekind.Compress

/-! Generated file. Certified fixed-point counts. -/

namespace Dedekind.M10mod32

def r73 : Gens × ℕ := ([([(0,1)],false), ([(8,9)],true), ([(6,7)],true), ([(4,5)],true), ([(2,3)],true)], 1602040320)
theorem r73_ok : Nat.card {f : D 10 // ∀ g ∈ r73.1, gEl 10 g • f = f} = r73.2 :=
  card_fixed_class (sy := [some [(4,5)], some [(6,8),(7,9)], some [(6,7)], some [(4,6),(5,7)], some [(4,5)], some [(4,8),(5,9)], some [(8,9)], some [(6,8),(7,9)], some [(6,7)], some [(4,6),(5,7)], some [(4,5)], some [(2,4),(3,5)], some [(2,3)], some [(2,8),(3,9)], some [(8,9)], some [(6,8),(7,9)], some [(6,7)], some [(2,6),(3,7)], some [(2,3)], some [(2,8),(3,9)], some [(8,9)], some [(6,8),(7,9)], some [(6,7)], some [(4,6),(5,7)], some [(4,5)], some [(2,8),(3,9)], some [(4,5)], some [(4,8),(5,9)], some [(8,9)], some [(2,4),(3,5)], some [(8,9)], some [(2,8),(3,9)], some [(2,3)], some [(4,8),(5,9)], some [(2,3)], some [(6,8),(7,9)], some [(2,3)], some [(2,6),(3,7)], some [(6,7)], some [(4,6),(5,7)], some [(4,5)], some [(2,4),(3,5)], some [(2,3)], some [(2,6),(3,7)], some [(6,7)], some [(4,6),(5,7)], some [(4,5)], none, some [(4,5)], some [(5,7),(4,6)], some [(6,7)], some [(3,7),(2,6)], some [(2,3)], some [(3,5),(2,4)], some [(4,5)], some [(5,7),(4,6)], some [(6,7)], some [(3,7),(2,6)], some [(2,3)], some [(7,9),(6,8)], some [(2,3)], some [(5,9),(4,8)], some [(2,3)], some [(3,9),(2,8)], some [(8,9)], some [(3,5),(2,4)], some [(8,9)], some [(5,9),(4,8)], some [(4,5)], some [(3,9),(2,8)], some [(4,5)], some [(5,7),(4,6)], some [(6,7)], some [(7,9),(6,8)], some [(8,9)], some [(3,9),(2,8)], some [(2,3)], some [(3,7),(2,6)], some [(6,7)], some [(7,9),(6,8)], some [(8,9)], some [(3,9),(2,8)], some [(2,3)], some [(3,5),(2,4)], some [(4,5)], some [(5,7),(4,6)], some [(6,7)], some [(7,9),(6,8)], some [(8,9)], some [(5,9),(4,8)], some [(4,5)], some [(5,7),(4,6)], some [(6,7)], some [(7,9),(6,8)], some [(4,5)]]) (by native_decide)

end Dedekind.M10mod32
