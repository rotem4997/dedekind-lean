import Dedekind.Compress

/-! Generated file. Certified fixed-point counts. -/

namespace Dedekind.M10mod32

def r32 : Gens × ℕ := ([([(6,7)],true), ([(4,5)],true), ([(8,9)],false), ([(2,3)],false), ([(0,1)],false)], 13593944320)
theorem r32_ok : Nat.card {f : D 10 // ∀ g ∈ r32.1, gEl 10 g • f = f} = r32.2 :=
  card_fixed_class (sy := [some [(6,7)], some [(4,6),(5,7)], some [(4,5)], some [(2,8),(3,9)], some [(4,5)], some [(4,6),(5,7)], some [(6,7)], some [(0,2),(1,3)], some [(6,7)], some [(0,8),(1,9)], some [(6,7)], some [(4,6),(5,7)], some [(4,5)], some [(0,8),(1,9)], some [(4,5)], some [(2,9),(3,8)], some [(4,5)], some [(0,2),(1,3)], some [(4,5)], some [(4,6),(5,7)], some [(6,7)], some [(0,2),(1,3)], some [(6,7)], none, some [(6,7)], some [(1,3),(0,2)], some [(6,7)], some [(5,7),(4,6)], some [(4,5)], some [(1,3),(0,2)], some [(4,5)], some [(3,8),(2,9)], some [(4,5)], some [(1,9),(0,8)], some [(4,5)], some [(5,7),(4,6)], some [(6,7)], some [(1,9),(0,8)], some [(6,7)], some [(1,3),(0,2)], some [(6,7)], some [(5,7),(4,6)], some [(4,5)], some [(3,9),(2,8)], some [(4,5)], some [(5,7),(4,6)], some [(6,7)]]) (by native_decide)

end Dedekind.M10mod32
