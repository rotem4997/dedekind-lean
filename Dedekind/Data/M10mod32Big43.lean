import Dedekind.Compress

/-! Generated file. Certified fixed-point counts. -/

namespace Dedekind.M10mod32

def r29 : Gens × ℕ := ([([(6,7),(8,9)],false), ([(6,8),(7,9)],false), ([(6,9),(7,8)],false), ([(4,5)],false), ([(2,3)],false), ([(0,1)],false)], 393829689508088)
theorem r29_ok : Nat.card {f : D 10 // ∀ g ∈ r29.1, gEl 10 g • f = f} = r29.2 :=
  card_fixed_class (sy := [some [(8,9)], some [(7,8)], some [(7,9)], some [(8,9)], some [(7,8)], some [(2,4),(3,5)], some [(7,9)], some [(8,9)], some [(7,8)], some [(7,9)], some [(8,9)], some [(0,3),(1,2)], some [(7,9)], some [(8,9)], some [(7,8)], some [(7,9)], some [(8,9)], some [(0,4),(1,5)], some [(7,9)], some [(8,9)], some [(7,8)], some [(7,9)], some [(8,9)], some [(2,4),(3,5)], some [(7,9)], some [(8,9)], some [(7,8)], some [(7,9)], some [(8,9)], some [(0,2),(1,3)], some [(7,9)], some [(8,9)], some [(7,8)], some [(7,9)], some [(8,9)], none, some [(8,9)], some [(7,9)], some [(7,8)], some [(8,9)], some [(7,9)], some [(1,3),(0,2)], some [(8,9)], some [(7,9)], some [(7,8)], some [(8,9)], some [(7,9)], some [(3,5),(2,4)], some [(8,9)], some [(7,9)], some [(7,8)], some [(8,9)], some [(7,9)], some [(1,5),(0,4)], some [(8,9)], some [(7,9)], some [(7,8)], some [(8,9)], some [(7,9)], some [(1,2),(0,3)], some [(8,9)], some [(7,9)], some [(7,8)], some [(8,9)], some [(7,9)], some [(3,5),(2,4)], some [(7,8)], some [(8,9)], some [(7,9)], some [(7,8)], some [(8,9)]]) (by native_decide)

end Dedekind.M10mod32
