import Dedekind.Compress

/-! Generated file. Certified fixed-point counts. -/

namespace Dedekind.M10mod32

def r28 : Gens × ℕ := ([([(8,9)],false), ([(6,7)],false), ([(4,5)],false), ([(0,1)],false), ([(2,3),(6,8),(7,9)],false), ([(2,3),(6,9),(7,8)],false)], 227582008368260)
theorem r28_ok : Nat.card {f : D 10 // ∀ g ∈ r28.1, gEl 10 g • f = f} = r28.2 :=
  card_fixed_class (sy := [some [(2,3)], some [(0,5),(1,4)], some [(2,3)], none, some [(2,3)], some [(1,4),(0,5)], some [(2,3)]]) (by native_decide)

end Dedekind.M10mod32
