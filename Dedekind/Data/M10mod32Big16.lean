import Dedekind.Compress

/-! Generated file. Certified fixed-point counts. -/

namespace Dedekind.M10mod32

def r7 : Gens × ℕ := ([([(4,5)],false), ([(2,3)],false), ([(2,4),(3,5)],false), ([(2,5),(3,4)],false), ([(6,7),(8,9)],false), ([(6,8),(7,9)],false), ([(6,9),(7,8)],false)], 12136657449596)
theorem r7_ok : Nat.card {f : D 10 // ∀ g ∈ r7.1, gEl 10 g • f = f} = r7.2 :=
  card_fixed_class (sy := [some [(0,1)], some [(8,9)], some [(0,1)], some [(7,8)], some [(7,9)], some [(0,1)], some [(7,9)], some [(6,7)], some [(7,8)], some [(0,1)], some [(7,8)], none, some [(7,8)], some [(0,1)], some [(7,8)], some [(6,7)], some [(7,9)], some [(0,1)], some [(7,9)], some [(7,8)], some [(0,1)], some [(8,9)], some [(0,1)]]) (by native_decide)

end Dedekind.M10mod32
