import Dedekind.Compress

/-! Generated file. Certified fixed-point counts. -/

namespace Dedekind.M10mod32

def r1 : Gens × ℕ := ([([(8,9)],false), ([(6,7)],false), ([(6,8),(7,9)],false), ([(6,9),(7,8)],false), ([(4,5)],false), ([(2,3)],false)], 23398287283454452)
theorem r1_ok : Nat.card {f : D 10 // ∀ g ∈ r1.1, gEl 10 g • f = f} = r1.2 :=
  card_fixed_class (sy := [some [(0,1)], some [(2,4),(3,5)], some [(0,1)], none, some [(0,1)], some [(3,5),(2,4)], some [(0,1)]]) (by native_decide)

end Dedekind.M10mod32
