import Dedekind.Compress

/-! Generated file. Certified fixed-point counts. -/

namespace Dedekind.M10mod32

def r30 : Gens × ℕ := ([([(4,5)],false), ([(8,9)],false), ([(6,7)],false), ([(2,3),(6,8),(7,9)],false), ([(2,3),(6,9),(7,8)],false), ([(0,1),(6,8),(7,9)],false), ([(0,1),(6,9),(7,8)],false)], 11383319161384)
theorem r30_ok : Nat.card {f : D 10 // ∀ g ∈ r30.1, gEl 10 g • f = f} = r30.2 :=
  card_fixed_class (sy := [some [(0,1)], some [(0,2),(1,3)], some [(0,1)], none, some [(0,1)], some [(1,3),(0,2)], some [(0,1)]]) (by native_decide)

end Dedekind.M10mod32
