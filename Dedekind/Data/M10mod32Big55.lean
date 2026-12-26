import Dedekind.Compress

/-! Generated file. Certified fixed-point counts. -/

namespace Dedekind.M10mod32

def r37 : Gens × ℕ := ([([(6,8),(7,9)],false), ([(6,9),(7,8)],false), ([(4,5)],false), ([(0,1)],false), ([(2,3),(8,9)],false), ([(2,3),(6,7)],false)], 12893458572468)
theorem r37_ok : Nat.card {f : D 10 // ∀ g ∈ r37.1, gEl 10 g • f = f} = r37.2 :=
  card_fixed_class (sy := [some [(8,9)], some [(0,5),(1,4)], some [(8,9)], none, some [(8,9)], some [(1,4),(0,5)], some [(8,9)]]) (by native_decide)

end Dedekind.M10mod32
