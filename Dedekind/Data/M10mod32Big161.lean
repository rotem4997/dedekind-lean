import Dedekind.Compress

/-! Generated file. Certified fixed-point counts. -/

namespace Dedekind.M10mod32

def r96 : Gens × ℕ := ([([(0,1)],false), ([(6,8),(7,9)],false), ([(6,9),(7,8)],false), ([(4,5),(8,9)],false), ([(4,5),(6,7)],false), ([(2,3),(8,9)],false), ([(2,3),(6,7)],false)], 3911808560816)
theorem r96_ok : Nat.card {f : D 10 // ∀ g ∈ r96.1, gEl 10 g • f = f} = r96.2 :=
  card_fixed_class (sy := [some [(8,9)], some [(2,4),(3,5)], some [(2,3)], none, some [(2,3)], some [(3,5),(2,4)], some [(8,9)]]) (by native_decide)

end Dedekind.M10mod32
