import Dedekind.Link

/-! Generated file. Certified fixed-point counts. -/

namespace Dedekind.M10mod16

def r1 : Gens × ℕ := ([([(6,7)],false), ([(6,8),(7,9)],false), ([(4,5)],false), ([(0,1)],false), ([(2,3)],false)], 1968185215968)
theorem r1_ok : Nat.card {f : D 10 // ∀ g ∈ r1.1, gEl 10 g • f = f} = r1.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

end Dedekind.M10mod16
