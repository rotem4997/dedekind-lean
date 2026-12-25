import Dedekind.Sym

/-! Generated file. Certified fixed-point counts. -/

namespace Dedekind.M10mod27

def r1 : Gens × ℕ := ([([(1,2),(2,3)],false), ([(1,3),(2,3)],false), ([(4,5),(5,6),(7,8),(8,9)],false), ([(4,6),(5,6),(7,9),(8,9)],false)], 506885470393492)
theorem r1_ok : Nat.card {f : D 10 // ∀ g ∈ r1.1, gEl 10 g • f = f} = r1.2 :=
  card_fixed_sym (sy := [[(2,3)], [(4,5),(5,6)], [(4,7),(5,8),(6,9)], [(5,6),(8,9)], [(4,6),(5,6)]]) (path := false) (piv := pivHigh) (by native_decide)

end Dedekind.M10mod27
