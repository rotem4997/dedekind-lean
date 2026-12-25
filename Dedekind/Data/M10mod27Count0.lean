import Dedekind.Sym

/-! Generated file. Certified fixed-point counts. -/

namespace Dedekind.M10mod27

def r0 : Gens × ℕ := ([([(4,5),(5,6)],false), ([(4,6),(5,6)],false), ([(7,8),(8,9)],false), ([(7,9),(8,9)],false)], 25861677069383652640)
theorem r0_ok : Nat.card {f : D 10 // ∀ g ∈ r0.1, gEl 10 g • f = f} = r0.2 :=
  card_fixed_sym (sy := [[(0,1)], [(1,2)], [(2,3)], [(4,7),(5,8),(6,9)], [(5,6)], [(8,9)]]) (path := false) (piv := pivHigh) (by native_decide)

end Dedekind.M10mod27
