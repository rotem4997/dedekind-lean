import Dedekind.Split

/-! Generated file. Certified fixed-point counts modulo `2^30`. -/

namespace Dedekind.M10mod64

def s8 : Gens × ℕ := ([([(4,5)],false), ([(0,1)],false), ([(0,4),(1,5),(2,6),(3,7)],false), ([(0,4),(1,5),(2,7),(3,6)],false), ([(0,5),(1,4),(2,6),(3,7)],false), ([(0,5),(1,4),(2,7),(3,6)],false)], 1832212)
theorem s8_ok : Nat.card {f : D 10 // ∀ g ∈ s8.1, gEl 10 g • f = f} ≡ s8.2 [MOD modV] :=
  card_fixed_split (sy := [none, some [(8,9)], some [(6,7)], some [(6,7),(8,9)], some [(2,6),(3,7)]]) (by native_decide)

end Dedekind.M10mod64
