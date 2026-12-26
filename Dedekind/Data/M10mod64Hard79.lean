import Dedekind.Split

/-! Generated file. Certified fixed-point counts modulo `2^30`. -/

namespace Dedekind.M10mod64

def s79 : Gens × ℕ := ([([(0,1)],false), ([(6,7),(8,9)],false), ([(4,5),(8,9)],false), ([(4,6),(5,7),(8,9)],false), ([(4,7),(5,6),(8,9)],false)], 165806580)
theorem s79_ok : Nat.card {f : D 10 // ∀ g ∈ s79.1, gEl 10 g • f = f} ≡ s79.2 [MOD modV] :=
  card_fixed_split (sy := [none, some [(2,3)], none, some [(2,3)]]) (by native_decide)

end Dedekind.M10mod64
