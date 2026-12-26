import Dedekind.Split

/-! Generated file. Certified fixed-point counts modulo `2^30`. -/

namespace Dedekind.M10mod64

def s86 : Gens × ℕ := ([([(0,1)],false), ([(6,7),(8,9)],false), ([(4,5),(8,9)],false), ([(2,3),(4,6),(5,7),(8,9)],false), ([(2,3),(4,7),(5,6),(8,9)],false)], 973867708)
theorem s86_ok : Nat.card {f : D 10 // ∀ g ∈ s86.1, gEl 10 g • f = f} ≡ s86.2 [MOD modV] :=
  card_fixed_split (sy := [none, some [(8,9)], some [(2,3)], some [(4,6),(5,7)], none, some [(8,9)], some [(2,3)], some [(4,6),(5,7)]]) (by native_decide)

end Dedekind.M10mod64
