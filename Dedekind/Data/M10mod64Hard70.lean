import Dedekind.Split

/-! Generated file. Certified fixed-point counts modulo `2^30`. -/

namespace Dedekind.M10mod64

def s70 : Gens × ℕ := ([([(0,1)],false), ([(6,7),(8,9)],false), ([(4,5),(8,9)],false), ([(4,6),(5,7)],false), ([(4,7),(5,6)],false)], 726433168)
theorem s70_ok : Nat.card {f : D 10 // ∀ g ∈ s70.1, gEl 10 g • f = f} ≡ s70.2 [MOD modV] :=
  card_fixed_split (sy := [none, some [(8,9)], some [(2,3)], some [(2,3),(8,9)], none, some [(8,9)], some [(2,3)], some [(2,3),(8,9)]]) (by native_decide)

end Dedekind.M10mod64
