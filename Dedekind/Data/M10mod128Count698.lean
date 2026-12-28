import Dedekind.Split

/-! Generated file. Certified fixed-point counts modulo `2^30`. -/

namespace Dedekind.M10mod128

def v698 : Gens × ℕ := ([([(2,3),(4,5),(6,7)],false), ([(0,1),(2,3),(6,7)],false), ([(0,4),(1,5),(2,6),(3,7),(8,9)],false), ([(0,5),(1,4),(2,6),(3,7),(8,9)],false)], 656414932)
theorem v698_ok : Nat.card {f : D 10 // ∀ g ∈ v698.1, gEl 10 g • f = f} ≡ v698.2 [MOD modV] :=
  card_fixed_split (sy := [none, some [(8,9)], some [(4,5)], some [(4,5),(8,9)], some [(2,6),(3,7)], some [(2,7),(3,6)], some [(0,4),(1,5)], some [(0,4),(1,5),(4,5)], none, some [(8,9)], some [(4,5)], some [(4,5),(8,9)], some [(2,6),(3,7)], some [(2,7),(3,6)], some [(0,4),(1,5)], some [(0,4),(1,5),(4,5)]]) (by native_decide)

end Dedekind.M10mod128
