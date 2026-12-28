import Dedekind.Split

/-! Generated file. Certified fixed-point counts modulo `2^30`. -/

namespace Dedekind.M10mod128

def v111 : Gens × ℕ := ([([(4,5),(6,7),(8,9)],true), ([(4,6),(5,7),(8,9)],false), ([(0,1)],false)], 1055530268)
theorem v111_ok : Nat.card {f : D 10 // ∀ g ∈ v111.1, gEl 10 g • f = f} ≡ v111.2 [MOD modV] :=
  card_fixed_split (sy := [none, some [(8,9)], some [(2,3)], some [(4,5),(6,7)], some [(2,3),(8,9)], some [(2,3),(4,5),(6,7)], some [(2,3),(4,7),(5,6)], none, some [(8,9)], some [(2,3)], some [(4,5),(6,7)], some [(2,3),(8,9)], some [(2,3),(4,5),(6,7)], some [(2,3),(4,7),(5,6)]]) (by native_decide)

end Dedekind.M10mod128
