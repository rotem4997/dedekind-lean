import Dedekind.Split

/-! Generated file. Certified fixed-point counts modulo `2^30`. -/

namespace Dedekind.M10mod128

def v717 : Gens × ℕ := ([([(2,3),(4,5),(6,7)],false), ([(0,1),(2,3),(6,7)],false), ([(0,4),(1,5),(2,6),(3,7)],true), ([(0,5),(1,4),(2,6),(3,7)],true)], 830822304)
theorem v717_ok : Nat.card {f : D 10 // ∀ g ∈ v717.1, gEl 10 g • f = f} ≡ v717.2 [MOD modV] :=
  card_fixed_split (sy := [none, some [(8,9)], some [(4,5)], some [(4,5),(8,9)], some [(2,6),(3,7)], some [(2,7),(3,6)], some [(0,4),(1,5)], some [(0,4),(1,5),(4,5)], some [(2,6),(3,7),(8,9)], some [(2,7),(3,6),(8,9)], some [(0,4),(1,5),(8,9)], some [(0,4),(1,5),(4,5),(8,9)], some [(0,4),(1,5),(2,6),(3,7),(4,5)], some [(0,4),(1,5),(2,6),(3,7),(8,9)], some [(0,4),(1,5),(2,6),(3,7),(4,5),(8,9)]]) (by native_decide)

def v987 : Gens × ℕ := ([([(2,3),(4,7),(5,6)],false), ([(0,1),(4,6),(5,7)],false), ([(0,2),(1,3),(4,5),(8,9)],false), ([(0,3),(1,2),(6,7),(8,9)],false)], 486179032)
theorem v987_ok : Nat.card {f : D 10 // ∀ g ∈ v987.1, gEl 10 g • f = f} ≡ v987.2 [MOD modV] :=
  card_fixed_split (sy := [none, some [(8,9)], some [(4,5),(6,7)], some [(4,5),(6,7),(8,9)]]) (by native_decide)

end Dedekind.M10mod128
