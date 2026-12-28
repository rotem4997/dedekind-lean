import Dedekind.Split

/-! Generated file. Certified fixed-point counts modulo `2^30`. -/

namespace Dedekind.M10mod128

def v442 : Gens × ℕ := ([([(2,3),(4,5),(6,7),(8,9)],false), ([(0,1),(2,3),(6,7),(8,9)],false), ([(0,4),(1,5),(2,6),(3,7),(4,5)],false), ([(0,5),(1,4),(2,6),(3,7),(4,5)],false)], 858178748)
theorem v442_ok : Nat.card {f : D 10 // ∀ g ∈ v442.1, gEl 10 g • f = f} ≡ v442.2 [MOD modV] :=
  card_fixed_split (sy := [none, some [(8,9)], some [(4,5)], some [(4,5),(8,9)], some [(2,6),(3,7)], some [(2,7),(3,6)], some [(0,4),(1,5)], some [(2,6),(3,7),(8,9)]]) (by native_decide)

def v513 : Gens × ℕ := ([([(2,3),(4,7),(5,6)],false), ([(4,6),(5,7),(8,9)],true), ([(0,1),(4,6),(5,7)],true)], 204223088)
theorem v513_ok : Nat.card {f : D 10 // ∀ g ∈ v513.1, gEl 10 g • f = f} ≡ v513.2 [MOD modV] :=
  card_fixed_split (sy := [none, some [(8,9)], some [(2,3)], some [(4,5),(6,7)], some [(4,6),(5,7)], some [(2,3),(8,9)], some [(0,8),(1,9)], some [(0,8),(1,9),(8,9)], some [(4,5),(6,7),(8,9)], some [(0,8),(1,9),(2,3)], some [(0,8),(1,9),(2,3),(8,9)], some [(0,8),(1,9),(4,5),(6,7)], some [(0,8),(1,9),(4,5),(6,7),(8,9)], some [(0,8),(1,9),(4,6),(5,7)], some [(0,8),(1,9),(4,6),(5,7),(8,9)]]) (by native_decide)

end Dedekind.M10mod128
