import Dedekind.Split

/-! Generated file. Certified fixed-point counts modulo `2^30`. -/

namespace Dedekind.M10mod128

def v572 : Gens × ℕ := ([([(0,1)],true), ([(4,6),(5,7),(6,7)],true), ([(4,7),(5,6),(6,7)],true)], 244820816)
theorem v572_ok : Nat.card {f : D 10 // ∀ g ∈ v572.1, gEl 10 g • f = f} ≡ v572.2 [MOD modV] :=
  card_fixed_split (sy := [none, some [(8,9)], some [(6,7)], some [(3,8)], some [(3,9)], some [(2,3)], some [(2,8)], some [(2,9)], some [(3,8),(8,9)], some [(3,9),(8,9)], some [(2,3),(3,8)], some [(2,3),(3,9)], some [(2,8),(3,8)], some [(2,8),(8,9)], some [(2,9),(3,9)], some [(2,9),(8,9)], some [(6,7),(8,9)], some [(4,6),(5,7)], some [(3,8),(6,7)], some [(3,9),(6,7)], some [(2,3),(8,9)], some [(2,3),(6,7)], some [(2,3),(3,8),(8,9)], some [(2,3),(3,9),(8,9)], some [(2,8),(3,8),(8,9)], some [(2,8),(6,7)], some [(2,8),(3,9)], some [(2,8),(3,9),(8,9)], some [(2,9),(3,9),(8,9)], some [(2,9),(6,7)], some [(2,9),(3,8),(8,9)], some [(2,9),(3,8)], some [(0,1),(8,9)], some [(0,1),(3,8)], some [(0,1),(3,9)], some [(0,1),(2,3)], some [(0,1),(2,8)], some [(0,1),(2,9)], some [(3,8),(6,7),(8,9)], some [(3,9),(6,7),(8,9)]]) (by native_decide)

def v791 : Gens × ℕ := ([([(2,3),(8,9)],true), ([(0,1),(8,9)],true), ([(0,2),(1,3),(4,5),(8,9)],false), ([(0,3),(1,2),(4,5),(8,9)],false)], 3846096)
theorem v791_ok : Nat.card {f : D 10 // ∀ g ∈ v791.1, gEl 10 g • f = f} ≡ v791.2 [MOD modV] :=
  card_fixed_split (sy := [none, some [(8,9)], some [(6,7)], some [(4,5)], some [(2,3)], some [(6,7),(8,9)], some [(4,5),(8,9)], some [(4,5),(6,7)], some [(2,3),(6,7)], some [(2,3),(4,5)], some [(0,2),(1,3),(2,3)], some [(4,5),(6,7),(8,9)], some [(2,3),(6,7),(8,9)], some [(2,3),(4,5),(6,7)], some [(0,2),(1,3),(2,3),(6,7)]]) (by native_decide)

def v933 : Gens × ℕ := ([([(2,3),(4,5),(6,7)],true), ([(0,1),(4,5),(6,7)],true), ([(0,2),(1,3),(4,5),(8,9)],false), ([(0,3),(1,2),(4,5),(8,9)],false)], 973993300)
theorem v933_ok : Nat.card {f : D 10 // ∀ g ∈ v933.1, gEl 10 g • f = f} ≡ v933.2 [MOD modV] :=
  card_fixed_split (sy := [none, some [(8,9)], some [(6,7)], some [(4,5)], some [(2,3)], some [(6,7),(8,9)], some [(4,5),(8,9)], some [(4,5),(6,7)], some [(2,3),(8,9)], some [(2,3),(6,7)], some [(2,3),(4,5)], some [(0,2),(1,3),(2,3)], some [(4,5),(6,7),(8,9)], some [(2,3),(6,7),(8,9)], some [(0,2),(1,3),(2,3),(6,7)]]) (by native_decide)

end Dedekind.M10mod128
