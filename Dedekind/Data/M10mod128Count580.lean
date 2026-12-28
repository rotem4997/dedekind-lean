import Dedekind.Split

/-! Generated file. Certified fixed-point counts modulo `2^30`. -/

namespace Dedekind.M10mod128

def v580 : Gens × ℕ := ([([(0,1)],true), ([(4,6),(5,7),(6,7),(8,9)],false), ([(4,7),(5,6),(6,7),(8,9)],false)], 583081684)
theorem v580_ok : Nat.card {f : D 10 // ∀ g ∈ v580.1, gEl 10 g • f = f} ≡ v580.2 [MOD modV] :=
  card_fixed_split (sy := [none, some [(8,9)], some [(6,7)], some [(2,3)], some [(6,7),(8,9)], some [(2,3),(8,9)], some [(2,3),(6,7)], some [(0,1),(8,9)], some [(0,1),(6,7)], some [(0,1),(2,3)], some [(2,3),(6,7),(8,9)], some [(0,1),(6,7),(8,9)], some [(0,1),(2,3),(8,9)], some [(0,1),(2,3),(6,7)], some [(0,1),(2,3),(6,7),(8,9)]]) (by native_decide)

def v653 : Gens × ℕ := ([([(4,5),(6,7),(8,9)],false), ([(0,1),(2,3),(6,7)],true), ([(0,3),(1,2),(4,5)],true)], 443190816)
theorem v653_ok : Nat.card {f : D 10 // ∀ g ∈ v653.1, gEl 10 g • f = f} ≡ v653.2 [MOD modV] :=
  card_fixed_split (sy := [none, some [(8,9)], some [(6,7)], some [(4,5)], some [(0,1),(2,3)], some [(0,3),(1,2)], some [(1,3),(4,6),(5,7)], some [(1,3),(4,6),(5,7),(6,7)], some [(1,3),(4,7),(5,6),(6,7)], some [(1,3),(4,7),(5,6)], some [(0,1),(2,3),(4,5)], some [(0,1),(1,2),(2,3),(4,6),(5,7)], some [(0,1),(1,2),(2,3),(4,6),(5,7),(6,7)], some [(0,1),(1,2),(2,3),(4,7),(5,6),(6,7)], some [(0,1),(1,2),(2,3),(4,7),(5,6)]]) (by native_decide)

def v764 : Gens × ℕ := ([([(2,3),(4,5)],true), ([(0,1),(4,5)],true), ([(0,2),(1,3),(4,5),(8,9)],true), ([(0,3),(1,2),(4,5),(8,9)],true)], 174203328)
theorem v764_ok : Nat.card {f : D 10 // ∀ g ∈ v764.1, gEl 10 g • f = f} ≡ v764.2 [MOD modV] :=
  card_fixed_split (sy := [none, some [(8,9)], some [(6,7)], some [(4,5)], some [(2,3)], some [(6,7),(8,9)], some [(4,5),(8,9)], some [(4,5),(6,7)], some [(2,3),(8,9)], some [(2,3),(6,7)], some [(4,5),(6,7),(8,9)], some [(2,3),(6,7),(8,9)], some [(2,3),(4,5),(8,9)], some [(2,3),(4,5),(6,7)], some [(2,3),(4,5),(6,7),(8,9)]]) (by native_decide)

end Dedekind.M10mod128
