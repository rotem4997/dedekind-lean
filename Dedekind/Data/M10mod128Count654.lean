import Dedekind.Split

/-! Generated file. Certified fixed-point counts modulo `2^30`. -/

namespace Dedekind.M10mod128

def v654 : Gens × ℕ := ([([(2,3),(8,9)],true), ([(0,1),(8,9)],true), ([(0,2),(1,3)],true), ([(0,3),(1,2)],true)], 371469808)
theorem v654_ok : Nat.card {f : D 10 // ∀ g ∈ v654.1, gEl 10 g • f = f} ≡ v654.2 [MOD modV] :=
  card_fixed_split (sy := [none, some [(8,9)], some [(6,7)], some [(5,6)], some [(5,7)], some [(4,5)], some [(4,6)], some [(4,7)], some [(2,3)], some [(5,6),(6,7)], some [(5,7),(6,7)], some [(4,5),(5,6)], some [(4,5),(5,7)], some [(4,6),(5,6)], some [(4,6),(6,7)], some [(4,7),(5,7)], some [(4,7),(6,7)], some [(6,7),(8,9)], some [(5,6),(8,9)], some [(5,7),(8,9)], some [(4,5),(8,9)], some [(4,5),(6,7)], some [(4,5),(5,6),(6,7)], some [(4,5),(5,7),(6,7)], some [(4,6),(5,6),(6,7)], some [(4,6),(8,9)], some [(4,6),(5,7)], some [(4,6),(5,7),(6,7)], some [(4,7),(5,7),(6,7)], some [(4,7),(8,9)], some [(4,7),(5,6),(6,7)], some [(4,7),(5,6)], some [(2,3),(6,7)], some [(2,3),(5,6)], some [(2,3),(5,7)], some [(2,3),(4,5)], some [(2,3),(4,6)], some [(2,3),(4,7)], some [(5,6),(6,7),(8,9)], some [(5,7),(6,7),(8,9)]]) (by native_decide)

def v767 : Gens × ℕ := ([([(4,5),(8,9)],true), ([(0,2),(1,3),(2,3),(8,9)],false), ([(0,3),(1,2),(2,3),(8,9)],false)], 953535312)
theorem v767_ok : Nat.card {f : D 10 // ∀ g ∈ v767.1, gEl 10 g • f = f} ≡ v767.2 [MOD modV] :=
  card_fixed_split (sy := [none, some [(8,9)], some [(6,7)], some [(4,5)], some [(2,3)], some [(6,7),(8,9)], some [(4,5),(6,7)], some [(2,3),(8,9)], some [(2,3),(6,7)], some [(2,3),(4,5)], some [(4,5),(6,7),(8,9)], some [(2,3),(6,7),(8,9)], some [(2,3),(4,5),(8,9)], some [(2,3),(4,5),(6,7)], some [(2,3),(4,5),(6,7),(8,9)]]) (by native_decide)

end Dedekind.M10mod128
