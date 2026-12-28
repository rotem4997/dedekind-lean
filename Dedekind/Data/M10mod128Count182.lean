import Dedekind.Split

/-! Generated file. Certified fixed-point counts modulo `2^30`. -/

namespace Dedekind.M10mod128

def v182 : Gens × ℕ := ([([(8,9)],true), ([(0,1),(2,3),(4,5)],false), ([(0,3),(1,2),(4,5)],false)], 563064820)
theorem v182_ok : Nat.card {f : D 10 // ∀ g ∈ v182.1, gEl 10 g • f = f} ≡ v182.2 [MOD modV] :=
  card_fixed_split (sy := [none, some [(6,7)], some [(4,5)], some [(1,3)], some [(6,7),(8,9)], some [(4,5),(8,9)], some [(4,5),(6,7)], some [(1,3),(8,9)], some [(1,3),(6,7)], some [(1,3),(4,5)], some [(4,5),(6,7),(8,9)], some [(1,3),(6,7),(8,9)], some [(1,3),(4,5),(8,9)], some [(1,3),(4,5),(6,7)], some [(1,3),(4,5),(6,7),(8,9)]]) (by native_decide)

def v642 : Gens × ℕ := ([([(4,5),(6,7),(8,9)],true), ([(0,2),(1,3),(8,9)],false), ([(0,3),(1,2),(4,5)],false)], 938997904)
theorem v642_ok : Nat.card {f : D 10 // ∀ g ∈ v642.1, gEl 10 g • f = f} ≡ v642.2 [MOD modV] :=
  card_fixed_split (sy := [none, some [(8,9)], some [(6,7)], some [(4,5)], some [(6,7),(8,9)], some [(4,5),(8,9)], some [(4,5),(6,7)], some [(2,3),(4,8),(5,9)], some [(2,3),(4,8),(5,9),(8,9)], some [(2,3),(4,9),(5,8),(8,9)], some [(2,3),(4,9),(5,8)], some [(2,3),(4,8),(5,9),(6,7)], some [(2,3),(4,8),(5,9),(6,7),(8,9)], some [(2,3),(4,9),(5,8),(6,7),(8,9)], some [(2,3),(4,9),(5,8),(6,7)]]) (by native_decide)

end Dedekind.M10mod128
