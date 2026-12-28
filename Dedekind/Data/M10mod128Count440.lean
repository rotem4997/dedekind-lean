import Dedekind.Split

/-! Generated file. Certified fixed-point counts modulo `2^30`. -/

namespace Dedekind.M10mod128

def v440 : Gens × ℕ := ([([(4,5)],true), ([(0,1)],true), ([(0,4),(1,5),(2,6),(3,7)],true), ([(0,5),(1,4),(2,6),(3,7)],true)], 941750024)
theorem v440_ok : Nat.card {f : D 10 // ∀ g ∈ v440.1, gEl 10 g • f = f} ≡ v440.2 [MOD modV] :=
  card_fixed_split (sy := [none, some [(8,9)], some [(3,7)], some [(2,6)], some [(4,5),(8,9)], some [(3,7),(8,9)], some [(3,7),(4,5)], some [(2,3),(6,7)], some [(2,3),(3,6),(6,7)], some [(2,6),(8,9)], some [(2,6),(4,5)], some [(2,6),(3,7)], some [(2,7),(3,7),(6,7)], some [(2,7),(3,6)], some [(0,4),(1,5)], some [(3,7),(4,5),(8,9)], some [(2,3),(6,7),(8,9)], some [(2,3),(4,5),(6,7)], some [(2,3),(3,6),(6,7),(8,9)], some [(2,3),(3,6),(4,5),(6,7)], some [(2,6),(4,5),(8,9)], some [(2,6),(3,7),(8,9)], some [(2,7),(3,7),(6,7),(8,9)], some [(2,7),(3,7),(4,5),(6,7)], some [(2,7),(3,6),(8,9)], some [(2,7),(3,6),(4,5)], some [(0,4),(1,5),(8,9)], some [(2,3),(4,5),(6,7),(8,9)], some [(2,3),(3,6),(4,5),(6,7),(8,9)], some [(2,7),(3,7),(4,5),(6,7),(8,9)], some [(2,7),(3,6),(4,5),(8,9)]]) (by native_decide)

def v444 : Gens × ℕ := ([([(2,3),(6,7),(8,9)],false), ([(0,4),(1,5),(2,6),(3,7),(4,5)],false), ([(0,5),(1,4),(2,6),(3,7),(4,5)],false)], 369160932)
theorem v444_ok : Nat.card {f : D 10 // ∀ g ∈ v444.1, gEl 10 g • f = f} ≡ v444.2 [MOD modV] :=
  card_fixed_split (sy := [none, some [(8,9)], some [(4,5)], some [(4,5),(8,9)], some [(2,6),(3,7)], some [(2,7),(3,6)], some [(0,4),(1,5)], some [(2,7),(3,6),(4,5)]]) (by native_decide)

end Dedekind.M10mod128
