import Dedekind.Split

/-! Generated file. Certified fixed-point counts modulo `2^30`. -/

namespace Dedekind.M10mod128

def v426 : Gens × ℕ := ([([(4,6),(5,7)],true), ([(0,2),(1,3),(2,3)],false), ([(0,3),(1,2),(2,3)],false)], 460497216)
theorem v426_ok : Nat.card {f : D 10 // ∀ g ∈ v426.1, gEl 10 g • f = f} ≡ v426.2 [MOD modV] :=
  card_fixed_split (sy := [none, some [(8,9)], some [(5,7)], some [(4,6)], some [(5,7),(8,9)], some [(4,5),(6,7)], some [(4,5),(5,6),(6,7)], some [(4,6),(8,9)], some [(4,7),(5,7),(6,7)], some [(4,7),(5,6)], some [(4,5),(6,7),(8,9)], some [(4,5),(5,6),(6,7),(8,9)], some [(4,6),(5,7),(8,9)], some [(4,7),(5,7),(6,7),(8,9)], some [(4,7),(5,6),(8,9)]]) (by native_decide)

end Dedekind.M10mod128
