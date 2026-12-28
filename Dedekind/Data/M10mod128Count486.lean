import Dedekind.Split

/-! Generated file. Certified fixed-point counts modulo `2^30`. -/

namespace Dedekind.M10mod128

def v486 : Gens × ℕ := ([([(2,3)],true), ([(4,5),(8,9)],true), ([(0,1),(4,5)],true)], 428118656)
theorem v486_ok : Nat.card {f : D 10 // ∀ g ∈ v486.1, gEl 10 g • f = f} ≡ v486.2 [MOD modV] :=
  card_fixed_split (sy := [none, some [(8,9)], some [(6,7)], some [(4,5)], some [(6,7),(8,9)], some [(4,5),(6,7)], some [(2,3),(6,7)], some [(0,8),(1,9)], some [(0,8),(1,9),(8,9)], some [(0,8),(1,9),(6,7)], some [(0,8),(1,9),(6,7),(8,9)], some [(0,8),(1,9),(4,5)], some [(0,8),(1,9),(4,5),(8,9)], some [(0,8),(1,9),(4,5),(6,7)], some [(0,8),(1,9),(4,5),(6,7),(8,9)]]) (by native_decide)

end Dedekind.M10mod128
