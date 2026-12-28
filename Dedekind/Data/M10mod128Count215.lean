import Dedekind.Split

/-! Generated file. Certified fixed-point counts modulo `2^30`. -/

namespace Dedekind.M10mod128

def v215 : Gens × ℕ := ([([(4,5),(8,9)],true), ([(0,1),(2,3),(8,9)],false), ([(0,3),(1,2),(8,9)],false)], 43157444)
theorem v215_ok : Nat.card {f : D 10 // ∀ g ∈ v215.1, gEl 10 g • f = f} ≡ v215.2 [MOD modV] :=
  card_fixed_split (sy := [none, some [(8,9)], some [(6,7)], some [(4,5)], some [(1,3)], some [(6,7),(8,9)], some [(4,5),(6,7)], some [(1,3),(8,9)], some [(1,3),(6,7)], some [(1,3),(4,5)], some [(4,5),(6,7),(8,9)], some [(1,3),(6,7),(8,9)], some [(1,3),(4,5),(8,9)], some [(1,3),(4,5),(6,7)], some [(1,3),(4,5),(6,7),(8,9)]]) (by native_decide)

end Dedekind.M10mod128
