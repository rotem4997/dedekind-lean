import Dedekind.Dual

/-! Generated file. Certified fixed-point counts. -/

namespace Dedekind.M10mod32

def r47 : Gens × ℕ := ([([],true), ([(0,1)],false), ([(4,5),(6,8),(7,9)],false), ([(4,5),(6,9),(7,8)],false), ([(2,3),(6,8),(7,9),(8,9)],false), ([(2,3),(6,9),(7,8),(8,9)],false)], 6315396)
theorem r47_ok : Nat.card {f : D 10 // ∀ g ∈ r47.1, gEl 10 g • f = f} = r47.2 :=
  card_fixed_dual (sy := [some [(4,5)], some [(2,3)], some [(4,5)], none, some [(4,5)], some [(2,3)], some [(4,5)]]) (piv := pivHigh) (by native_decide)

def r61 : Gens × ℕ := ([([(8,9)],false), ([(6,7)],false), ([(6,8),(7,9)],true), ([(6,9),(7,8)],true), ([(2,3),(4,5)],true), ([(0,1),(2,3)],true)], 50761828)
theorem r61_ok : Nat.card {f : D 10 // ∀ g ∈ r61.1, gEl 10 g • f = f} = r61.2 :=
  card_fixed_dual (sy := [some [(0,1)], some [(2,3)], some [(4,5)], some [(0,4),(1,5)], some [(2,3)], some [(0,1)], some [(2,3)], none, some [(2,3)], some [(0,1)], some [(2,3)], some [(1,5),(0,4)], some [(4,5)], some [(2,3)], some [(0,1)]]) (piv := pivHigh) (by native_decide)

def r76 : Gens × ℕ := ([([(4,5)],true), ([(0,1)],false), ([(6,8),(7,9)],true), ([(6,9),(7,8)],true), ([(2,3),(8,9)],false), ([(2,3),(6,7)],false)], 29568552)
theorem r76_ok : Nat.card {f : D 10 // ∀ g ∈ r76.1, gEl 10 g • f = f} = r76.2 :=
  card_fixed_dual (sy := [some [(4,5)], some [(8,9)], some [(4,5)], none, some [(4,5)], some [(8,9)], some [(4,5)]]) (piv := pivHigh) (by native_decide)

def r80 : Gens × ℕ := ([([(6,8),(7,9)],false), ([(6,9),(7,8)],false), ([(4,5)],false), ([(2,3)],false), ([(2,4),(3,5),(8,9)],true), ([(2,4),(3,5),(6,7)],true), ([(2,5),(3,4),(8,9)],true), ([(2,5),(3,4),(6,7)],true)], 4295717916)
theorem r80_ok : Nat.card {f : D 10 // ∀ g ∈ r80.1, gEl 10 g • f = f} = r80.2 :=
  card_fixed_dual (sy := [some [(0,1)], some [(8,9)], some [(0,1)], some [(2,4),(3,5)], some [(8,9)], some [(0,1)], some [(8,9)], none, some [(8,9)], some [(0,1)], some [(8,9)], some [(3,5),(2,4)], some [(0,1)], some [(8,9)], some [(0,1)]]) (piv := pivHigh) (by native_decide)

def r107 : Gens × ℕ := ([([(4,5),(6,7),(8,9)],false), ([(4,6),(5,7),(8,9)],false), ([(4,7),(5,6),(8,9)],false), ([(0,1),(2,3),(8,9)],false), ([(0,2),(1,3),(8,9)],false), ([(0,3),(1,2),(8,9)],false)], 449081156256)
theorem r107_ok : Nat.card {f : D 10 // ∀ g ∈ r107.1, gEl 10 g • f = f} = r107.2 :=
  card_fixed_dual (sy := [some [(6,7)], some [(4,7)], some [(5,7)], some [(6,7)], some [(5,6)], some [(2,3)], some [(5,7)], some [(6,7)], some [(5,6)], some [(5,7)], some [(6,7)], some [(1,2)], some [(1,3)], some [(5,7)], some [(6,7)], some [(5,6)], some [(5,7)], some [(6,7)], some [(1,3)], some [(5,7)], some [(6,7)], some [(5,6)], some [(5,7)], some [(2,3)], some [(1,2)], some [(5,6)], some [(6,7)], some [(5,6)], some [(6,7)], some [(5,6)], some [(1,2)], some [(5,7)], some [(6,7)], some [(5,7)], some [(6,7)], some [(0,4),(1,7),(2,6),(3,5)], some [(1,2)], some [(2,3)], some [(1,2)], some [(2,3)], some [(1,2)], some [(6,7)], some [(1,3)], some [(2,3)], some [(1,2)], some [(1,3)], some [(2,3)], some [(5,6)], some [(5,7)], some [(1,3)], some [(2,3)], some [(1,2)], some [(1,3)], some [(2,3)], some [(5,7)], some [(1,3)], some [(2,3)], some [(1,2)], some [(1,3)], some [(6,7)], some [(5,6)], some [(1,2)], some [(2,3)], some [(1,2)], some [(2,3)], some [(1,2)], some [(5,6)], some [(1,3)], some [(2,3)], some [(1,3)], some [(2,3)], none, some [(2,3)], some [(1,3)], some [(2,3)], some [(1,3)], some [(5,6)], some [(1,2)], some [(2,3)], some [(1,2)], some [(2,3)], some [(1,2)], some [(5,6)], some [(6,7)], some [(1,3)], some [(1,2)], some [(2,3)], some [(1,3)], some [(5,7)], some [(2,3)], some [(1,3)], some [(1,2)], some [(2,3)], some [(1,3)], some [(5,7)], some [(5,6)], some [(2,3)], some [(1,3)], some [(1,2)], some [(2,3)], some [(1,3)], some [(6,7)], some [(1,2)], some [(2,3)], some [(1,2)], some [(2,3)], some [(1,2)], some [(3,5),(2,6),(1,7),(0,4)], some [(6,7)], some [(5,7)], some [(6,7)], some [(5,7)], some [(1,2)], some [(5,6)], some [(6,7)], some [(5,6)], some [(6,7)], some [(5,6)], some [(1,2)], some [(2,3)], some [(5,7)], some [(5,6)], some [(6,7)], some [(5,7)], some [(1,3)], some [(6,7)], some [(5,7)], some [(5,6)], some [(6,7)], some [(5,7)], some [(1,3)], some [(1,2)], some [(6,7)], some [(5,7)], some [(5,6)], some [(6,7)], some [(5,7)], some [(2,3)], some [(5,6)], some [(6,7)], some [(5,7)], some [(4,7)], some [(6,7)]]) (piv := pivHigh) (by native_decide)

def r115 : Gens × ℕ := ([([],true), ([(2,4),(3,5)],false), ([(2,5),(3,4)],false), ([(4,5),(6,7),(8,9)],false), ([(4,5),(6,9),(7,8)],false), ([(2,3),(6,7),(8,9)],false), ([(2,3),(6,9),(7,8)],false)], 8833636)
theorem r115_ok : Nat.card {f : D 10 // ∀ g ∈ r115.1, gEl 10 g • f = f} = r115.2 :=
  card_fixed_dual (sy := [some [(0,1)], some [(7,9)], some [(0,1)], some [(4,5)], some [(6,8)], some [(0,1)], some [(6,8)], none, some [(6,8)], some [(0,1)], some [(6,8)], some [(4,5)], some [(0,1)], some [(7,9)], some [(0,1)]]) (piv := pivHigh) (by native_decide)

def r159 : Gens × ℕ := ([([(2,4),(3,5)],false), ([(2,5),(3,4)],false), ([(0,1),(6,8),(7,9)],false), ([(0,1),(6,9),(7,8)],false), ([(4,5),(6,8),(7,9),(8,9)],false), ([(4,5),(6,9),(7,8),(8,9)],false), ([(2,3),(6,8),(7,9),(8,9)],false), ([(2,3),(6,9),(7,8),(8,9)],false)], 765852516)
theorem r159_ok : Nat.card {f : D 10 // ∀ g ∈ r159.1, gEl 10 g • f = f} = r159.2 :=
  card_fixed_dual (sy := [some [(0,1)], some [(2,3)], some [(0,1)], none, some [(0,1)], some [(2,3)], some [(0,1)]]) (piv := pivHigh) (by native_decide)

def r176 : Gens × ℕ := ([([(2,6),(3,7),(4,8),(5,9)],false), ([],true), ([(2,3),(4,5)],false), ([(2,8),(3,9),(4,7),(5,6),(6,7),(8,9)],false)], 55064)
theorem r176_ok : Nat.card {f : D 10 // ∀ g ∈ r176.1, gEl 10 g • f = f} = r176.2 :=
  card_fixed_dual (sy := [none]) (piv := pivHigh) (by native_decide)

def r185 : Gens × ℕ := ([([(2,4),(3,5),(6,8),(7,9),(8,9)],false), ([(2,4),(3,5),(6,9),(7,8),(8,9)],false), ([(2,4),(3,5),(4,5),(6,8),(7,9)],false), ([(2,4),(3,5),(4,5),(6,9),(7,8)],false), ([(2,5),(3,4),(4,5),(6,8),(7,9)],false), ([(2,5),(3,4),(4,5),(6,9),(7,8)],false), ([(2,5),(3,4),(6,8),(7,9),(8,9)],false), ([(2,5),(3,4),(6,9),(7,8),(8,9)],false), ([(2,8),(3,9),(4,6),(5,7),(8,9)],false), ([(2,8),(3,9),(4,6),(5,7),(6,7)],false), ([(2,8),(3,9),(4,7),(5,6),(6,7)],false), ([(2,8),(3,9),(4,7),(5,6),(8,9)],false), ([(2,9),(3,8),(4,6),(5,7),(8,9)],false), ([(2,9),(3,8),(4,6),(5,7),(6,7)],false), ([(2,9),(3,8),(4,7),(5,6),(6,7)],false), ([(2,9),(3,8),(4,7),(5,6),(8,9)],false)], 309578588)
theorem r185_ok : Nat.card {f : D 10 // ∀ g ∈ r185.1, gEl 10 g • f = f} = r185.2 :=
  card_fixed_dual (sy := [some [(0,1)], some [(4,5)], some [(0,1)], some [(4,8),(5,9)], some [(4,5)], some [(0,1)], some [(4,5)], none, some [(4,5)], some [(0,1)], some [(4,5)], some [(5,9),(4,8)], some [(0,1)], some [(4,5)], some [(0,1)]]) (piv := pivHigh) (by native_decide)

def r196 : Gens × ℕ := ([([(2,6),(3,7),(4,8),(5,9)],false), ([(2,7),(3,6),(4,9),(5,8)],false), ([(2,8),(3,9),(4,7),(5,6)],false), ([(2,9),(3,8),(4,6),(5,7)],false), ([(0,1),(4,5),(8,9)],false), ([(0,1),(4,5),(6,7)],false), ([(0,1),(2,3),(8,9)],false), ([(0,1),(2,3),(6,7)],false)], 10489780)
theorem r196_ok : Nat.card {f : D 10 // ∀ g ∈ r196.1, gEl 10 g • f = f} = r196.2 :=
  card_fixed_dual (sy := [some [(0,1)], some [(2,4),(3,5),(6,7)], some [(0,1)], none, some [(0,1)], some [(6,7),(3,5),(2,4)], some [(0,1)]]) (piv := pivHigh) (by native_decide)

def r239 : Gens × ℕ := ([([(6,8),(7,9),(8,9)],false), ([(6,9),(7,8),(8,9)],false), ([(2,4),(3,5),(4,5)],false), ([(2,5),(3,4),(4,5)],false), ([(0,1),(2,6),(3,7),(4,8),(5,9)],false), ([(0,1),(2,7),(3,6),(4,9),(5,8)],false), ([(0,1),(2,8),(3,9),(4,7),(5,6)],false), ([(0,1),(2,9),(3,8),(4,6),(5,7)],false)], 1144212)
theorem r239_ok : Nat.card {f : D 10 // ∀ g ∈ r239.1, gEl 10 g • f = f} = r239.2 :=
  card_fixed_dual (sy := [some [(0,1)], some [(2,3),(6,7)], some [(0,1)], none, some [(0,1)], some [(6,7),(2,3)], some [(0,1)]]) (piv := pivHigh) (by native_decide)

def r250 : Gens × ℕ := ([([(4,6),(5,7),(6,7)],false), ([(4,7),(5,6),(6,7)],false), ([(0,2),(1,3),(2,3)],false), ([(0,3),(1,2),(2,3)],false), ([(2,3),(6,7),(8,9)],false), ([(2,3),(4,5),(8,9)],false), ([(0,1),(6,7),(8,9)],false), ([(0,1),(4,5),(8,9)],false)], 188791008)
theorem r250_ok : Nat.card {f : D 10 // ∀ g ∈ r250.1, gEl 10 g • f = f} = r250.2 :=
  card_fixed_dual (sy := [some [(8,9)], some [(0,1)], some [(8,9)], some [(0,4),(1,5),(2,7),(3,6)], some [(2,3)], some [(8,9)], some [(2,3)], none, some [(2,3)], some [(8,9)], some [(2,3)], some [(3,6),(2,7),(1,5),(0,4)], some [(8,9)], some [(0,1)], some [(8,9)]]) (piv := pivHigh) (by native_decide)

def r251 : Gens × ℕ := ([([(2,4),(3,5),(4,5)],false), ([(6,8),(7,9),(8,9)],false), ([(2,3),(6,7)],true)], 258456)
theorem r251_ok : Nat.card {f : D 10 // ∀ g ∈ r251.1, gEl 10 g • f = f} = r251.2 :=
  card_fixed_dual (sy := [none]) (piv := pivHigh) (by native_decide)

def r267 : Gens × ℕ := ([([(2,8),(3,9),(4,6),(5,7)],true), ([(2,8),(3,9),(4,7),(5,6)],true), ([(2,9),(3,8),(4,6),(5,7)],true), ([(2,9),(3,8),(4,7),(5,6)],true), ([(2,4),(3,5),(6,8),(7,9),(8,9)],true), ([(2,4),(3,5),(6,9),(7,8),(8,9)],true), ([(2,4),(3,5),(4,5),(6,8),(7,9)],true), ([(2,4),(3,5),(4,5),(6,9),(7,8)],true), ([(2,5),(3,4),(4,5),(6,8),(7,9)],true), ([(2,5),(3,4),(4,5),(6,9),(7,8)],true), ([(2,5),(3,4),(6,8),(7,9),(8,9)],true), ([(2,5),(3,4),(6,9),(7,8),(8,9)],true)], 4892832)
theorem r267_ok : Nat.card {f : D 10 // ∀ g ∈ r267.1, gEl 10 g • f = f} = r267.2 :=
  card_fixed_dual (sy := [some [(0,1)], some [(4,5)], some [(0,1)], some [(2,9),(3,8),(4,7),(5,6)], some [(0,1)], some [(8,9)], some [(0,1)], none, some [(0,1)], some [(8,9)], some [(0,1)], some [(5,6),(4,7),(3,8),(2,9)], some [(0,1)], some [(4,5)], some [(0,1)]]) (piv := pivHigh) (by native_decide)

def r294 : Gens × ℕ := ([([(0,1),(4,5),(8,9)],false), ([(0,1),(4,5),(6,7)],false), ([(0,1),(2,3),(8,9)],false), ([(0,1),(2,3),(6,7)],false), ([(2,6),(3,7),(4,8),(5,9),(6,8),(7,9)],false), ([(2,6),(3,7),(4,8),(5,9),(6,9),(7,8)],false), ([(2,7),(3,6),(4,9),(5,8),(6,9),(7,8)],false), ([(2,7),(3,6),(4,9),(5,8),(6,8),(7,9)],false), ([(2,8),(3,9),(4,6),(5,7),(6,8),(7,9)],false), ([(2,8),(3,9),(4,6),(5,7),(6,9),(7,8)],false), ([(2,9),(3,8),(4,7),(5,6),(6,9),(7,8)],false), ([(2,9),(3,8),(4,7),(5,6),(6,8),(7,9)],false)], 3148356)
theorem r294_ok : Nat.card {f : D 10 // ∀ g ∈ r294.1, gEl 10 g • f = f} = r294.2 :=
  card_fixed_dual (sy := [some [(0,1)], some [(6,8),(7,9)], some [(0,1)], none, some [(0,1)], some [(7,9),(6,8)], some [(0,1)]]) (piv := pivHigh) (by native_decide)

def r310 : Gens × ℕ := ([([(2,4),(3,5)],true), ([(2,3),(6,8),(7,9),(8,9)],false), ([(0,1),(2,4),(3,5),(6,7)],false)], 125520)
theorem r310_ok : Nat.card {f : D 10 // ∀ g ∈ r310.1, gEl 10 g • f = f} = r310.2 :=
  card_fixed_dual (sy := [none]) (piv := pivHigh) (by native_decide)

def r320 : Gens × ℕ := ([([(2,6),(3,7),(4,8),(5,9)],true), ([(2,6),(3,7),(4,8),(5,9),(6,8),(7,9),(8,9)],false)], 11096)
theorem r320_ok : Nat.card {f : D 10 // ∀ g ∈ r320.1, gEl 10 g • f = f} = r320.2 :=
  card_fixed_dual (sy := [none]) (piv := pivHigh) (by native_decide)

def r329 : Gens × ℕ := ([([(0,1),(4,5),(8,9)],false), ([(0,1),(4,5),(6,7)],false), ([(0,1),(2,3),(8,9)],false), ([(0,1),(2,3),(6,7)],false), ([(2,6),(3,7),(4,8),(5,9),(6,8),(7,9),(8,9)],false), ([(2,6),(3,7),(4,8),(5,9),(6,9),(7,8),(8,9)],false), ([(2,7),(3,6),(4,9),(5,8),(6,9),(7,8),(8,9)],false), ([(2,7),(3,6),(4,9),(5,8),(6,8),(7,9),(8,9)],false), ([(2,8),(3,9),(4,7),(5,6),(6,8),(7,9),(8,9)],false), ([(2,8),(3,9),(4,7),(5,6),(6,9),(7,8),(8,9)],false), ([(2,9),(3,8),(4,6),(5,7),(6,9),(7,8),(8,9)],false), ([(2,9),(3,8),(4,6),(5,7),(6,8),(7,9),(8,9)],false)], 730836)
theorem r329_ok : Nat.card {f : D 10 // ∀ g ∈ r329.1, gEl 10 g • f = f} = r329.2 :=
  card_fixed_dual (sy := [some [(0,1)], some [(2,4),(3,5),(6,7)], some [(0,1)], none, some [(0,1)], some [(6,7),(3,5),(2,4)], some [(0,1)]]) (piv := pivHigh) (by native_decide)

def r334 : Gens × ℕ := ([([(0,1),(2,4),(3,5),(4,5)],false), ([(2,3),(6,8),(7,9),(8,9)],false), ([(2,4),(3,5),(6,8),(7,9)],true)], 67216)
theorem r334_ok : Nat.card {f : D 10 // ∀ g ∈ r334.1, gEl 10 g • f = f} = r334.2 :=
  card_fixed_dual (sy := [none]) (piv := pivHigh) (by native_decide)

def r352 : Gens × ℕ := ([([(6,7)],false), ([(6,8),(7,9)],false), ([],true), ([(0,1),(4,5)],false), ([(0,1),(2,3)],false)], 1883980)
theorem r352_ok : Nat.card {f : D 10 // ∀ g ∈ r352.1, gEl 10 g • f = f} = r352.2 :=
  card_fixed_dual (sy := [some [(0,1)], some [(4,5)], some [(2,4),(3,5)], some [(2,3)], none, some [(2,3)], some [(3,5),(2,4)], some [(4,5)], some [(0,1)]]) (piv := pivHigh) (by native_decide)

def r357 : Gens × ℕ := ([([(2,3)],false), ([(2,4),(3,5)],false), ([(6,8),(7,9)],false), ([(6,7)],true)], 2968504)
theorem r357_ok : Nat.card {f : D 10 // ∀ g ∈ r357.1, gEl 10 g • f = f} = r357.2 :=
  card_fixed_dual (sy := [some [(2,3),(4,5),(6,7),(8,9)], some [(0,1)], none, some [(0,1)], some [(8,9),(6,7),(4,5),(2,3)]]) (piv := pivHigh) (by native_decide)

def r363 : Gens × ℕ := ([([(2,3)],false), ([(2,4),(3,5),(6,8),(7,9)],false), ([],true), ([(6,7)],false)], 5926252)
theorem r363_ok : Nat.card {f : D 10 // ∀ g ∈ r363.1, gEl 10 g • f = f} = r363.2 :=
  card_fixed_dual (sy := [some [(2,3),(4,5),(6,7),(8,9)], some [(0,1)], some [(2,6),(3,7),(4,8),(5,9)], some [(0,1)], none, some [(0,1)], some [(5,9),(4,8),(3,7),(2,6)], some [(0,1)], some [(8,9),(6,7),(4,5),(2,3)]]) (piv := pivHigh) (by native_decide)

def r372 : Gens × ℕ := ([([(0,1)],false), ([(0,2),(1,3),(8,9)],false), ([(4,5)],false), ([(0,2),(1,3),(4,6),(5,7)],false)], 1103883160)
theorem r372_ok : Nat.card {f : D 10 // ∀ g ∈ r372.1, gEl 10 g • f = f} = r372.2 :=
  card_fixed_dual (sy := [some [(0,1),(2,3)], some [(8,9)], none, some [(8,9)], some [(2,3),(0,1)]]) (piv := pivHigh) (by native_decide)

def r416 : Gens × ℕ := ([([(2,6),(3,7),(4,8),(5,9)],false), ([(0,1),(2,4),(3,5)],false), ([(2,7),(3,6),(4,8),(5,9),(6,8),(7,9)],false)], 221068)
theorem r416_ok : Nat.card {f : D 10 // ∀ g ∈ r416.1, gEl 10 g • f = f} = r416.2 :=
  card_fixed_dual (sy := [some [(2,3),(4,5),(6,7),(8,9)], some [(0,1)], none, some [(0,1)], some [(8,9),(6,7),(4,5),(2,3)]]) (piv := pivHigh) (by native_decide)

def r439 : Gens × ℕ := ([([(2,6),(3,7),(4,8),(5,9),(6,7)],false), ([(2,4),(3,5),(4,5)],true)], 13968)
theorem r439_ok : Nat.card {f : D 10 // ∀ g ∈ r439.1, gEl 10 g • f = f} = r439.2 :=
  card_fixed_dual (sy := [some [(2,3),(4,5),(6,7),(8,9)], some [(0,1)], none, some [(0,1)], some [(8,9),(6,7),(4,5),(2,3)]]) (piv := pivHigh) (by native_decide)

def r462 : Gens × ℕ := ([([(2,3)],false), ([],true), ([(2,6),(3,7),(4,8),(5,9),(6,8),(7,9)],false)], 3924)
theorem r462_ok : Nat.card {f : D 10 // ∀ g ∈ r462.1, gEl 10 g • f = f} = r462.2 :=
  card_fixed_dual (sy := [some [(2,3),(4,5),(6,7),(8,9)], some [(0,1)], none, some [(0,1)], some [(8,9),(6,7),(4,5),(2,3)]]) (piv := pivHigh) (by native_decide)

def r465 : Gens × ℕ := ([([(2,4),(3,5)],false), ([(2,6),(3,7),(4,8),(5,9)],false), ([(0,1)],false), ([(2,7),(3,6),(4,8),(5,9)],false)], 221068)
theorem r465_ok : Nat.card {f : D 10 // ∀ g ∈ r465.1, gEl 10 g • f = f} = r465.2 :=
  card_fixed_dual (sy := [some [(0,1)], some [(0,1),(6,7)], none, some [(6,7),(0,1)], some [(0,1)]]) (piv := pivHigh) (by native_decide)

end Dedekind.M10mod32
