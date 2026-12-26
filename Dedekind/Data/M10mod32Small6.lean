import Dedekind.Dual

/-! Generated file. Certified fixed-point counts. -/

namespace Dedekind.M10mod32

def r9 : Gens × ℕ := ([([(6,7),(8,9)],true), ([(6,9),(7,8)],true), ([(4,5)],false), ([(2,3)],false), ([(2,4),(3,5)],false), ([(2,5),(3,4)],false)], 959496776)
theorem r9_ok : Nat.card {f : D 10 // ∀ g ∈ r9.1, gEl 10 g • f = f} = r9.2 :=
  card_fixed_dual (sy := [some [(0,1)], some [(7,9)], some [(0,1)], some [(6,7),(8,9)], some [(6,8)], some [(0,1)], some [(6,8)], none, some [(6,8)], some [(0,1)], some [(6,8)], some [(8,9),(6,7)], some [(0,1)], some [(7,9)], some [(0,1)]]) (piv := pivHigh) (by native_decide)

def r13 : Gens × ℕ := ([([(4,5)],false), ([(2,3)],false), ([(2,4),(3,5)],false), ([(2,5),(3,4)],false), ([(0,1),(6,8),(7,9),(8,9)],false), ([(0,1),(6,9),(7,8),(8,9)],false)], 13830457300)
theorem r13_ok : Nat.card {f : D 10 // ∀ g ∈ r13.1, gEl 10 g • f = f} = r13.2 :=
  card_fixed_dual (sy := [some [(0,1)], some [(8,9)], some [(0,1)], none, some [(0,1)], some [(8,9)], some [(0,1)]]) (piv := pivHigh) (by native_decide)

def r43 : Gens × ℕ := ([([],true), ([(8,9)],false), ([(6,7)],false), ([(2,3),(4,5),(6,8),(7,9)],false), ([(2,3),(4,5),(6,9),(7,8)],false), ([(0,1),(2,3),(6,8),(7,9)],false), ([(0,1),(2,3),(6,9),(7,8)],false)], 46836860)
theorem r43_ok : Nat.card {f : D 10 // ∀ g ∈ r43.1, gEl 10 g • f = f} = r43.2 :=
  card_fixed_dual (sy := [some [(0,1)], some [(2,3)], some [(4,5)], some [(0,4),(1,5)], some [(2,3)], some [(0,1)], some [(2,3)], none, some [(2,3)], some [(0,1)], some [(2,3)], some [(1,5),(0,4)], some [(4,5)], some [(2,3)], some [(0,1)]]) (piv := pivHigh) (by native_decide)

def r57 : Gens × ℕ := ([([(4,5)],false), ([(2,3)],false), ([(2,4),(3,5)],true), ([(2,5),(3,4)],true), ([(6,7),(8,9)],false), ([(6,8),(7,9)],false), ([(6,9),(7,8)],false)], 3590673564)
theorem r57_ok : Nat.card {f : D 10 // ∀ g ∈ r57.1, gEl 10 g • f = f} = r57.2 :=
  card_fixed_dual (sy := [some [(0,1)], some [(8,9)], some [(0,1)], some [(7,8)], some [(7,9)], some [(0,1)], some [(7,9)], some [(6,7)], some [(7,8)], some [(0,1)], some [(7,8)], some [(2,4),(3,5)], some [(7,9)], some [(0,1)], some [(8,9)], some [(0,1)], some [(7,8)], some [(7,9)], some [(0,1)], some [(7,9)], some [(8,9)], some [(7,8)], some [(0,1)], none, some [(0,1)], some [(7,8)], some [(8,9)], some [(7,9)], some [(0,1)], some [(7,9)], some [(7,8)], some [(0,1)], some [(8,9)], some [(0,1)], some [(7,9)], some [(3,5),(2,4)], some [(7,8)], some [(0,1)], some [(7,8)], some [(6,7)], some [(7,9)], some [(0,1)], some [(7,9)], some [(7,8)], some [(0,1)], some [(8,9)], some [(0,1)]]) (piv := pivHigh) (by native_decide)

def r62 : Gens × ℕ := ([([(6,8),(7,9),(8,9)],true), ([(6,9),(7,8),(8,9)],true), ([(4,5)],false), ([(2,3)],false), ([(2,4),(3,5)],true), ([(2,5),(3,4)],true)], 18866184)
theorem r62_ok : Nat.card {f : D 10 // ∀ g ∈ r62.1, gEl 10 g • f = f} = r62.2 :=
  card_fixed_dual (sy := [some [(0,1)], some [(8,9)], some [(0,1)], some [(2,5),(3,4)], some [(0,1)], some [(8,9)], some [(0,1)], none, some [(0,1)], some [(8,9)], some [(0,1)], some [(3,4),(2,5)], some [(0,1)], some [(8,9)], some [(0,1)]]) (piv := pivHigh) (by native_decide)

def r64 : Gens × ℕ := ([([(4,5)],false), ([(2,3)],false), ([(0,1),(8,9)],false), ([(0,1),(6,7)],false), ([(2,4),(3,5),(6,8),(7,9),(8,9)],false), ([(2,4),(3,5),(6,9),(7,8),(8,9)],false), ([(2,5),(3,4),(6,8),(7,9),(8,9)],false), ([(2,5),(3,4),(6,9),(7,8),(8,9)],false)], 39484521276)
theorem r64_ok : Nat.card {f : D 10 // ∀ g ∈ r64.1, gEl 10 g • f = f} = r64.2 :=
  card_fixed_dual (sy := [some [(6,7)], some [(2,5),(3,4)], some [(0,1)], none, some [(0,1)], some [(3,4),(2,5)], some [(6,7)]]) (piv := pivHigh) (by native_decide)

def r78 : Gens × ℕ := ([([(6,8),(7,9)],false), ([(6,9),(7,8)],false), ([(4,5)],false), ([(2,3)],false), ([(2,4),(3,5),(8,9)],false), ([(2,4),(3,5),(6,7)],false), ([(2,5),(3,4),(8,9)],false), ([(2,5),(3,4),(6,7)],false)], 1217576909768)
theorem r78_ok : Nat.card {f : D 10 // ∀ g ∈ r78.1, gEl 10 g • f = f} = r78.2 :=
  card_fixed_dual (sy := [some [(0,1)], some [(8,9)], some [(0,1)], none, some [(0,1)], some [(8,9)], some [(0,1)]]) (piv := pivHigh) (by native_decide)

def r83 : Gens × ℕ := ([([(6,8),(7,9)],true), ([(6,9),(7,8)],true), ([(4,5)],false), ([(2,3)],false), ([(2,4),(3,5),(8,9)],false), ([(2,4),(3,5),(6,7)],false), ([(2,5),(3,4),(8,9)],false), ([(2,5),(3,4),(6,7)],false)], 362486100)
theorem r83_ok : Nat.card {f : D 10 // ∀ g ∈ r83.1, gEl 10 g • f = f} = r83.2 :=
  card_fixed_dual (sy := [some [(0,1)], some [(8,9)], some [(0,1)], some [(6,8),(7,9)], some [(6,7)], some [(0,1)], some [(6,7)], none, some [(6,7)], some [(0,1)], some [(6,7)], some [(7,9),(6,8)], some [(0,1)], some [(8,9)], some [(0,1)]]) (piv := pivHigh) (by native_decide)

def r89 : Gens × ℕ := ([([(6,8),(7,9),(8,9)],false), ([(6,9),(7,8),(8,9)],false), ([(4,5)],false), ([(2,3)],false), ([(2,4),(3,5),(8,9)],true), ([(2,4),(3,5),(6,7)],true), ([(2,5),(3,4),(8,9)],true), ([(2,5),(3,4),(6,7)],true)], 114091664)
theorem r89_ok : Nat.card {f : D 10 // ∀ g ∈ r89.1, gEl 10 g • f = f} = r89.2 :=
  card_fixed_dual (sy := [some [(0,1)], some [(8,9)], some [(0,1)], some [(2,4),(3,5)], some [(8,9)], some [(0,1)], some [(8,9)], none, some [(8,9)], some [(0,1)], some [(8,9)], some [(3,5),(2,4)], some [(0,1)], some [(8,9)], some [(0,1)]]) (piv := pivHigh) (by native_decide)

def r100 : Gens × ℕ := ([([(0,1)],false), ([(8,9)],true), ([(6,7)],true), ([(4,5),(6,8),(7,9)],false), ([(4,5),(6,9),(7,8)],false), ([(2,3),(6,8),(7,9)],false), ([(2,3),(6,9),(7,8)],false)], 36133208)
theorem r100_ok : Nat.card {f : D 10 // ∀ g ∈ r100.1, gEl 10 g • f = f} = r100.2 :=
  card_fixed_dual (sy := [some [(4,5)], some [(8,9)], some [(4,5)], some [(2,4),(3,5)], some [(8,9)], some [(2,3)], some [(8,9)], none, some [(8,9)], some [(2,3)], some [(8,9)], some [(3,5),(2,4)], some [(4,5)], some [(8,9)], some [(4,5)]]) (piv := pivHigh) (by native_decide)

def r114 : Gens × ℕ := ([([(6,7),(8,9)],true), ([(6,8),(7,9)],true), ([(6,9),(7,8)],true), ([(2,3),(4,5)],true), ([(2,4),(3,5)],true), ([(2,5),(3,4)],true)], 43234148)
theorem r114_ok : Nat.card {f : D 10 // ∀ g ∈ r114.1, gEl 10 g • f = f} = r114.2 :=
  card_fixed_dual (sy := [some [(0,1)], some [(8,9)], some [(0,1)], some [(7,8)], some [(7,9)], some [(0,1)], some [(7,9)], some [(6,7)], some [(7,8)], some [(0,1)], some [(7,8)], some [(4,5)], some [(7,9)], some [(0,1)], some [(8,9)], some [(0,1)], some [(7,8)], some [(7,9)], some [(0,1)], some [(7,9)], some [(8,9)], some [(7,8)], some [(0,1)], some [(3,4)], some [(3,5)], some [(7,9)], some [(8,9)], some [(0,1)], some [(8,9)], some [(7,8)], some [(7,9)], some [(0,1)], some [(7,9)], some [(8,9)], some [(0,1)], some [(7,8)], some [(3,5)], some [(7,9)], some [(8,9)], some [(0,1)], some [(8,9)], some [(7,8)], some [(7,9)], some [(0,1)], some [(7,9)], some [(8,9)], some [(0,1)], some [(4,5)], some [(3,4)], some [(7,9)], some [(0,1)], some [(8,9)], some [(0,1)], some [(7,8)], some [(7,9)], some [(0,1)], some [(7,9)], some [(8,9)], some [(7,8)], some [(0,1)], some [(3,4)], some [(7,9)], some [(8,9)], some [(0,1)], some [(8,9)], some [(7,8)], some [(7,9)], some [(0,1)], some [(7,9)], some [(0,1),(8,9)], some [(7,8)], some [(2,6),(3,9),(4,8),(5,7)], some [(4,5)], some [(0,1)], some [(4,5)], some [(3,4)], some [(3,5)], some [(0,1)], some [(3,5)], some [(4,5)], some [(3,4)], some [(0,1)], some [(3,4)], some [(8,9)], some [(3,5)], some [(0,1)], some [(4,5)], some [(0,1)], some [(3,4)], some [(3,5)], some [(0,1)], some [(3,5)], some [(4,5)], some [(3,4)], some [(0,1)], some [(7,8)], some [(7,9)], some [(3,5)], some [(4,5)], some [(0,1)], some [(4,5)], some [(3,4)], some [(3,5)], some [(0,1)], some [(3,5)], some [(4,5)], some [(0,1)], some [(3,4)], some [(7,9)], some [(3,5)], some [(4,5)], some [(0,1)], some [(4,5)], some [(3,4)], some [(3,5)], some [(0,1)], some [(3,5)], some [(4,5)], some [(0,1)], some [(8,9)], some [(7,8)], some [(3,5)], some [(0,1)], some [(4,5)], some [(0,1)], some [(3,4)], some [(3,5)], some [(0,1)], some [(3,5)], some [(4,5)], some [(3,4)], some [(0,1)], some [(7,8)], some [(3,5)], some [(4,5)], some [(0,1)], some [(4,5)], some [(3,4)], some [(3,5)], some [(0,1)], some [(3,5)], some [(0,1),(4,5)], some [(3,4)], none, some [(3,4)], some [(4,5),(0,1)], some [(3,5)], some [(0,1)], some [(3,5)], some [(3,4)], some [(4,5)], some [(0,1)], some [(4,5)], some [(3,5)], some [(7,8)], some [(0,1)], some [(3,4)], some [(4,5)], some [(3,5)], some [(0,1)], some [(3,5)], some [(3,4)], some [(0,1)], some [(4,5)], some [(0,1)], some [(3,5)], some [(7,8)], some [(8,9)], some [(0,1)], some [(4,5)], some [(3,5)], some [(0,1)], some [(3,5)], some [(3,4)], some [(4,5)], some [(0,1)], some [(4,5)], some [(3,5)], some [(7,9)], some [(3,4)], some [(0,1)], some [(4,5)], some [(3,5)], some [(0,1)], some [(3,5)], some [(3,4)], some [(4,5)], some [(0,1)], some [(4,5)], some [(3,5)], some [(7,9)], some [(7,8)], some [(0,1)], some [(3,4)], some [(4,5)], some [(3,5)], some [(0,1)], some [(3,5)], some [(3,4)], some [(0,1)], some [(4,5)], some [(0,1)], some [(3,5)], some [(8,9)], some [(3,4)], some [(0,1)], some [(3,4)], some [(4,5)], some [(3,5)], some [(0,1)], some [(3,5)], some [(3,4)], some [(4,5)], some [(0,1)], some [(4,5)], some [(5,7),(4,8),(3,9),(2,6)], some [(7,8)], some [(8,9),(0,1)], some [(7,9)], some [(0,1)], some [(7,9)], some [(7,8)], some [(8,9)], some [(0,1)], some [(8,9)], some [(7,9)], some [(3,4)], some [(0,1)], some [(7,8)], some [(8,9)], some [(7,9)], some [(0,1)], some [(7,9)], some [(7,8)], some [(0,1)], some [(8,9)], some [(0,1)], some [(7,9)], some [(3,4)], some [(4,5)], some [(0,1)], some [(8,9)], some [(7,9)], some [(0,1)], some [(7,9)], some [(7,8)], some [(8,9)], some [(0,1)], some [(8,9)], some [(7,9)], some [(3,5)], some [(7,8)], some [(0,1)], some [(8,9)], some [(7,9)], some [(0,1)], some [(7,9)], some [(7,8)], some [(8,9)], some [(0,1)], some [(8,9)], some [(7,9)], some [(3,5)], some [(3,4)], some [(0,1)], some [(7,8)], some [(8,9)], some [(7,9)], some [(0,1)], some [(7,9)], some [(7,8)], some [(0,1)], some [(8,9)], some [(0,1)], some [(7,9)], some [(4,5)], some [(7,8)], some [(0,1)], some [(7,8)], some [(6,7)], some [(7,9)], some [(0,1)], some [(7,9)], some [(7,8)], some [(0,1)], some [(8,9)], some [(0,1)]]) (piv := pivHigh) (by native_decide)

def r122 : Gens × ℕ := ([([(8,9)],true), ([(6,7)],true), ([(6,8),(7,9)],false), ([(6,9),(7,8)],false), ([(4,5)],true), ([(2,3)],true)], 227209364)
theorem r122_ok : Nat.card {f : D 10 // ∀ g ∈ r122.1, gEl 10 g • f = f} = r122.2 :=
  card_fixed_dual (sy := [some [(8,9)], some [(0,1)], some [(4,5)], some [(2,4),(3,5)], some [(0,1)], some [(2,3)], some [(0,1)], none, some [(0,1)], some [(2,3)], some [(0,1)], some [(3,5),(2,4)], some [(4,5)], some [(0,1)], some [(8,9)]]) (piv := pivHigh) (by native_decide)

def r127 : Gens × ℕ := ([([(6,8),(7,9)],false), ([(6,9),(7,8)],false), ([(4,5),(8,9)],false), ([(4,5),(6,7)],false), ([(2,3)],true), ([(0,1)],true)], 17537176)
theorem r127_ok : Nat.card {f : D 10 // ∀ g ∈ r127.1, gEl 10 g • f = f} = r127.2 :=
  card_fixed_dual (sy := [some [(8,9)], some [(0,1)], some [(6,7)], some [(0,2),(1,3)], some [(0,1)], some [(4,5)], some [(0,1)], none, some [(0,1)], some [(4,5)], some [(0,1)], some [(1,3),(0,2)], some [(6,7)], some [(0,1)], some [(8,9)]]) (piv := pivHigh) (by native_decide)

def r136 : Gens × ℕ := ([([(2,4),(3,5)],false), ([(2,3)],true), ([(2,3),(6,8),(7,9),(8,9)],false)], 1386452)
theorem r136_ok : Nat.card {f : D 10 // ∀ g ∈ r136.1, gEl 10 g • f = f} = r136.2 :=
  card_fixed_dual (sy := [none]) (piv := pivHigh) (by native_decide)

def r161 : Gens × ℕ := ([([(2,4),(3,5)],false), ([(0,1),(6,8),(7,9)],false), ([(2,3),(6,8),(7,9),(8,9)],true)], 3104252)
theorem r161_ok : Nat.card {f : D 10 // ∀ g ∈ r161.1, gEl 10 g • f = f} = r161.2 :=
  card_fixed_dual (sy := [none]) (piv := pivHigh) (by native_decide)

def r175 : Gens × ℕ := ([([(2,6),(3,7),(4,8),(5,9)],false), ([],true), ([(2,8),(3,9),(4,6),(5,7),(6,9),(7,8),(8,9)],false)], 33920)
theorem r175_ok : Nat.card {f : D 10 // ∀ g ∈ r175.1, gEl 10 g • f = f} = r175.2 :=
  card_fixed_dual (sy := [none]) (piv := pivHigh) (by native_decide)

def r200 : Gens × ℕ := ([([(8,9)],false), ([(4,6),(5,7),(6,7)],false), ([(4,7),(5,6),(6,7)],false), ([(0,2),(1,3),(2,3)],false), ([(0,3),(1,2),(2,3)],false)], 188791008)
theorem r200_ok : Nat.card {f : D 10 // ∀ g ∈ r200.1, gEl 10 g • f = f} = r200.2 :=
  card_fixed_dual (sy := [some [(6,7)], some [(0,1)], some [(6,7)], some [(0,4),(1,5),(2,7),(3,6)], some [(2,3)], some [(6,7)], some [(2,3)], none, some [(2,3)], some [(6,7)], some [(2,3)], some [(3,6),(2,7),(1,5),(0,4)], some [(6,7)], some [(0,1)], some [(6,7)]]) (piv := pivHigh) (by native_decide)

def r242 : Gens × ℕ := ([([(2,4),(3,5),(4,5)],false), ([(2,5),(3,4),(4,5)],false), ([(0,1),(6,8),(7,9)],false), ([(0,1),(6,9),(7,8)],false), ([(4,5),(8,9)],false), ([(4,5),(6,7)],false), ([(2,3),(8,9)],false), ([(2,3),(6,7)],false)], 4475379180)
theorem r242_ok : Nat.card {f : D 10 // ∀ g ∈ r242.1, gEl 10 g • f = f} = r242.2 :=
  card_fixed_dual (sy := [some [(0,1)], some [(4,5)], some [(0,1)], none, some [(0,1)], some [(4,5)], some [(0,1)]]) (piv := pivHigh) (by native_decide)

def r290 : Gens × ℕ := ([([(2,3)],true), ([(2,4),(3,5),(4,5),(6,8),(7,9)],false), ([(0,1),(6,8),(7,9),(8,9)],false)], 47008)
theorem r290_ok : Nat.card {f : D 10 // ∀ g ∈ r290.1, gEl 10 g • f = f} = r290.2 :=
  card_fixed_dual (sy := [none]) (piv := pivHigh) (by native_decide)

def r303 : Gens × ℕ := ([([(0,1),(2,4),(3,5)],false), ([(2,3),(6,7)],true), ([(2,4),(3,5),(6,8),(7,9),(8,9)],false)], 153760)
theorem r303_ok : Nat.card {f : D 10 // ∀ g ∈ r303.1, gEl 10 g • f = f} = r303.2 :=
  card_fixed_dual (sy := [none]) (piv := pivHigh) (by native_decide)

def r323 : Gens × ℕ := ([([(6,7),(8,9)],true), ([(4,5),(8,9)],true), ([(2,3),(8,9)],true), ([(0,1),(8,9)],true), ([(0,2),(1,3),(4,6),(5,7)],true), ([(0,2),(1,3),(4,7),(5,6)],true), ([(0,3),(1,2),(4,6),(5,7)],true), ([(0,3),(1,2),(4,7),(5,6)],true)], 2572048)
theorem r323_ok : Nat.card {f : D 10 // ∀ g ∈ r323.1, gEl 10 g • f = f} = r323.2 :=
  card_fixed_dual (sy := [some [(8,9)], some [(0,1)], some [(8,9)], some [(0,3),(1,2)], some [(8,9)], some [(2,3)], some [(8,9)], some [(0,6),(1,7),(2,4),(3,5)], some [(8,9)], some [(0,1)], some [(8,9)], some [(4,7),(5,6)], some [(8,9)], some [(2,3)], some [(8,9)], none, some [(8,9)], some [(2,3)], some [(8,9)], some [(5,6),(4,7)], some [(8,9)], some [(0,1)], some [(8,9)], some [(3,5),(2,4),(1,7),(0,6)], some [(8,9)], some [(2,3)], some [(8,9)], some [(1,2),(0,3)], some [(8,9)], some [(0,1)], some [(8,9)]]) (piv := pivHigh) (by native_decide)

def r333 : Gens × ℕ := ([([(0,1),(2,4),(3,5),(4,5)],false), ([(2,3),(6,8),(7,9)],false), ([(0,1),(6,7)],true)], 476768)
theorem r333_ok : Nat.card {f : D 10 // ∀ g ∈ r333.1, gEl 10 g • f = f} = r333.2 :=
  card_fixed_dual (sy := [none]) (piv := pivHigh) (by native_decide)

def r387 : Gens × ℕ := ([([(2,4),(3,5)],false), ([],true), ([(6,8),(7,9)],false), ([(2,3),(6,7)],false)], 427740)
theorem r387_ok : Nat.card {f : D 10 // ∀ g ∈ r387.1, gEl 10 g • f = f} = r387.2 :=
  card_fixed_dual (sy := [some [(2,3),(4,5),(6,7),(8,9)], some [(0,1)], some [(2,6),(3,7),(4,8),(5,9)], some [(0,1)], none, some [(0,1)], some [(5,9),(4,8),(3,7),(2,6)], some [(0,1)], some [(8,9),(6,7),(4,5),(2,3)]]) (piv := pivHigh) (by native_decide)

def r394 : Gens × ℕ := ([([(2,4),(3,5)],false), ([(0,1),(2,6),(3,7),(4,8),(5,9)],false), ([(2,3),(6,7)],false)], 2546708)
theorem r394_ok : Nat.card {f : D 10 // ∀ g ∈ r394.1, gEl 10 g • f = f} = r394.2 :=
  card_fixed_dual (sy := [some [(2,3),(4,5),(6,7),(8,9)], some [(0,1)], none, some [(0,1)], some [(8,9),(6,7),(4,5),(2,3)]]) (piv := pivHigh) (by native_decide)

def r396 : Gens × ℕ := ([([(2,4),(3,5)],false), ([(0,1),(2,6),(3,7),(4,8),(5,9),(6,7)],false)], 1626596)
theorem r396_ok : Nat.card {f : D 10 // ∀ g ∈ r396.1, gEl 10 g • f = f} = r396.2 :=
  card_fixed_dual (sy := [some [(2,3),(4,5),(6,7),(8,9)], some [(0,1)], none, some [(0,1)], some [(8,9),(6,7),(4,5),(2,3)]]) (piv := pivHigh) (by native_decide)

def r406 : Gens × ℕ := ([([(2,6),(3,7),(4,8),(5,9)],false), ([],true), ([(2,8),(3,9),(4,6),(5,7),(6,9),(7,8),(8,9)],false), ([(2,3),(4,5)],false)], 4500)
theorem r406_ok : Nat.card {f : D 10 // ∀ g ∈ r406.1, gEl 10 g • f = f} = r406.2 :=
  card_fixed_dual (sy := [some [(2,3),(4,5),(6,7),(8,9)], some [(0,1)], none, some [(0,1)], some [(8,9),(6,7),(4,5),(2,3)]]) (piv := pivHigh) (by native_decide)

def r426 : Gens × ℕ := ([([],true), ([(2,4),(3,5),(4,5)],false), ([(2,3),(6,7)],false), ([(2,3),(6,8),(7,9)],false)], 258456)
theorem r426_ok : Nat.card {f : D 10 // ∀ g ∈ r426.1, gEl 10 g • f = f} = r426.2 :=
  card_fixed_dual (sy := [some [(2,3),(4,5),(6,7),(8,9)], some [(0,1)], none, some [(0,1)], some [(8,9),(6,7),(4,5),(2,3)]]) (piv := pivHigh) (by native_decide)

def r433 : Gens × ℕ := ([([(2,4),(3,5),(4,5)],false), ([(2,6),(3,7),(4,8),(5,9)],true), ([(2,3),(6,7)],false)], 226972)
theorem r433_ok : Nat.card {f : D 10 // ∀ g ∈ r433.1, gEl 10 g • f = f} = r433.2 :=
  card_fixed_dual (sy := [some [(2,3),(4,5),(6,7),(8,9)], some [(0,1)], none, some [(0,1)], some [(8,9),(6,7),(4,5),(2,3)]]) (piv := pivHigh) (by native_decide)

def r452 : Gens × ℕ := ([([(2,3)],false), ([(2,4),(3,5)],false), ([(2,6),(3,7),(4,8),(5,9)],false)], 3746844)
theorem r452_ok : Nat.card {f : D 10 // ∀ g ∈ r452.1, gEl 10 g • f = f} = r452.2 :=
  card_fixed_dual (sy := [some [(2,3),(4,5),(6,7),(8,9)], some [(0,1)], none, some [(0,1)], some [(8,9),(6,7),(4,5),(2,3)]]) (piv := pivHigh) (by native_decide)

def r460 : Gens × ℕ := ([([(2,3)],false), ([(2,6),(3,7),(4,8),(5,9)],false), ([(2,4),(3,5)],true)], 13968)
theorem r460_ok : Nat.card {f : D 10 // ∀ g ∈ r460.1, gEl 10 g • f = f} = r460.2 :=
  card_fixed_dual (sy := [some [(2,3),(4,5),(6,7),(8,9)], some [(0,1)], none, some [(0,1)], some [(8,9),(6,7),(4,5),(2,3)]]) (piv := pivHigh) (by native_decide)

def r479 : Gens × ℕ := ([([(2,4),(3,5),(4,5)],false), ([(2,6),(3,7),(4,8),(5,9),(6,7)],false), ([(0,1),(2,3)],false)], 88708)
theorem r479_ok : Nat.card {f : D 10 // ∀ g ∈ r479.1, gEl 10 g • f = f} = r479.2 :=
  card_fixed_dual (sy := [some [(2,3),(4,5),(6,7),(8,9)], some [(0,1)], none, some [(0,1)], some [(8,9),(6,7),(4,5),(2,3)]]) (piv := pivHigh) (by native_decide)

end Dedekind.M10mod32
