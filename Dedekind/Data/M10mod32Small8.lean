import Dedekind.Dual

/-! Generated file. Certified fixed-point counts. -/

namespace Dedekind.M10mod32

def r59 : Gens × ℕ := ([([(6,8),(7,9),(8,9)],false), ([(6,9),(7,8),(8,9)],false), ([(4,5)],false), ([(2,3)],false), ([(2,4),(3,5)],true), ([(2,5),(3,4)],true)], 114091664)
theorem r59_ok : Nat.card {f : D 10 // ∀ g ∈ r59.1, gEl 10 g • f = f} = r59.2 :=
  card_fixed_dual (sy := [some [(0,1)], some [(8,9)], some [(0,1)], some [(2,4),(3,5)], some [(8,9)], some [(0,1)], some [(8,9)], none, some [(8,9)], some [(0,1)], some [(8,9)], some [(3,5),(2,4)], some [(0,1)], some [(8,9)], some [(0,1)]]) (piv := pivHigh) (by native_decide)

def r60 : Gens × ℕ := ([([(8,9)],false), ([(6,7)],false), ([(6,8),(7,9)],true), ([(6,9),(7,8)],true), ([(2,3),(4,5)],false), ([(0,1),(4,5)],false), ([(0,1),(2,3)],false)], 2279920508)
theorem r60_ok : Nat.card {f : D 10 // ∀ g ∈ r60.1, gEl 10 g • f = f} = r60.2 :=
  card_fixed_dual (sy := [some [(0,1)], some [(2,4),(3,5)], some [(2,3)], some [(0,2),(1,3)], some [(0,1)], some [(0,4),(1,5)], some [(4,5)], some [(2,4),(3,5)], some [(2,3)], some [(0,2),(1,3)], some [(0,1)], some [(6,8),(7,9)], some [(0,1)], some [(0,4),(1,5)], some [(4,5)], some [(2,4),(3,5)], some [(2,3)], some [(0,2),(1,3)], some [(0,1)], some [(0,4),(1,5)], some [(4,5)], some [(2,4),(3,5)], some [(2,3)], none, some [(2,3)], some [(3,5),(2,4)], some [(4,5)], some [(1,5),(0,4)], some [(0,1)], some [(1,3),(0,2)], some [(2,3)], some [(3,5),(2,4)], some [(4,5)], some [(1,5),(0,4)], some [(0,1)], some [(7,9),(6,8)], some [(0,1)], some [(1,3),(0,2)], some [(2,3)], some [(3,5),(2,4)], some [(4,5)], some [(1,5),(0,4)], some [(0,1)], some [(1,3),(0,2)], some [(2,3)], some [(3,5),(2,4)], some [(0,1)]]) (piv := pivHigh) (by native_decide)

def r70 : Gens × ℕ := ([([(4,5)],true), ([(2,3)],false), ([(8,9)],true), ([(6,7)],true), ([(6,8),(7,9)],false), ([(6,9),(7,8)],false)], 452946492)
theorem r70_ok : Nat.card {f : D 10 // ∀ g ∈ r70.1, gEl 10 g • f = f} = r70.2 :=
  card_fixed_dual (sy := [some [(8,9)], some [(0,1)], some [(4,5)], none, some [(4,5)], some [(0,1)], some [(8,9)]]) (piv := pivHigh) (by native_decide)

def r85 : Gens × ℕ := ([([(6,8),(7,9),(8,9)],true), ([(6,9),(7,8),(8,9)],true), ([(4,5)],false), ([(2,3)],false), ([(2,4),(3,5),(8,9)],false), ([(2,4),(3,5),(6,7)],false), ([(2,5),(3,4),(8,9)],false), ([(2,5),(3,4),(6,7)],false)], 350067884)
theorem r85_ok : Nat.card {f : D 10 // ∀ g ∈ r85.1, gEl 10 g • f = f} = r85.2 :=
  card_fixed_dual (sy := [some [(0,1)], some [(8,9)], some [(0,1)], some [(6,8),(7,9)], some [(6,7)], some [(0,1)], some [(6,7)], none, some [(6,7)], some [(0,1)], some [(6,7)], some [(7,9),(6,8)], some [(0,1)], some [(8,9)], some [(0,1)]]) (piv := pivHigh) (by native_decide)

def r106 : Gens × ℕ := ([([(2,4),(3,5)],false), ([(2,6),(3,7),(4,8),(5,9)],false), ([(2,5),(3,4)],true)], 201616)
theorem r106_ok : Nat.card {f : D 10 // ∀ g ∈ r106.1, gEl 10 g • f = f} = r106.2 :=
  card_fixed_dual (sy := [none]) (piv := pivHigh) (by native_decide)

def r128 : Gens × ℕ := ([([(2,3),(4,5)],true), ([(0,1)],true), ([(6,8),(7,9)],false), ([(6,9),(7,8)],false), ([(4,5),(8,9)],false), ([(4,5),(6,7)],false)], 10107780)
theorem r128_ok : Nat.card {f : D 10 // ∀ g ∈ r128.1, gEl 10 g • f = f} = r128.2 :=
  card_fixed_dual (sy := [some [(8,9)], some [(0,1)], some [(8,9)], none, some [(8,9)], some [(0,1)], some [(8,9)]]) (piv := pivHigh) (by native_decide)

def r144 : Gens × ℕ := ([([(6,8),(7,9),(8,9)],false), ([(6,9),(7,8),(8,9)],false), ([(2,4),(3,5)],false), ([(2,5),(3,4)],false), ([(4,5),(8,9)],false), ([(4,5),(6,7)],false), ([(2,3),(8,9)],false), ([(2,3),(6,7)],false)], 102021748324)
theorem r144_ok : Nat.card {f : D 10 // ∀ g ∈ r144.1, gEl 10 g • f = f} = r144.2 :=
  card_fixed_dual (sy := [some [(0,1)], some [(4,5)], some [(0,1)], none, some [(0,1)], some [(4,5)], some [(0,1)]]) (piv := pivHigh) (by native_decide)

def r149 : Gens × ℕ := ([([(2,4),(3,5)],false), ([(2,5),(3,4)],false), ([(0,1),(8,9)],false), ([(0,1),(6,7)],false), ([(4,5),(6,8),(7,9)],false), ([(4,5),(6,9),(7,8)],false), ([(2,3),(6,8),(7,9)],false), ([(2,3),(6,9),(7,8)],false)], 4063286408)
theorem r149_ok : Nat.card {f : D 10 // ∀ g ∈ r149.1, gEl 10 g • f = f} = r149.2 :=
  card_fixed_dual (sy := [some [(6,7)], some [(2,3)], some [(6,7)], none, some [(6,7)], some [(2,3)], some [(6,7)]]) (piv := pivHigh) (by native_decide)

def r152 : Gens × ℕ := ([([(6,8),(7,9),(8,9)],true), ([(6,9),(7,8),(8,9)],true), ([(2,4),(3,5)],false), ([(2,5),(3,4)],false), ([(4,5),(8,9)],true), ([(4,5),(6,7)],true), ([(2,3),(8,9)],true), ([(2,3),(6,7)],true)], 9174620)
theorem r152_ok : Nat.card {f : D 10 // ∀ g ∈ r152.1, gEl 10 g • f = f} = r152.2 :=
  card_fixed_dual (sy := [some [(0,1)], some [(8,9)], some [(0,1)], some [(4,5)], some [(6,7)], some [(0,1)], some [(6,7)], none, some [(6,7)], some [(0,1)], some [(6,7)], some [(4,5)], some [(0,1)], some [(8,9)], some [(0,1)]]) (piv := pivHigh) (by native_decide)

def r167 : Gens × ℕ := ([([(2,4),(3,5)],false), ([(2,3),(6,8),(7,9)],true), ([(0,1),(6,8),(7,9),(8,9)],false)], 826536)
theorem r167_ok : Nat.card {f : D 10 // ∀ g ∈ r167.1, gEl 10 g • f = f} = r167.2 :=
  card_fixed_dual (sy := [none]) (piv := pivHigh) (by native_decide)

def r177 : Gens × ℕ := ([([(6,8),(7,9),(8,9)],false), ([(6,9),(7,8),(8,9)],false), ([(2,4),(3,5),(4,5)],false), ([(2,5),(3,4),(4,5)],false), ([(2,6),(3,7),(4,8),(5,9)],false), ([(2,7),(3,6),(4,9),(5,8)],false), ([(2,8),(3,9),(4,7),(5,6)],false), ([(2,9),(3,8),(4,6),(5,7)],false)], 3746844)
theorem r177_ok : Nat.card {f : D 10 // ∀ g ∈ r177.1, gEl 10 g • f = f} = r177.2 :=
  card_fixed_dual (sy := [some [(0,1)], some [(2,3),(6,7)], some [(0,1)], none, some [(0,1)], some [(6,7),(2,3)], some [(0,1)]]) (piv := pivHigh) (by native_decide)

def r203 : Gens × ℕ := ([([(0,1)],false), ([(2,6),(3,7),(4,8),(5,9),(6,8),(7,9),(8,9)],false), ([(2,6),(3,7),(4,8),(5,9),(6,9),(7,8),(8,9)],false), ([(2,7),(3,6),(4,9),(5,8),(6,9),(7,8),(8,9)],false), ([(2,7),(3,6),(4,9),(5,8),(6,8),(7,9),(8,9)],false), ([(2,8),(3,9),(4,7),(5,6),(6,8),(7,9),(8,9)],false), ([(2,8),(3,9),(4,7),(5,6),(6,9),(7,8),(8,9)],false), ([(2,9),(3,8),(4,6),(5,7),(6,9),(7,8),(8,9)],false), ([(2,9),(3,8),(4,6),(5,7),(6,8),(7,9),(8,9)],false)], 1958904)
theorem r203_ok : Nat.card {f : D 10 // ∀ g ∈ r203.1, gEl 10 g • f = f} = r203.2 :=
  card_fixed_dual (sy := [some [(2,3),(6,7)], some [(2,4),(3,5),(6,7)], some [(4,5),(6,7)], none, some [(6,7),(4,5)], some [(6,7),(3,5),(2,4)], some [(6,7),(2,3)]]) (piv := pivHigh) (by native_decide)

def r222 : Gens × ℕ := ([([],true), ([(4,5),(6,8),(7,9)],false), ([(4,5),(6,9),(7,8)],false), ([(2,3),(6,8),(7,9)],false), ([(2,3),(6,9),(7,8)],false), ([(2,4),(3,5),(8,9)],false), ([(2,4),(3,5),(6,7)],false), ([(2,5),(3,4),(8,9)],false), ([(2,5),(3,4),(6,7)],false)], 3286808)
theorem r222_ok : Nat.card {f : D 10 // ∀ g ∈ r222.1, gEl 10 g • f = f} = r222.2 :=
  card_fixed_dual (sy := [some [(0,1)], some [(8,9)], some [(0,1)], some [(4,5)], some [(6,7)], some [(0,1)], some [(6,7)], some [(2,9),(3,8),(4,7),(5,6)], some [(0,1)], some [(4,5)], some [(0,1)], some [(6,7)], some [(2,3)], some [(0,1)], some [(2,3)], none, some [(2,3)], some [(0,1)], some [(2,3)], some [(6,7)], some [(0,1)], some [(4,5)], some [(0,1)], some [(5,6),(4,7),(3,8),(2,9)], some [(6,7)], some [(0,1)], some [(6,7)], some [(4,5)], some [(0,1)], some [(8,9)], some [(0,1)]]) (piv := pivHigh) (by native_decide)

def r228 : Gens × ℕ := ([([(8,9)],true), ([(6,7)],true), ([(6,8),(7,9)],true), ([(6,9),(7,8)],true), ([(4,5)],true), ([(2,3)],true)], 133846164)
theorem r228_ok : Nat.card {f : D 10 // ∀ g ∈ r228.1, gEl 10 g • f = f} = r228.2 :=
  card_fixed_dual (sy := [some [(8,9)], some [(0,1)], some [(4,5)], some [(2,4),(3,5)], some [(0,1)], some [(2,3)], some [(0,1)], none, some [(0,1)], some [(2,3)], some [(0,1)], some [(3,5),(2,4)], some [(4,5)], some [(0,1)], some [(8,9)]]) (piv := pivHigh) (by native_decide)

def r229 : Gens × ℕ := ([([(6,8),(7,9),(8,9)],false), ([(6,9),(7,8),(8,9)],false), ([(0,1),(2,3),(4,5),(8,9)],false), ([(0,1),(2,3),(4,5),(6,7)],false), ([(2,3),(4,5)],false), ([(0,1),(4,5)],false), ([(0,1),(2,3)],false)], 1968185215968)
theorem r229_ok : Nat.card {f : D 10 // ∀ g ∈ r229.1, gEl 10 g • f = f} = r229.2 :=
  card_fixed_dual (sy := [some [(0,1)], some [(2,4),(3,5)], some [(2,3)], some [(0,2),(1,3)], some [(0,1)], some [(0,4),(1,5)], some [(4,5)], some [(2,4),(3,5)], some [(2,3)], some [(0,2),(1,3)], some [(0,1)], none, some [(0,1)], some [(1,3),(0,2)], some [(2,3)], some [(3,5),(2,4)], some [(4,5)], some [(1,5),(0,4)], some [(0,1)], some [(1,3),(0,2)], some [(2,3)], some [(3,5),(2,4)], some [(0,1)]]) (piv := pivHigh) (by native_decide)

def r230 : Gens × ℕ := ([([(6,8),(7,9),(8,9)],false), ([(6,9),(7,8),(8,9)],false), ([(2,4),(3,5),(4,5)],false), ([(2,5),(3,4),(4,5)],false), ([(0,1),(4,5)],false), ([(0,1),(2,3)],false)], 188791008)
theorem r230_ok : Nat.card {f : D 10 // ∀ g ∈ r230.1, gEl 10 g • f = f} = r230.2 :=
  card_fixed_dual (sy := [some [(4,5)], some [(8,9)], some [(0,1)], none, some [(0,1)], some [(8,9)], some [(4,5)]]) (piv := pivHigh) (by native_decide)

def r244 : Gens × ℕ := ([([(2,4),(3,5),(4,5)],false), ([(2,5),(3,4),(4,5)],false), ([(0,1),(6,8),(7,9),(8,9)],false), ([(0,1),(6,9),(7,8),(8,9)],false), ([(4,5),(8,9)],false), ([(4,5),(6,7)],false), ([(2,3),(8,9)],false), ([(2,3),(6,7)],false)], 4475379180)
theorem r244_ok : Nat.card {f : D 10 // ∀ g ∈ r244.1, gEl 10 g • f = f} = r244.2 :=
  card_fixed_dual (sy := [some [(0,1)], some [(4,5)], some [(0,1)], none, some [(0,1)], some [(4,5)], some [(0,1)]]) (piv := pivHigh) (by native_decide)

def r253 : Gens × ℕ := ([([(2,4),(3,5),(4,5)],false), ([(6,7)],true), ([(2,3),(6,8),(7,9),(8,9)],false)], 258456)
theorem r253_ok : Nat.card {f : D 10 // ∀ g ∈ r253.1, gEl 10 g • f = f} = r253.2 :=
  card_fixed_dual (sy := [none]) (piv := pivHigh) (by native_decide)

def r262 : Gens × ℕ := ([([(2,4),(3,5),(4,5)],false), ([(2,3),(6,8),(7,9)],true), ([(0,1),(6,8),(7,9),(8,9)],false)], 77840)
theorem r262_ok : Nat.card {f : D 10 // ∀ g ∈ r262.1, gEl 10 g • f = f} = r262.2 :=
  card_fixed_dual (sy := [none]) (piv := pivHigh) (by native_decide)

def r265 : Gens × ℕ := ([([(8,9)],true), ([(6,7)],true), ([(4,5)],true), ([(2,3)],true), ([(2,4),(3,5),(6,8),(7,9)],true), ([(2,4),(3,5),(6,9),(7,8)],true), ([(2,5),(3,4),(6,8),(7,9)],true), ([(2,5),(3,4),(6,9),(7,8)],true)], 5926252)
theorem r265_ok : Nat.card {f : D 10 // ∀ g ∈ r265.1, gEl 10 g • f = f} = r265.2 :=
  card_fixed_dual (sy := [some [(0,1)], some [(4,5)], some [(0,1)], some [(2,4),(3,5)], some [(0,1)], some [(6,7)], some [(0,1)], some [(2,8),(3,9),(4,6),(5,7)], some [(0,1)], some [(6,7)], some [(0,1)], some [(6,8),(7,9)], some [(0,1)], some [(8,9)], some [(0,1)], none, some [(0,1)], some [(8,9)], some [(0,1)], some [(7,9),(6,8)], some [(0,1)], some [(6,7)], some [(0,1)], some [(5,7),(4,6),(3,9),(2,8)], some [(0,1)], some [(6,7)], some [(0,1)], some [(3,5),(2,4)], some [(0,1)], some [(4,5)], some [(0,1)]]) (piv := pivHigh) (by native_decide)

def r321 : Gens × ℕ := ([([(2,6),(3,7),(4,8),(5,9)],true), ([(2,8),(3,9),(4,6),(5,7),(6,9),(7,8),(8,9)],false), ([(2,3),(4,5)],false)], 11424)
theorem r321_ok : Nat.card {f : D 10 // ∀ g ∈ r321.1, gEl 10 g • f = f} = r321.2 :=
  card_fixed_dual (sy := [none]) (piv := pivHigh) (by native_decide)

def r356 : Gens × ℕ := ([([(2,3)],false), ([(2,4),(3,5)],false), ([(6,8),(7,9)],false), ([(0,1),(6,7)],false)], 660676360)
theorem r356_ok : Nat.card {f : D 10 // ∀ g ∈ r356.1, gEl 10 g • f = f} = r356.2 :=
  card_fixed_dual (sy := [some [(2,3),(4,5),(6,7),(8,9)], some [(0,1)], none, some [(0,1)], some [(8,9),(6,7),(4,5),(2,3)]]) (piv := pivHigh) (by native_decide)

def r366 : Gens × ℕ := ([([(2,3)],false), ([(2,6),(3,7),(4,8),(5,9)],false), ([(2,8),(3,9),(4,6),(5,7)],true)], 4892832)
theorem r366_ok : Nat.card {f : D 10 // ∀ g ∈ r366.1, gEl 10 g • f = f} = r366.2 :=
  card_fixed_dual (sy := [some [(2,3),(4,5),(6,7),(8,9)], some [(0,1)], none, some [(0,1)], some [(8,9),(6,7),(4,5),(2,3)]]) (piv := pivHigh) (by native_decide)

def r388 : Gens × ℕ := ([([(2,4),(3,5)],false), ([],true), ([(2,3),(6,7)],false), ([(2,3),(6,8),(7,9)],false)], 258456)
theorem r388_ok : Nat.card {f : D 10 // ∀ g ∈ r388.1, gEl 10 g • f = f} = r388.2 :=
  card_fixed_dual (sy := [some [(2,3),(4,5),(6,7),(8,9)], some [(0,1)], none, some [(0,1)], some [(8,9),(6,7),(4,5),(2,3)]]) (piv := pivHigh) (by native_decide)

def r390 : Gens × ℕ := ([([(0,2),(1,3)],false), ([(0,1),(8,9)],false), ([(4,6),(5,7)],false), ([(0,1),(4,5)],false)], 283393656)
theorem r390_ok : Nat.card {f : D 10 // ∀ g ∈ r390.1, gEl 10 g • f = f} = r390.2 :=
  card_fixed_dual (sy := [some [(0,1),(2,3)], some [(8,9)], none, some [(8,9)], some [(2,3),(0,1)]]) (piv := pivHigh) (by native_decide)

def r414 : Gens × ℕ := ([([(2,6),(3,7),(4,8),(5,9)],false), ([(2,3)],true), ([(2,8),(3,9),(4,6),(5,7),(8,9)],false)], 12272)
theorem r414_ok : Nat.card {f : D 10 // ∀ g ∈ r414.1, gEl 10 g • f = f} = r414.2 :=
  card_fixed_dual (sy := [some [(2,3),(4,5),(6,7),(8,9)], some [(0,1)], none, some [(0,1)], some [(8,9),(6,7),(4,5),(2,3)]]) (piv := pivHigh) (by native_decide)

def r418 : Gens × ℕ := ([([(2,6),(3,7),(4,8),(5,9)],false), ([(2,4),(3,5)],true), ([(2,7),(3,6),(4,8),(5,9),(6,8),(7,9)],false)], 2516)
theorem r418_ok : Nat.card {f : D 10 // ∀ g ∈ r418.1, gEl 10 g • f = f} = r418.2 :=
  card_fixed_dual (sy := [some [(2,3),(4,5),(6,7),(8,9)], some [(0,1)], none, some [(0,1)], some [(8,9),(6,7),(4,5),(2,3)]]) (piv := pivHigh) (by native_decide)

def r420 : Gens × ℕ := ([([(2,6),(3,7),(4,8),(5,9)],false), ([(0,1),(2,4),(3,5),(4,5)],false), ([(2,8),(3,9),(4,6),(5,7),(6,9),(7,8),(8,9)],false)], 176052)
theorem r420_ok : Nat.card {f : D 10 // ∀ g ∈ r420.1, gEl 10 g • f = f} = r420.2 :=
  card_fixed_dual (sy := [some [(2,3),(4,5),(6,7),(8,9)], some [(0,1)], none, some [(0,1)], some [(8,9),(6,7),(4,5),(2,3)]]) (piv := pivHigh) (by native_decide)

def r424 : Gens × ℕ := ([([(0,1)],false), ([(2,6),(3,7),(4,8),(5,9),(6,8),(7,9)],false), ([(2,7),(3,6),(4,8),(5,9),(6,8),(7,9)],false)], 1087148)
theorem r424_ok : Nat.card {f : D 10 // ∀ g ∈ r424.1, gEl 10 g • f = f} = r424.2 :=
  card_fixed_dual (sy := [some [(4,5),(6,7),(8,9)], some [(2,3)], none, some [(2,3)], some [(8,9),(6,7),(4,5)]]) (piv := pivHigh) (by native_decide)

def r434 : Gens × ℕ := ([([(2,4),(3,5),(4,5)],false), ([(0,1),(2,6),(3,7),(4,8),(5,9),(6,7)],false)], 1144212)
theorem r434_ok : Nat.card {f : D 10 // ∀ g ∈ r434.1, gEl 10 g • f = f} = r434.2 :=
  card_fixed_dual (sy := [some [(2,3),(4,5),(6,7),(8,9)], some [(0,1)], none, some [(0,1)], some [(8,9),(6,7),(4,5),(2,3)]]) (piv := pivHigh) (by native_decide)

def r450 : Gens × ℕ := ([([(0,1),(2,6),(3,7),(4,8),(5,9)],false), ([(2,6),(3,7),(4,8),(5,9),(6,8),(7,9),(8,9)],false), ([(2,8),(3,9),(4,6),(5,7),(6,9),(7,8),(8,9)],false)], 162932)
theorem r450_ok : Nat.card {f : D 10 // ∀ g ∈ r450.1, gEl 10 g • f = f} = r450.2 :=
  card_fixed_dual (sy := [some [(2,3),(4,5),(6,7),(8,9)], some [(0,1)], none, some [(0,1)], some [(8,9),(6,7),(4,5),(2,3)]]) (piv := pivHigh) (by native_decide)

def r474 : Gens × ℕ := ([([(2,6),(3,7),(4,8),(5,9)],false), ([],true), ([(2,4),(3,5),(4,5)],false), ([(2,7),(3,6),(4,8),(5,9)],false)], 1440)
theorem r474_ok : Nat.card {f : D 10 // ∀ g ∈ r474.1, gEl 10 g • f = f} = r474.2 :=
  card_fixed_dual (sy := [some [(6,7)], some [(0,1)], some [(2,3),(4,5),(8,9)], some [(0,1)], none, some [(0,1)], some [(8,9),(4,5),(2,3)], some [(0,1)], some [(6,7)]]) (piv := pivHigh) (by native_decide)

end Dedekind.M10mod32
