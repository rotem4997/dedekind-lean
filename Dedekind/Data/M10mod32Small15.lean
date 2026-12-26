import Dedekind.Dual

/-! Generated file. Certified fixed-point counts. -/

namespace Dedekind.M10mod32

def r4 : Gens × ℕ := ([([],true), ([(2,3),(4,5)],false), ([(8,9)],false), ([(6,7)],false), ([(6,8),(7,9)],false), ([(6,9),(7,8)],false)], 1134168352)
theorem r4_ok : Nat.card {f : D 10 // ∀ g ∈ r4.1, gEl 10 g • f = f} = r4.2 :=
  card_fixed_dual (sy := [some [(0,1)], some [(4,5)], some [(0,1)], some [(2,4),(3,5)], some [(2,3)], some [(0,1)], some [(2,3)], none, some [(2,3)], some [(0,1)], some [(2,3)], some [(3,5),(2,4)], some [(0,1)], some [(4,5)], some [(0,1)]]) (piv := pivHigh) (by native_decide)

def r23 : Gens × ℕ := ([([],true), ([(6,8),(7,9),(8,9)],false), ([(6,9),(7,8),(8,9)],false), ([(4,5)],false), ([(2,3)],false)], 133846164)
theorem r23_ok : Nat.card {f : D 10 // ∀ g ∈ r23.1, gEl 10 g • f = f} = r23.2 :=
  card_fixed_dual (sy := [some [(8,9)], some [(0,1)], some [(8,9)], some [(2,4),(3,5)], some [(0,1)], some [(8,9)], some [(0,1)], none, some [(0,1)], some [(8,9)], some [(0,1)], some [(3,5),(2,4)], some [(8,9)], some [(0,1)], some [(8,9)]]) (piv := pivHigh) (by native_decide)

def r26 : Gens × ℕ := ([([(4,5)],false), ([(2,3)],true), ([(8,9)],false), ([(6,7)],false), ([(6,8),(7,9)],true), ([(6,9),(7,8)],true)], 3349584600)
theorem r26_ok : Nat.card {f : D 10 // ∀ g ∈ r26.1, gEl 10 g • f = f} = r26.2 :=
  card_fixed_dual (sy := [some [(0,1)], some [(2,3)], some [(0,1)], none, some [(0,1)], some [(2,3)], some [(0,1)]]) (piv := pivHigh) (by native_decide)

def r35 : Gens × ℕ := ([([(4,5)],false), ([(8,9)],false), ([(6,7)],false), ([(2,3),(6,8),(7,9)],true), ([(2,3),(6,9),(7,8)],true), ([(0,1),(6,8),(7,9)],true), ([(0,1),(6,9),(7,8)],true)], 11413118248)
theorem r35_ok : Nat.card {f : D 10 // ∀ g ∈ r35.1, gEl 10 g • f = f} = r35.2 :=
  card_fixed_dual (sy := [some [(0,1)], some [(0,2),(1,3)], some [(0,1)], some [(6,9),(7,8)], some [(0,1)], some [(0,2),(1,3)], some [(2,3)], none, some [(2,3)], some [(1,3),(0,2)], some [(0,1)], some [(7,8),(6,9)], some [(0,1)], some [(1,3),(0,2)], some [(0,1)]]) (piv := pivHigh) (by native_decide)

def r75 : Gens × ℕ := ([([(4,5)],true), ([(0,1)],false), ([(6,8),(7,9),(8,9)],false), ([(6,9),(7,8),(8,9)],false), ([(2,3),(8,9)],true), ([(2,3),(6,7)],true)], 5490288)
theorem r75_ok : Nat.card {f : D 10 // ∀ g ∈ r75.1, gEl 10 g • f = f} = r75.2 :=
  card_fixed_dual (sy := [some [(4,5)], some [(2,3)], some [(4,5)], none, some [(4,5)], some [(2,3)], some [(4,5)]]) (piv := pivHigh) (by native_decide)

def r77 : Gens × ℕ := ([([(4,5)],true), ([(0,1)],false), ([(6,8),(7,9),(8,9)],true), ([(6,9),(7,8),(8,9)],true), ([(2,3),(8,9)],false), ([(2,3),(6,7)],false)], 15912920)
theorem r77_ok : Nat.card {f : D 10 // ∀ g ∈ r77.1, gEl 10 g • f = f} = r77.2 :=
  card_fixed_dual (sy := [some [(4,5)], some [(8,9)], some [(4,5)], none, some [(4,5)], some [(8,9)], some [(4,5)]]) (piv := pivHigh) (by native_decide)

def r108 : Gens × ℕ := ([([(0,1)],false), ([(2,4),(3,5)],false), ([(2,5),(3,4)],false), ([(4,5),(6,7),(8,9)],false), ([(4,5),(6,9),(7,8)],false), ([(2,3),(6,7),(8,9)],false), ([(2,3),(6,9),(7,8)],false)], 38527049272)
theorem r108_ok : Nat.card {f : D 10 // ∀ g ∈ r108.1, gEl 10 g • f = f} = r108.2 :=
  card_fixed_dual (sy := [some [(7,9)], some [(4,5)], some [(6,8)], none, some [(6,8)], some [(4,5)], some [(7,9)]]) (piv := pivHigh) (by native_decide)

def r124 : Gens × ℕ := ([([(2,4),(3,5)],false), ([(2,5),(3,4)],false), ([(0,1),(6,7),(8,9)],false), ([(0,1),(6,9),(7,8)],false), ([(0,1),(4,5)],false), ([(0,1),(2,3)],false)], 12267950532)
theorem r124_ok : Nat.card {f : D 10 // ∀ g ∈ r124.1, gEl 10 g • f = f} = r124.2 :=
  card_fixed_dual (sy := [some [(4,5)], some [(7,9)], some [(0,1)], none, some [(0,1)], some [(7,9)], some [(4,5)]]) (piv := pivHigh) (by native_decide)

def r165 : Gens × ℕ := ([([(2,4),(3,5)],false), ([(0,1),(2,3),(6,8),(7,9)],false), ([(6,8),(7,9),(8,9)],true)], 1489060)
theorem r165_ok : Nat.card {f : D 10 // ∀ g ∈ r165.1, gEl 10 g • f = f} = r165.2 :=
  card_fixed_dual (sy := [none]) (piv := pivHigh) (by native_decide)

def r171 : Gens × ℕ := ([([(8,9)],false), ([(2,3),(6,7)],false), ([(2,3),(4,5)],false), ([(0,1),(6,7)],false), ([(0,1),(4,5)],false), ([(0,2),(1,3),(4,6),(5,7)],false), ([(0,2),(1,3),(4,7),(5,6)],false), ([(0,3),(1,2),(4,6),(5,7)],false), ([(0,3),(1,2),(4,7),(5,6)],false)], 47525015560)
theorem r171_ok : Nat.card {f : D 10 // ∀ g ∈ r171.1, gEl 10 g • f = f} = r171.2 :=
  card_fixed_dual (sy := [some [(0,1)], some [(4,7),(5,6)], some [(4,5)], some [(0,4),(1,5),(2,6),(3,7)], some [(0,1)], some [(0,2),(1,3)], some [(2,3)], none, some [(2,3)], some [(1,3),(0,2)], some [(0,1)], some [(3,7),(2,6),(1,5),(0,4)], some [(4,5)], some [(5,6),(4,7)], some [(0,1)]]) (piv := pivHigh) (by native_decide)

def r182 : Gens × ℕ := ([([(2,4),(3,5),(6,8),(7,9)],false), ([(2,4),(3,5),(6,9),(7,8)],false), ([(2,5),(3,4),(6,8),(7,9)],false), ([(2,5),(3,4),(6,9),(7,8)],false), ([(2,6),(3,7),(4,8),(5,9)],false), ([(2,6),(3,7),(4,9),(5,8)],false), ([(2,7),(3,6),(4,8),(5,9)],false), ([(2,7),(3,6),(4,9),(5,8)],false), ([(2,8),(3,9),(4,6),(5,7)],false), ([(2,8),(3,9),(4,7),(5,6)],false), ([(2,9),(3,8),(4,6),(5,7)],false), ([(2,9),(3,8),(4,7),(5,6)],false)], 1122930840)
theorem r182_ok : Nat.card {f : D 10 // ∀ g ∈ r182.1, gEl 10 g • f = f} = r182.2 :=
  card_fixed_dual (sy := [some [(0,1)], some [(4,5)], some [(0,1)], some [(2,5),(3,4)], some [(6,7)], some [(0,1)], some [(6,7)], some [(4,6),(5,7)], some [(4,5)], some [(0,1)], some [(4,5)], some [(4,8),(5,9)], some [(8,9)], some [(0,1)], some [(8,9)], some [(6,8),(7,9)], some [(6,7)], some [(0,1)], some [(6,7)], some [(4,6),(5,7)], some [(4,5)], some [(0,1)], some [(4,5)], none, some [(4,5)], some [(0,1)], some [(4,5)], some [(5,7),(4,6)], some [(6,7)], some [(0,1)], some [(6,7)], some [(7,9),(6,8)], some [(8,9)], some [(0,1)], some [(8,9)], some [(5,9),(4,8)], some [(4,5)], some [(0,1)], some [(4,5)], some [(5,7),(4,6)], some [(6,7)], some [(0,1)], some [(6,7)], some [(3,4),(2,5)], some [(0,1)], some [(4,5)], some [(0,1)]]) (piv := pivHigh) (by native_decide)

def r207 : Gens × ℕ := ([([(8,9)],false), ([(2,3),(4,6),(5,7),(6,7)],false), ([(2,3),(4,7),(5,6),(6,7)],false), ([(0,1),(4,6),(5,7),(6,7)],false), ([(0,1),(4,7),(5,6),(6,7)],false), ([(0,2),(1,3),(2,3),(6,7)],false), ([(0,2),(1,3),(2,3),(4,5)],false), ([(0,3),(1,2),(2,3),(6,7)],false), ([(0,3),(1,2),(2,3),(4,5)],false)], 399885936)
theorem r207_ok : Nat.card {f : D 10 // ∀ g ∈ r207.1, gEl 10 g • f = f} = r207.2 :=
  card_fixed_dual (sy := [some [(6,7)], some [(2,3)], some [(4,5)], some [(0,6),(1,7),(2,5),(3,4)], some [(2,3)], some [(6,7)], some [(0,1)], none, some [(0,1)], some [(6,7)], some [(2,3)], some [(3,4),(2,5),(1,7),(0,6)], some [(4,5)], some [(2,3)], some [(6,7)]]) (piv := pivHigh) (by native_decide)

def r221 : Gens × ℕ := ([([],true), ([(2,6),(3,7),(4,8),(5,9),(6,8),(7,9),(8,9)],false), ([(2,4),(3,5),(6,7)],false)], 13552)
theorem r221_ok : Nat.card {f : D 10 // ∀ g ∈ r221.1, gEl 10 g • f = f} = r221.2 :=
  card_fixed_dual (sy := [none]) (piv := pivHigh) (by native_decide)

def r234 : Gens × ℕ := ([([(6,8),(7,9),(8,9)],false), ([(6,9),(7,8),(8,9)],false), ([(4,5),(8,9)],false), ([(4,5),(6,7)],false), ([(2,3),(4,5)],true), ([(0,1),(4,5)],true)], 5490288)
theorem r234_ok : Nat.card {f : D 10 // ∀ g ∈ r234.1, gEl 10 g • f = f} = r234.2 :=
  card_fixed_dual (sy := [some [(8,9)], some [(0,1)], some [(6,7)], some [(0,2),(1,3)], some [(0,1)], some [(4,5)], some [(0,1)], none, some [(0,1)], some [(4,5)], some [(0,1)], some [(1,3),(0,2)], some [(6,7)], some [(0,1)], some [(8,9)]]) (piv := pivHigh) (by native_decide)

def r236 : Gens × ℕ := ([([(6,8),(7,9),(8,9)],false), ([(6,7)],true), ([(0,1),(4,5)],false), ([(0,1),(2,3)],false)], 1883980)
theorem r236_ok : Nat.card {f : D 10 // ∀ g ∈ r236.1, gEl 10 g • f = f} = r236.2 :=
  card_fixed_dual (sy := [none]) (piv := pivHigh) (by native_decide)

def r252 : Gens × ℕ := ([([(2,4),(3,5),(4,5)],false), ([(2,5),(3,4),(4,5)],false), ([(0,1),(8,9)],false), ([(0,1),(6,7)],false), ([(4,5),(6,8),(7,9),(8,9)],false), ([(4,5),(6,9),(7,8),(8,9)],false), ([(2,3),(6,8),(7,9),(8,9)],false), ([(2,3),(6,9),(7,8),(8,9)],false)], 188791008)
theorem r252_ok : Nat.card {f : D 10 // ∀ g ∈ r252.1, gEl 10 g • f = f} = r252.2 :=
  card_fixed_dual (sy := [some [(6,7)], some [(4,5)], some [(0,1)], none, some [(0,1)], some [(4,5)], some [(6,7)]]) (piv := pivHigh) (by native_decide)

def r263 : Gens × ℕ := ([([(2,4),(3,5),(4,5)],false), ([(2,3),(6,8),(7,9)],true), ([(0,1),(6,7)],true)], 77840)
theorem r263_ok : Nat.card {f : D 10 // ∀ g ∈ r263.1, gEl 10 g • f = f} = r263.2 :=
  card_fixed_dual (sy := [none]) (piv := pivHigh) (by native_decide)

def r275 : Gens × ℕ := ([([(0,1),(4,5)],false), ([(0,1),(2,3)],false), ([(0,1),(6,8),(7,9)],false), ([(0,1),(6,7)],true)], 19824368)
theorem r275_ok : Nat.card {f : D 10 // ∀ g ∈ r275.1, gEl 10 g • f = f} = r275.2 :=
  card_fixed_dual (sy := [none]) (piv := pivHigh) (by native_decide)

def r280 : Gens × ℕ := ([([(0,1),(2,3)],false), ([(6,8),(7,9)],true), ([(2,4),(3,5),(6,8),(7,9),(8,9)],false)], 391664)
theorem r280_ok : Nat.card {f : D 10 // ∀ g ∈ r280.1, gEl 10 g • f = f} = r280.2 :=
  card_fixed_dual (sy := [none]) (piv := pivHigh) (by native_decide)

def r286 : Gens × ℕ := ([([(2,3)],true), ([(2,4),(3,5),(6,8),(7,9)],false), ([(2,4),(3,5),(4,5),(6,7)],false)], 448352)
theorem r286_ok : Nat.card {f : D 10 // ∀ g ∈ r286.1, gEl 10 g • f = f} = r286.2 :=
  card_fixed_dual (sy := [none]) (piv := pivHigh) (by native_decide)

def r291 : Gens × ℕ := ([([(2,6),(3,7),(4,8),(5,9),(6,8),(7,9)],false), ([(2,6),(3,7),(4,8),(5,9),(6,9),(7,8)],false), ([(2,6),(3,7),(4,9),(5,8),(6,9),(7,8)],false), ([(2,6),(3,7),(4,9),(5,8),(6,8),(7,9)],false), ([(2,7),(3,6),(4,8),(5,9),(6,8),(7,9)],false), ([(2,7),(3,6),(4,8),(5,9),(6,9),(7,8)],false), ([(2,7),(3,6),(4,9),(5,8),(6,9),(7,8)],false), ([(2,7),(3,6),(4,9),(5,8),(6,8),(7,9)],false), ([(2,8),(3,9),(4,6),(5,7),(6,8),(7,9)],false), ([(2,8),(3,9),(4,6),(5,7),(6,9),(7,8)],false), ([(2,8),(3,9),(4,7),(5,6),(6,8),(7,9)],false), ([(2,8),(3,9),(4,7),(5,6),(6,9),(7,8)],false), ([(2,9),(3,8),(4,6),(5,7),(6,9),(7,8)],false), ([(2,9),(3,8),(4,6),(5,7),(6,8),(7,9)],false), ([(2,9),(3,8),(4,7),(5,6),(6,9),(7,8)],false), ([(2,9),(3,8),(4,7),(5,6),(6,8),(7,9)],false)], 110457688)
theorem r291_ok : Nat.card {f : D 10 // ∀ g ∈ r291.1, gEl 10 g • f = f} = r291.2 :=
  card_fixed_dual (sy := [some [(0,1)], some [(4,5)], some [(0,1)], some [(2,5),(3,4)], some [(6,7)], some [(0,1)], some [(6,7)], none, some [(6,7)], some [(0,1)], some [(6,7)], some [(3,4),(2,5)], some [(0,1)], some [(4,5)], some [(0,1)]]) (piv := pivHigh) (by native_decide)

def r293 : Gens × ℕ := ([([(2,6),(3,7),(4,8),(5,9),(6,8),(7,9)],false), ([(2,7),(3,6),(4,8),(5,9)],true)], 72896)
theorem r293_ok : Nat.card {f : D 10 // ∀ g ∈ r293.1, gEl 10 g • f = f} = r293.2 :=
  card_fixed_dual (sy := [none]) (piv := pivHigh) (by native_decide)

def r309 : Gens × ℕ := ([([(2,4),(3,5)],true), ([(2,4),(3,5),(6,8),(7,9)],false), ([(0,1),(2,3),(6,7)],false)], 438624)
theorem r309_ok : Nat.card {f : D 10 // ∀ g ∈ r309.1, gEl 10 g • f = f} = r309.2 :=
  card_fixed_dual (sy := [none]) (piv := pivHigh) (by native_decide)

def r337 : Gens × ℕ := ([([(6,8),(7,9),(8,9)],true), ([(6,9),(7,8),(8,9)],true), ([(2,4),(3,5),(4,5)],true), ([(2,5),(3,4),(4,5)],true), ([(4,5),(8,9)],true), ([(4,5),(6,7)],true), ([(2,3),(8,9)],true), ([(2,3),(6,7)],true)], 2903144)
theorem r337_ok : Nat.card {f : D 10 // ∀ g ∈ r337.1, gEl 10 g • f = f} = r337.2 :=
  card_fixed_dual (sy := [some [(0,1)], some [(8,9)], some [(0,1)], some [(4,5)], some [(6,7)], some [(0,1)], some [(6,7)], some [(2,9),(3,8),(4,7),(5,6)], some [(0,1)], some [(4,5)], some [(0,1)], some [(6,7)], some [(2,3)], some [(0,1)], some [(2,3)], none, some [(2,3)], some [(0,1)], some [(2,3)], some [(6,7)], some [(0,1)], some [(4,5)], some [(0,1)], some [(5,6),(4,7),(3,8),(2,9)], some [(6,7)], some [(0,1)], some [(6,7)], some [(4,5)], some [(0,1)], some [(8,9)], some [(0,1)]]) (piv := pivHigh) (by native_decide)

def r378 : Gens × ℕ := ([([(2,3)],false), ([(0,1),(2,6),(3,7),(4,8),(5,9),(6,8),(7,9)],false)], 14901996)
theorem r378_ok : Nat.card {f : D 10 // ∀ g ∈ r378.1, gEl 10 g • f = f} = r378.2 :=
  card_fixed_dual (sy := [some [(2,3),(4,5),(6,7),(8,9)], some [(0,1)], none, some [(0,1)], some [(8,9),(6,7),(4,5),(2,3)]]) (piv := pivHigh) (by native_decide)

def r383 : Gens × ℕ := ([([(2,4),(3,5)],false), ([(2,6),(3,7),(4,8),(5,9)],false), ([(0,1),(2,7),(3,6),(4,8),(5,9)],false)], 702524)
theorem r383_ok : Nat.card {f : D 10 // ∀ g ∈ r383.1, gEl 10 g • f = f} = r383.2 :=
  card_fixed_dual (sy := [some [(2,3),(4,5),(6,7),(8,9)], some [(0,1)], none, some [(0,1)], some [(8,9),(6,7),(4,5),(2,3)]]) (piv := pivHigh) (by native_decide)

def r385 : Gens × ℕ := ([([(0,2),(1,3)],false), ([(8,9)],false), ([(4,6),(5,7)],false), ([(0,1),(4,5)],false)], 399885936)
theorem r385_ok : Nat.card {f : D 10 // ∀ g ∈ r385.1, gEl 10 g • f = f} = r385.2 :=
  card_fixed_dual (sy := [some [(0,1),(2,3)], some [(0,4),(1,5),(2,6),(3,7)], none, some [(3,7),(2,6),(1,5),(0,4)], some [(2,3),(0,1)]]) (piv := pivHigh) (by native_decide)

def r393 : Gens × ℕ := ([([(2,4),(3,5)],false), ([(2,3)],true), ([(2,3),(6,7)],false), ([(2,3),(6,8),(7,9)],false)], 258456)
theorem r393_ok : Nat.card {f : D 10 // ∀ g ∈ r393.1, gEl 10 g • f = f} = r393.2 :=
  card_fixed_dual (sy := [some [(2,3),(4,5),(6,7),(8,9)], some [(0,1)], none, some [(0,1)], some [(8,9),(6,7),(4,5),(2,3)]]) (piv := pivHigh) (by native_decide)

def r402 : Gens × ℕ := ([([(2,6),(3,7),(4,8),(5,9)],false), ([(0,1)],false), ([(2,7),(3,6),(4,8),(5,9),(6,8),(7,9)],false)], 221068)
theorem r402_ok : Nat.card {f : D 10 // ∀ g ∈ r402.1, gEl 10 g • f = f} = r402.2 :=
  card_fixed_dual (sy := [some [(2,3),(4,5),(6,7),(8,9)], none, some [(8,9),(6,7),(4,5),(2,3)]]) (piv := pivHigh) (by native_decide)

def r428 : Gens × ℕ := ([([],true), ([(2,6),(3,7),(4,8),(5,9),(6,8),(7,9),(8,9)],false), ([(2,8),(3,9),(4,6),(5,7),(6,9),(7,8),(8,9)],false)], 3924)
theorem r428_ok : Nat.card {f : D 10 // ∀ g ∈ r428.1, gEl 10 g • f = f} = r428.2 :=
  card_fixed_dual (sy := [some [(2,3),(4,5),(6,7),(8,9)], some [(0,1)], some [(6,8),(7,9)], some [(0,1)], none, some [(0,1)], some [(7,9),(6,8)], some [(0,1)], some [(8,9),(6,7),(4,5),(2,3)]]) (piv := pivHigh) (by native_decide)

def r455 : Gens × ℕ := ([([(2,3)],false), ([(2,4),(3,5)],false), ([(0,1),(2,6),(3,7),(4,8),(5,9)],false)], 1144212)
theorem r455_ok : Nat.card {f : D 10 // ∀ g ∈ r455.1, gEl 10 g • f = f} = r455.2 :=
  card_fixed_dual (sy := [some [(2,3),(4,5),(6,7),(8,9)], some [(0,1)], none, some [(0,1)], some [(8,9),(6,7),(4,5),(2,3)]]) (piv := pivHigh) (by native_decide)

def r456 : Gens × ℕ := ([([(2,3)],false), ([(2,4),(3,5)],false), ([(2,6),(3,7),(4,8),(5,9)],true)], 226972)
theorem r456_ok : Nat.card {f : D 10 // ∀ g ∈ r456.1, gEl 10 g • f = f} = r456.2 :=
  card_fixed_dual (sy := [some [(2,3),(4,5),(6,7),(8,9)], some [(0,1)], none, some [(0,1)], some [(8,9),(6,7),(4,5),(2,3)]]) (piv := pivHigh) (by native_decide)

end Dedekind.M10mod32
