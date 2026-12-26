import Dedekind.Dual

/-! Generated file. Certified fixed-point counts. -/

namespace Dedekind.M10mod32

def r18 : Gens × ℕ := ([([(4,5)],false), ([(2,3)],false), ([(0,1),(8,9)],false), ([(0,1),(6,7)],false), ([(2,4),(3,5),(6,8),(7,9)],false), ([(2,4),(3,5),(6,9),(7,8)],false), ([(2,5),(3,4),(6,8),(7,9)],false), ([(2,5),(3,4),(6,9),(7,8)],false)], 67315418608)
theorem r18_ok : Nat.card {f : D 10 // ∀ g ∈ r18.1, gEl 10 g • f = f} = r18.2 :=
  card_fixed_dual (sy := [some [(6,7)], some [(6,8),(7,9)], some [(0,1)], none, some [(0,1)], some [(7,9),(6,8)], some [(6,7)]]) (piv := pivHigh) (by native_decide)

def r36 : Gens × ℕ := ([([(8,9)],true), ([(6,7)],true), ([(6,8),(7,9)],false), ([(6,9),(7,8)],false), ([(4,5)],false), ([(2,3)],false)], 4801055320)
theorem r36_ok : Nat.card {f : D 10 // ∀ g ∈ r36.1, gEl 10 g • f = f} = r36.2 :=
  card_fixed_dual (sy := [some [(8,9)], some [(0,1)], some [(8,9)], some [(2,4),(3,5)], some [(0,1)], some [(8,9)], some [(0,1)], none, some [(0,1)], some [(8,9)], some [(0,1)], some [(3,5),(2,4)], some [(8,9)], some [(0,1)], some [(8,9)]]) (piv := pivHigh) (by native_decide)

def r52 : Gens × ℕ := ([([(6,8),(7,9),(8,9)],false), ([(6,9),(7,8),(8,9)],false), ([(4,5)],false), ([(2,3)],false), ([(0,1),(2,4),(3,5)],false), ([(0,1),(2,5),(3,4)],false)], 4475379180)
theorem r52_ok : Nat.card {f : D 10 // ∀ g ∈ r52.1, gEl 10 g • f = f} = r52.2 :=
  card_fixed_dual (sy := [some [(0,1)], some [(8,9)], some [(0,1)], none, some [(0,1)], some [(8,9)], some [(0,1)]]) (piv := pivHigh) (by native_decide)

def r55 : Gens × ℕ := ([([(4,5)],false), ([(2,3)],false), ([(0,1),(6,8),(7,9),(8,9)],false), ([(0,1),(6,9),(7,8),(8,9)],false), ([(0,1),(2,4),(3,5)],false), ([(0,1),(2,5),(3,4)],false)], 2051005708)
theorem r55_ok : Nat.card {f : D 10 // ∀ g ∈ r55.1, gEl 10 g • f = f} = r55.2 :=
  card_fixed_dual (sy := [some [(0,1)], some [(8,9)], some [(0,1)], none, some [(0,1)], some [(8,9)], some [(0,1)]]) (piv := pivHigh) (by native_decide)

def r58 : Gens × ℕ := ([([(6,7),(8,9)],true), ([(6,9),(7,8)],true), ([(4,5)],false), ([(2,3)],false), ([(2,4),(3,5)],true), ([(2,5),(3,4)],true)], 57018940)
theorem r58_ok : Nat.card {f : D 10 // ∀ g ∈ r58.1, gEl 10 g • f = f} = r58.2 :=
  card_fixed_dual (sy := [some [(0,1)], some [(7,9)], some [(0,1)], some [(2,4),(3,5)], some [(6,8)], some [(0,1)], some [(6,8)], none, some [(6,8)], some [(0,1)], some [(6,8)], some [(3,5),(2,4)], some [(0,1)], some [(7,9)], some [(0,1)]]) (piv := pivHigh) (by native_decide)

def r91 : Gens × ℕ := ([([(4,5)],false), ([(2,3)],false), ([(0,1),(6,8),(7,9)],false), ([(0,1),(6,9),(7,8)],false), ([(2,4),(3,5),(6,8),(7,9),(8,9)],true), ([(2,4),(3,5),(6,9),(7,8),(8,9)],true), ([(2,5),(3,4),(6,8),(7,9),(8,9)],true), ([(2,5),(3,4),(6,9),(7,8),(8,9)],true)], 118871052)
theorem r91_ok : Nat.card {f : D 10 // ∀ g ∈ r91.1, gEl 10 g • f = f} = r91.2 :=
  card_fixed_dual (sy := [some [(0,1)], some [(8,9)], some [(0,1)], some [(2,4),(3,5)], some [(8,9)], some [(0,1)], some [(8,9)], none, some [(8,9)], some [(0,1)], some [(8,9)], some [(3,5),(2,4)], some [(0,1)], some [(8,9)], some [(0,1)]]) (piv := pivHigh) (by native_decide)

def r117 : Gens × ℕ := ([([(6,8),(7,9)],false), ([],true), ([(6,9),(7,8)],false), ([(0,1),(4,5)],false), ([(0,1),(2,3)],false)], 28730828)
theorem r117_ok : Nat.card {f : D 10 // ∀ g ∈ r117.1, gEl 10 g • f = f} = r117.2 :=
  card_fixed_dual (sy := [none]) (piv := pivHigh) (by native_decide)

def r145 : Gens × ℕ := ([([(2,4),(3,5)],false), ([(2,5),(3,4)],false), ([(0,1),(6,8),(7,9)],false), ([(0,1),(6,9),(7,8)],false), ([(4,5),(8,9)],false), ([(4,5),(6,7)],false), ([(2,3),(8,9)],false), ([(2,3),(6,7)],false)], 8898625836)
theorem r145_ok : Nat.card {f : D 10 // ∀ g ∈ r145.1, gEl 10 g • f = f} = r145.2 :=
  card_fixed_dual (sy := [some [(0,1)], some [(4,5)], some [(0,1)], none, some [(0,1)], some [(4,5)], some [(0,1)]]) (piv := pivHigh) (by native_decide)

def r148 : Gens × ℕ := ([([(6,8),(7,9),(8,9)],true), ([(6,9),(7,8),(8,9)],true), ([(2,4),(3,5)],false), ([(2,5),(3,4)],false), ([(4,5),(8,9)],false), ([(4,5),(6,7)],false), ([(2,3),(8,9)],false), ([(2,3),(6,7)],false)], 192263328)
theorem r148_ok : Nat.card {f : D 10 // ∀ g ∈ r148.1, gEl 10 g • f = f} = r148.2 :=
  card_fixed_dual (sy := [some [(0,1)], some [(4,5)], some [(0,1)], some [(6,8),(7,9)], some [(6,7)], some [(0,1)], some [(6,7)], none, some [(6,7)], some [(0,1)], some [(6,7)], some [(7,9),(6,8)], some [(0,1)], some [(4,5)], some [(0,1)]]) (piv := pivHigh) (by native_decide)

def r156 : Gens × ℕ := ([([(6,8),(7,9),(8,9)],false), ([(6,9),(7,8),(8,9)],false), ([(2,4),(3,5)],false), ([(2,5),(3,4)],false), ([(4,5),(8,9)],true), ([(4,5),(6,7)],true), ([(2,3),(8,9)],true), ([(2,3),(6,7)],true)], 2968504)
theorem r156_ok : Nat.card {f : D 10 // ∀ g ∈ r156.1, gEl 10 g • f = f} = r156.2 :=
  card_fixed_dual (sy := [some [(0,1)], some [(8,9)], some [(0,1)], some [(4,5)], some [(8,9)], some [(0,1)], some [(8,9)], none, some [(8,9)], some [(0,1)], some [(8,9)], some [(4,5)], some [(0,1)], some [(8,9)], some [(0,1)]]) (piv := pivHigh) (by native_decide)

def r170 : Gens × ℕ := ([([(8,9)],true), ([(6,7)],true), ([(6,8),(7,9)],true), ([(6,9),(7,8)],true), ([(2,3),(4,5)],true), ([(2,5),(3,4)],true)], 2629600)
theorem r170_ok : Nat.card {f : D 10 // ∀ g ∈ r170.1, gEl 10 g • f = f} = r170.2 :=
  card_fixed_dual (sy := [some [(0,1)], some [(8,9)], some [(0,1)], some [(3,5)], some [(8,9)], some [(0,1)], some [(8,9)], none, some [(8,9)], some [(0,1)], some [(8,9)], some [(3,5)], some [(0,1)], some [(8,9)], some [(0,1)]]) (piv := pivHigh) (by native_decide)

def r172 : Gens × ℕ := ([([(0,1)],false), ([(4,5),(6,9),(7,8)],false), ([(2,3),(6,8),(7,9)],false), ([(2,4),(3,5),(6,7)],false), ([(2,5),(3,4),(8,9)],false), ([(2,6),(3,7),(4,8),(5,9)],false), ([(2,7),(3,6),(4,9),(5,8)],false), ([(2,8),(3,9),(4,7),(5,6)],false), ([(2,9),(3,8),(4,6),(5,7)],false)], 10099572)
theorem r172_ok : Nat.card {f : D 10 // ∀ g ∈ r172.1, gEl 10 g • f = f} = r172.2 :=
  card_fixed_dual (sy := [some [(2,3),(4,5)], none, some [(4,5),(2,3)]]) (piv := pivHigh) (by native_decide)

def r183 : Gens × ℕ := ([([(2,4),(3,5),(6,8),(7,9)],false), ([(2,5),(3,4),(6,9),(7,8)],false), ([(2,8),(3,9),(4,6),(5,7)],false), ([(2,9),(3,8),(4,7),(5,6)],false), ([(0,1),(6,7),(8,9)],false), ([(0,1),(4,5),(6,7)],false), ([(0,1),(2,3),(8,9)],false), ([(0,1),(2,3),(4,5)],false)], 17891884)
theorem r183_ok : Nat.card {f : D 10 // ∀ g ∈ r183.1, gEl 10 g • f = f} = r183.2 :=
  card_fixed_dual (sy := [some [(0,1)], some [(4,9),(5,8)], some [(0,1)], none, some [(0,1)], some [(5,8),(4,9)], some [(0,1)]]) (piv := pivHigh) (by native_decide)

def r197 : Gens × ℕ := ([([(2,6),(3,7),(4,8),(5,9)],false), ([(2,3),(4,5)],false), ([(2,7),(3,6),(4,8),(5,9)],true), ([(2,8),(3,9),(4,6),(5,7)],true)], 53832)
theorem r197_ok : Nat.card {f : D 10 // ∀ g ∈ r197.1, gEl 10 g • f = f} = r197.2 :=
  card_fixed_dual (sy := [none]) (piv := pivHigh) (by native_decide)

def r202 : Gens × ℕ := ([([(8,9)],false), ([(0,2),(1,3),(4,6),(5,7),(6,7)],false), ([(0,2),(1,3),(4,7),(5,6),(6,7)],false), ([(0,2),(1,3),(2,3),(4,6),(5,7)],false), ([(0,2),(1,3),(2,3),(4,7),(5,6)],false), ([(0,3),(1,2),(2,3),(4,6),(5,7)],false), ([(0,3),(1,2),(2,3),(4,7),(5,6)],false), ([(0,3),(1,2),(4,6),(5,7),(6,7)],false), ([(0,3),(1,2),(4,7),(5,6),(6,7)],false)], 20776967112)
theorem r202_ok : Nat.card {f : D 10 // ∀ g ∈ r202.1, gEl 10 g • f = f} = r202.2 :=
  card_fixed_dual (sy := [some [(0,1)], some [(0,3),(1,2)], some [(6,7)], some [(0,7),(1,6),(2,5),(3,4)], some [(0,1)], some [(4,7),(5,6)], some [(2,3)], none, some [(2,3)], some [(5,6),(4,7)], some [(0,1)], some [(3,4),(2,5),(1,6),(0,7)], some [(6,7)], some [(1,2),(0,3)], some [(0,1)]]) (piv := pivHigh) (by native_decide)

def r223 : Gens × ℕ := ([([],true), ([(2,3),(6,8),(7,9)],false), ([(2,4),(3,5),(4,5),(6,7)],false)], 905692)
theorem r223_ok : Nat.card {f : D 10 // ∀ g ∈ r223.1, gEl 10 g • f = f} = r223.2 :=
  card_fixed_dual (sy := [none]) (piv := pivHigh) (by native_decide)

def r225 : Gens × ℕ := ([([],true), ([(0,2),(1,3),(4,6),(5,7)],false), ([(0,2),(1,3),(2,3),(4,5),(8,9)],false)], 94016)
theorem r225_ok : Nat.card {f : D 10 // ∀ g ∈ r225.1, gEl 10 g • f = f} = r225.2 :=
  card_fixed_dual (sy := [none]) (piv := pivHigh) (by native_decide)

def r241 : Gens × ℕ := ([([(6,8),(7,9),(8,9)],false), ([(6,9),(7,8),(8,9)],false), ([(2,4),(3,5),(4,5)],false), ([(2,5),(3,4),(4,5)],false), ([(4,5),(8,9)],false), ([(4,5),(6,7)],false), ([(2,3),(8,9)],false), ([(2,3),(6,7)],false)], 102021748324)
theorem r241_ok : Nat.card {f : D 10 // ∀ g ∈ r241.1, gEl 10 g • f = f} = r241.2 :=
  card_fixed_dual (sy := [some [(0,1)], some [(4,5)], some [(0,1)], some [(2,7),(3,6),(4,8),(5,9)], some [(4,5)], some [(0,1)], some [(4,5)], none, some [(4,5)], some [(0,1)], some [(4,5)], some [(5,9),(4,8),(3,6),(2,7)], some [(0,1)], some [(4,5)], some [(0,1)]]) (piv := pivHigh) (by native_decide)

def r256 : Gens × ℕ := ([([(2,4),(3,5),(4,5)],false), ([(0,1),(6,8),(7,9)],false), ([(2,3),(6,8),(7,9),(8,9)],true)], 261572)
theorem r256_ok : Nat.card {f : D 10 // ∀ g ∈ r256.1, gEl 10 g • f = f} = r256.2 :=
  card_fixed_dual (sy := [none]) (piv := pivHigh) (by native_decide)

def r313 : Gens × ℕ := ([([(0,1),(2,6),(3,7),(4,8),(5,9)],false), ([(0,1),(2,7),(3,6),(4,9),(5,8)],false), ([(0,1),(2,8),(3,9),(4,7),(5,6)],false), ([(0,1),(2,9),(3,8),(4,6),(5,7)],false), ([(2,6),(3,7),(4,9),(5,8),(6,9),(7,8),(8,9)],false), ([(2,6),(3,7),(4,9),(5,8),(6,8),(7,9),(8,9)],false), ([(2,7),(3,6),(4,8),(5,9),(6,8),(7,9),(8,9)],false), ([(2,7),(3,6),(4,8),(5,9),(6,9),(7,8),(8,9)],false), ([(2,8),(3,9),(4,6),(5,7),(6,8),(7,9),(8,9)],false), ([(2,8),(3,9),(4,6),(5,7),(6,9),(7,8),(8,9)],false), ([(2,9),(3,8),(4,7),(5,6),(6,9),(7,8),(8,9)],false), ([(2,9),(3,8),(4,7),(5,6),(6,8),(7,9),(8,9)],false)], 822056)
theorem r313_ok : Nat.card {f : D 10 // ∀ g ∈ r313.1, gEl 10 g • f = f} = r313.2 :=
  card_fixed_dual (sy := [some [(0,1)], some [(4,5),(6,7)], some [(0,1)], none, some [(0,1)], some [(6,7),(4,5)], some [(0,1)]]) (piv := pivHigh) (by native_decide)

def r341 : Gens × ℕ := ([([(0,1),(2,6),(3,7),(4,8),(5,9),(6,8),(7,9)],false), ([(0,1),(2,6),(3,7),(4,8),(5,9),(6,9),(7,8)],false), ([(0,1),(2,6),(3,7),(4,9),(5,8),(6,9),(7,8)],false), ([(0,1),(2,6),(3,7),(4,9),(5,8),(6,8),(7,9)],false), ([(0,1),(2,7),(3,6),(4,8),(5,9),(6,8),(7,9)],false), ([(0,1),(2,7),(3,6),(4,8),(5,9),(6,9),(7,8)],false), ([(0,1),(2,7),(3,6),(4,9),(5,8),(6,9),(7,8)],false), ([(0,1),(2,7),(3,6),(4,9),(5,8),(6,8),(7,9)],false), ([(0,1),(2,8),(3,9),(4,6),(5,7),(6,8),(7,9)],false), ([(0,1),(2,8),(3,9),(4,6),(5,7),(6,9),(7,8)],false), ([(0,1),(2,8),(3,9),(4,7),(5,6),(6,8),(7,9)],false), ([(0,1),(2,8),(3,9),(4,7),(5,6),(6,9),(7,8)],false), ([(0,1),(2,9),(3,8),(4,6),(5,7),(6,9),(7,8)],false), ([(0,1),(2,9),(3,8),(4,6),(5,7),(6,8),(7,9)],false), ([(0,1),(2,9),(3,8),(4,7),(5,6),(6,9),(7,8)],false), ([(0,1),(2,9),(3,8),(4,7),(5,6),(6,8),(7,9)],false)], 36572140)
theorem r341_ok : Nat.card {f : D 10 // ∀ g ∈ r341.1, gEl 10 g • f = f} = r341.2 :=
  card_fixed_dual (sy := [some [(0,1)], some [(4,5)], some [(0,1)], some [(2,5),(3,4)], some [(6,7)], some [(0,1)], some [(6,7)], none, some [(6,7)], some [(0,1)], some [(6,7)], some [(3,4),(2,5)], some [(0,1)], some [(4,5)], some [(0,1)]]) (piv := pivHigh) (by native_decide)

def r355 : Gens × ℕ := ([([(2,3)],false), ([(2,4),(3,5)],false), ([(6,7)],false), ([(6,8),(7,9)],true)], 114091664)
theorem r355_ok : Nat.card {f : D 10 // ∀ g ∈ r355.1, gEl 10 g • f = f} = r355.2 :=
  card_fixed_dual (sy := [some [(2,3),(4,5),(6,7),(8,9)], some [(0,1)], none, some [(0,1)], some [(8,9),(6,7),(4,5),(2,3)]]) (piv := pivHigh) (by native_decide)

def r374 : Gens × ℕ := ([([(2,3)],false), ([(0,1),(2,4),(3,5)],false), ([(2,4),(3,5),(6,7)],false), ([(2,4),(3,5),(6,8),(7,9)],false)], 188791008)
theorem r374_ok : Nat.card {f : D 10 // ∀ g ∈ r374.1, gEl 10 g • f = f} = r374.2 :=
  card_fixed_dual (sy := [some [(2,3),(4,5),(6,7),(8,9)], some [(0,1)], none, some [(0,1)], some [(8,9),(6,7),(4,5),(2,3)]]) (piv := pivHigh) (by native_decide)

def r411 : Gens × ℕ := ([([(0,4),(1,5),(2,6),(3,7)],false), ([(0,1),(8,9)],false), ([(0,6),(1,7),(2,4),(3,5)],false)], 3727852)
theorem r411_ok : Nat.card {f : D 10 // ∀ g ∈ r411.1, gEl 10 g • f = f} = r411.2 :=
  card_fixed_dual (sy := [some [(8,9)], some [(4,6),(5,7)], some [(8,9)], none, some [(8,9)], some [(5,7),(4,6)], some [(8,9)]]) (piv := pivHigh) (by native_decide)

def r413 : Gens × ℕ := ([([(2,6),(3,7),(4,8),(5,9)],false), ([(2,3)],true), ([(2,8),(3,9),(4,6),(5,7)],false)], 23768)
theorem r413_ok : Nat.card {f : D 10 // ∀ g ∈ r413.1, gEl 10 g • f = f} = r413.2 :=
  card_fixed_dual (sy := [some [(2,3),(4,5),(6,7),(8,9)], some [(0,1)], some [(6,8),(7,9)], some [(0,1)], none, some [(0,1)], some [(7,9),(6,8)], some [(0,1)], some [(8,9),(6,7),(4,5),(2,3)]]) (piv := pivHigh) (by native_decide)

def r429 : Gens × ℕ := ([([(2,4),(3,5),(4,5)],false), ([(2,6),(3,7),(4,8),(5,9),(6,7)],false)], 3746844)
theorem r429_ok : Nat.card {f : D 10 // ∀ g ∈ r429.1, gEl 10 g • f = f} = r429.2 :=
  card_fixed_dual (sy := [some [(2,3),(4,5),(6,7),(8,9)], some [(0,1)], none, some [(0,1)], some [(8,9),(6,7),(4,5),(2,3)]]) (piv := pivHigh) (by native_decide)

def r437 : Gens × ℕ := ([([(2,6),(3,7),(4,8),(5,9),(6,7)],false), ([(2,4),(3,5)],true)], 13968)
theorem r437_ok : Nat.card {f : D 10 // ∀ g ∈ r437.1, gEl 10 g • f = f} = r437.2 :=
  card_fixed_dual (sy := [some [(2,3),(4,5),(6,7),(8,9)], some [(0,1)], none, some [(0,1)], some [(8,9),(6,7),(4,5),(2,3)]]) (piv := pivHigh) (by native_decide)

def r438 : Gens × ℕ := ([([(2,6),(3,7),(4,8),(5,9),(6,7)],false), ([(0,1),(2,4),(3,5),(4,5)],false)], 283188)
theorem r438_ok : Nat.card {f : D 10 // ∀ g ∈ r438.1, gEl 10 g • f = f} = r438.2 :=
  card_fixed_dual (sy := [some [(2,3),(4,5),(6,7),(8,9)], some [(0,1)], none, some [(0,1)], some [(8,9),(6,7),(4,5),(2,3)]]) (piv := pivHigh) (by native_decide)

def r441 : Gens × ℕ := ([([(0,1),(2,3)],false), ([(2,6),(3,7),(4,8),(5,9),(6,8),(7,9),(8,9)],false)], 397972)
theorem r441_ok : Nat.card {f : D 10 // ∀ g ∈ r441.1, gEl 10 g • f = f} = r441.2 :=
  card_fixed_dual (sy := [some [(2,3),(4,5),(6,7),(8,9)], some [(0,1)], none, some [(0,1)], some [(8,9),(6,7),(4,5),(2,3)]]) (piv := pivHigh) (by native_decide)

def r443 : Gens × ℕ := ([([(2,3)],true), ([(2,6),(3,7),(4,8),(5,9),(6,8),(7,9),(8,9)],false)], 3924)
theorem r443_ok : Nat.card {f : D 10 // ∀ g ∈ r443.1, gEl 10 g • f = f} = r443.2 :=
  card_fixed_dual (sy := [some [(2,3),(4,5),(6,7),(8,9)], some [(0,1)], none, some [(0,1)], some [(8,9),(6,7),(4,5),(2,3)]]) (piv := pivHigh) (by native_decide)

def r454 : Gens × ℕ := ([([(2,3)],false), ([(2,4),(3,5)],false), ([],true), ([(6,7)],false), ([(6,8),(7,9)],false)], 258456)
theorem r454_ok : Nat.card {f : D 10 // ∀ g ∈ r454.1, gEl 10 g • f = f} = r454.2 :=
  card_fixed_dual (sy := [some [(6,7),(8,9)], some [(0,1)], some [(2,6),(3,7),(4,8),(5,9)], some [(0,1)], none, some [(0,1)], some [(5,9),(4,8),(3,7),(2,6)], some [(0,1)], some [(8,9),(6,7)]]) (piv := pivHigh) (by native_decide)

def r473 : Gens × ℕ := ([([(2,6),(3,7),(4,8),(5,9)],false), ([(0,1)],false), ([(2,4),(3,5),(4,5)],false), ([(2,7),(3,6),(4,8),(5,9)],false)], 88708)
theorem r473_ok : Nat.card {f : D 10 // ∀ g ∈ r473.1, gEl 10 g • f = f} = r473.2 :=
  card_fixed_dual (sy := [some [(0,1)], some [(0,1),(6,7)], none, some [(6,7),(0,1)], some [(0,1)]]) (piv := pivHigh) (by native_decide)

end Dedekind.M10mod32
