import Dedekind.Dual

/-! Generated file. Certified fixed-point counts. -/

namespace Dedekind.M10mod32

def r15 : Gens × ℕ := ([([(0,1)],false), ([(4,5)],false), ([(2,3)],false), ([(2,4),(3,5),(6,8),(7,9)],false), ([(2,4),(3,5),(6,9),(7,8)],false), ([(2,5),(3,4),(6,8),(7,9)],false), ([(2,5),(3,4),(6,9),(7,8)],false)], 573527040960)
theorem r15_ok : Nat.card {f : D 10 // ∀ g ∈ r15.1, gEl 10 g • f = f} = r15.2 :=
  card_fixed_dual (sy := [some [(8,9)], some [(2,4),(3,5)], some [(6,7)], none, some [(6,7)], some [(3,5),(2,4)], some [(8,9)]]) (piv := pivHigh) (by native_decide)

def r41 : Gens × ℕ := ([([(6,8),(7,9),(8,9)],true), ([(6,9),(7,8),(8,9)],true), ([(4,5)],false), ([(0,1)],false), ([(2,3),(8,9)],true), ([(2,3),(6,7)],true)], 159173796)
theorem r41_ok : Nat.card {f : D 10 // ∀ g ∈ r41.1, gEl 10 g • f = f} = r41.2 :=
  card_fixed_dual (sy := [some [(8,9)], some [(2,3)], some [(8,9)], some [(0,4),(1,5)], some [(2,3)], some [(8,9)], some [(2,3)], none, some [(2,3)], some [(8,9)], some [(2,3)], some [(1,5),(0,4)], some [(8,9)], some [(2,3)], some [(8,9)]]) (piv := pivHigh) (by native_decide)

def r42 : Gens × ℕ := ([([],true), ([(8,9)],false), ([(6,7)],false), ([(4,5),(6,8),(7,9)],false), ([(4,5),(6,9),(7,8)],false), ([(2,3),(6,8),(7,9)],false), ([(2,3),(6,9),(7,8)],false)], 431989488)
theorem r42_ok : Nat.card {f : D 10 // ∀ g ∈ r42.1, gEl 10 g • f = f} = r42.2 :=
  card_fixed_dual (sy := [some [(4,5)], some [(0,1)], some [(4,5)], some [(2,4),(3,5)], some [(0,1)], some [(2,3)], some [(0,1)], none, some [(0,1)], some [(2,3)], some [(0,1)], some [(3,5),(2,4)], some [(4,5)], some [(0,1)], some [(4,5)]]) (piv := pivHigh) (by native_decide)

def r74 : Gens × ℕ := ([([(4,5)],true), ([(2,3)],false), ([(8,9)],true), ([(6,7)],true), ([(6,8),(7,9)],true), ([(6,9),(7,8)],true)], 133846164)
theorem r74_ok : Nat.card {f : D 10 // ∀ g ∈ r74.1, gEl 10 g • f = f} = r74.2 :=
  card_fixed_dual (sy := [some [(8,9)], some [(0,1)], some [(4,5)], none, some [(4,5)], some [(0,1)], some [(8,9)]]) (piv := pivHigh) (by native_decide)

def r92 : Gens × ℕ := ([([(6,8),(7,9)],true), ([(6,9),(7,8)],true), ([(4,5)],false), ([(2,3)],false), ([(2,4),(3,5),(8,9)],true), ([(2,4),(3,5),(6,7)],true), ([(2,5),(3,4),(8,9)],true), ([(2,5),(3,4),(6,7)],true)], 19597952)
theorem r92_ok : Nat.card {f : D 10 // ∀ g ∈ r92.1, gEl 10 g • f = f} = r92.2 :=
  card_fixed_dual (sy := [some [(0,1)], some [(8,9)], some [(0,1)], some [(2,5),(3,4)], some [(0,1)], some [(8,9)], some [(0,1)], none, some [(0,1)], some [(8,9)], some [(0,1)], some [(3,4),(2,5)], some [(0,1)], some [(8,9)], some [(0,1)]]) (piv := pivHigh) (by native_decide)

def r130 : Gens × ℕ := ([([(6,8),(7,9)],false), ([(6,9),(7,8)],false), ([(4,5),(8,9)],false), ([(4,5),(6,7)],false), ([(2,3),(4,5)],true), ([(0,1),(4,5)],true)], 15858008)
theorem r130_ok : Nat.card {f : D 10 // ∀ g ∈ r130.1, gEl 10 g • f = f} = r130.2 :=
  card_fixed_dual (sy := [some [(8,9)], some [(0,1)], some [(6,7)], some [(0,2),(1,3)], some [(0,1)], some [(4,5)], some [(0,1)], none, some [(0,1)], some [(4,5)], some [(0,1)], some [(1,3),(0,2)], some [(6,7)], some [(0,1)], some [(8,9)]]) (piv := pivHigh) (by native_decide)

def r134 : Gens × ℕ := ([([(8,9)],true), ([(6,7)],true), ([(6,8),(7,9)],false), ([(6,9),(7,8)],false), ([(2,3),(4,5)],false), ([(0,1),(4,5)],false), ([(0,1),(2,3)],false)], 35023644)
theorem r134_ok : Nat.card {f : D 10 // ∀ g ∈ r134.1, gEl 10 g • f = f} = r134.2 :=
  card_fixed_dual (sy := [some [(0,1)], some [(8,9)], some [(4,5)], some [(2,4),(3,5)], some [(8,9)], some [(2,3)], some [(8,9)], some [(0,2),(1,3)], some [(8,9)], some [(0,1)], some [(8,9)], some [(0,4),(1,5)], some [(8,9)], some [(4,5)], some [(8,9)], some [(2,4),(3,5)], some [(8,9)], some [(2,3)], some [(8,9)], some [(0,2),(1,3)], some [(8,9)], some [(0,1)], some [(8,9)], none, some [(8,9)], some [(0,1)], some [(8,9)], some [(1,3),(0,2)], some [(8,9)], some [(2,3)], some [(8,9)], some [(3,5),(2,4)], some [(8,9)], some [(4,5)], some [(8,9)], some [(1,5),(0,4)], some [(8,9)], some [(0,1)], some [(8,9)], some [(1,3),(0,2)], some [(8,9)], some [(2,3)], some [(8,9)], some [(3,5),(2,4)], some [(4,5)], some [(8,9)], some [(0,1)]]) (piv := pivHigh) (by native_decide)

def r140 : Gens × ℕ := ([([(2,4),(3,5)],false), ([(2,6),(3,7),(4,8),(5,9)],true), ([(2,6),(3,7),(4,8),(5,9),(6,9),(7,8)],false)], 61708)
theorem r140_ok : Nat.card {f : D 10 // ∀ g ∈ r140.1, gEl 10 g • f = f} = r140.2 :=
  card_fixed_dual (sy := [none]) (piv := pivHigh) (by native_decide)

def r147 : Gens × ℕ := ([([(2,4),(3,5)],false), ([(2,5),(3,4)],false), ([(0,1),(6,8),(7,9),(8,9)],false), ([(0,1),(6,9),(7,8),(8,9)],false), ([(4,5),(8,9)],false), ([(4,5),(6,7)],false), ([(2,3),(8,9)],false), ([(2,3),(6,7)],false)], 6580216196)
theorem r147_ok : Nat.card {f : D 10 // ∀ g ∈ r147.1, gEl 10 g • f = f} = r147.2 :=
  card_fixed_dual (sy := [some [(0,1)], some [(4,5)], some [(0,1)], none, some [(0,1)], some [(4,5)], some [(0,1)]]) (piv := pivHigh) (by native_decide)

def r157 : Gens × ℕ := ([([(2,4),(3,5)],false), ([(2,5),(3,4)],false), ([(0,1),(8,9)],false), ([(0,1),(6,7)],false), ([(4,5),(6,8),(7,9),(8,9)],false), ([(4,5),(6,9),(7,8),(8,9)],false), ([(2,3),(6,8),(7,9),(8,9)],false), ([(2,3),(6,9),(7,8),(8,9)],false)], 1794251936)
theorem r157_ok : Nat.card {f : D 10 // ∀ g ∈ r157.1, gEl 10 g • f = f} = r157.2 :=
  card_fixed_dual (sy := [some [(6,7)], some [(4,5)], some [(0,1)], none, some [(0,1)], some [(4,5)], some [(6,7)]]) (piv := pivHigh) (by native_decide)

def r168 : Gens × ℕ := ([([(2,4),(3,5)],false), ([(2,3),(6,8),(7,9)],true), ([(0,1),(6,7)],true)], 476296)
theorem r168_ok : Nat.card {f : D 10 // ∀ g ∈ r168.1, gEl 10 g • f = f} = r168.2 :=
  card_fixed_dual (sy := [none]) (piv := pivHigh) (by native_decide)

def r178 : Gens × ℕ := ([([(6,7),(8,9)],false), ([(4,5),(8,9)],false), ([(2,3),(8,9)],false), ([(0,1),(8,9)],false), ([(0,2),(1,3),(4,6),(5,7)],false), ([(0,2),(1,3),(4,7),(5,6)],false), ([(0,3),(1,2),(4,6),(5,7)],false), ([(0,3),(1,2),(4,7),(5,6)],false)], 32710870512)
theorem r178_ok : Nat.card {f : D 10 // ∀ g ∈ r178.1, gEl 10 g • f = f} = r178.2 :=
  card_fixed_dual (sy := [some [(4,5)], some [(0,3),(1,2)], some [(8,9)], some [(0,5),(1,4),(2,7),(3,6)], some [(8,9)], some [(0,2),(1,3)], some [(8,9)], none, some [(8,9)], some [(1,3),(0,2)], some [(8,9)], some [(3,6),(2,7),(1,4),(0,5)], some [(8,9)], some [(1,2),(0,3)], some [(4,5)]]) (piv := pivHigh) (by native_decide)

def r179 : Gens × ℕ := ([([(8,9)],true), ([(6,7)],true), ([(4,5)],true), ([(2,3)],true), ([(2,4),(3,5),(6,8),(7,9)],false), ([(2,4),(3,5),(6,9),(7,8)],false), ([(2,5),(3,4),(6,8),(7,9)],false), ([(2,5),(3,4),(6,9),(7,8)],false)], 11002068)
theorem r179_ok : Nat.card {f : D 10 // ∀ g ∈ r179.1, gEl 10 g • f = f} = r179.2 :=
  card_fixed_dual (sy := [some [(0,1)], some [(4,5)], some [(0,1)], some [(2,5),(3,4)], some [(6,7)], some [(0,1)], some [(6,7)], some [(2,6),(3,7),(4,8),(5,9)], some [(2,3)], some [(0,1)], some [(2,3)], some [(2,4),(3,5)], some [(4,5)], some [(0,1)], some [(4,5)], none, some [(4,5)], some [(0,1)], some [(4,5)], some [(3,5),(2,4)], some [(2,3)], some [(0,1)], some [(2,3)], some [(5,9),(4,8),(3,7),(2,6)], some [(6,7)], some [(0,1)], some [(6,7)], some [(3,4),(2,5)], some [(0,1)], some [(4,5)], some [(0,1)]]) (piv := pivHigh) (by native_decide)

def r180 : Gens × ℕ := ([([(2,6),(3,7),(4,8),(5,9)],false), ([(0,1),(2,4),(3,5),(4,5)],false)], 749204)
theorem r180_ok : Nat.card {f : D 10 // ∀ g ∈ r180.1, gEl 10 g • f = f} = r180.2 :=
  card_fixed_dual (sy := [none]) (piv := pivHigh) (by native_decide)

def r214 : Gens × ℕ := ([([],true), ([(6,8),(7,9),(8,9)],false), ([(6,9),(7,8),(8,9)],false), ([(2,3),(4,5),(8,9)],false), ([(2,3),(4,5),(6,7)],false), ([(0,1),(2,3),(8,9)],false), ([(0,1),(2,3),(6,7)],false)], 1883980)
theorem r214_ok : Nat.card {f : D 10 // ∀ g ∈ r214.1, gEl 10 g • f = f} = r214.2 :=
  card_fixed_dual (sy := [some [(0,1)], some [(8,9)], some [(0,1)], some [(0,4),(1,5)], some [(8,9)], some [(4,5)], some [(8,9)], none, some [(8,9)], some [(4,5)], some [(8,9)], some [(1,5),(0,4)], some [(0,1)], some [(8,9)], some [(0,1)]]) (piv := pivHigh) (by native_decide)

def r245 : Gens × ℕ := ([([(6,8),(7,9),(8,9)],true), ([(6,9),(7,8),(8,9)],true), ([(2,4),(3,5),(4,5)],false), ([(2,5),(3,4),(4,5)],false), ([(4,5),(8,9)],false), ([(4,5),(6,7)],false), ([(2,3),(8,9)],false), ([(2,3),(6,7)],false)], 114091664)
theorem r245_ok : Nat.card {f : D 10 // ∀ g ∈ r245.1, gEl 10 g • f = f} = r245.2 :=
  card_fixed_dual (sy := [some [(0,1)], some [(4,5)], some [(0,1)], some [(6,8),(7,9)], some [(6,7)], some [(0,1)], some [(6,7)], none, some [(6,7)], some [(0,1)], some [(6,7)], some [(7,9),(6,8)], some [(0,1)], some [(4,5)], some [(0,1)]]) (piv := pivHigh) (by native_decide)

def r247 : Gens × ℕ := ([([(2,4),(3,5),(4,5)],false), ([(2,3),(6,8),(7,9)],false), ([(6,7)],true)], 2968504)
theorem r247_ok : Nat.card {f : D 10 // ∀ g ∈ r247.1, gEl 10 g • f = f} = r247.2 :=
  card_fixed_dual (sy := [none]) (piv := pivHigh) (by native_decide)

def r255 : Gens × ℕ := ([([(2,4),(3,5),(4,5)],false), ([(0,1),(6,8),(7,9)],false), ([(6,8),(7,9),(8,9)],true)], 261572)
theorem r255_ok : Nat.card {f : D 10 // ∀ g ∈ r255.1, gEl 10 g • f = f} = r255.2 :=
  card_fixed_dual (sy := [none]) (piv := pivHigh) (by native_decide)

def r264 : Gens × ℕ := ([([(6,7),(8,9)],false), ([(4,5),(8,9)],false), ([(2,3),(8,9)],false), ([(0,1),(8,9)],false), ([(0,2),(1,3),(4,6),(5,7),(8,9)],false), ([(0,2),(1,3),(4,7),(5,6),(8,9)],false), ([(0,3),(1,2),(4,6),(5,7),(8,9)],false), ([(0,3),(1,2),(4,7),(5,6),(8,9)],false)], 20776967112)
theorem r264_ok : Nat.card {f : D 10 // ∀ g ∈ r264.1, gEl 10 g • f = f} = r264.2 :=
  card_fixed_dual (sy := [some [(4,5)], some [(0,3),(1,2)], some [(6,7)], some [(0,7),(1,6),(2,4),(3,5)], some [(8,9)], some [(4,7),(5,6)], some [(0,1)], none, some [(0,1)], some [(5,6),(4,7)], some [(8,9)], some [(3,5),(2,4),(1,6),(0,7)], some [(6,7)], some [(1,2),(0,3)], some [(4,5)]]) (piv := pivHigh) (by native_decide)

def r269 : Gens × ℕ := ([([(6,8),(7,9)],true), ([(6,9),(7,8)],true), ([(4,5)],true), ([(0,1)],true), ([(2,3),(8,9)],true), ([(2,3),(6,7)],true)], 3476416)
theorem r269_ok : Nat.card {f : D 10 // ∀ g ∈ r269.1, gEl 10 g • f = f} = r269.2 :=
  card_fixed_dual (sy := [some [(0,1)], some [(2,3)], some [(0,1)], some [(0,4),(1,5)], some [(2,3)], some [(4,5)], some [(2,3)], none, some [(2,3)], some [(4,5)], some [(2,3)], some [(1,5),(0,4)], some [(0,1)], some [(2,3)], some [(0,1)]]) (piv := pivHigh) (by native_decide)

def r273 : Gens × ℕ := ([([(0,1),(6,8),(7,9)],false), ([(0,1),(6,9),(7,8)],false), ([(0,1),(4,5)],false), ([(0,1),(2,3)],false), ([(2,4),(3,5),(8,9)],false), ([(2,4),(3,5),(6,7)],false), ([(2,5),(3,4),(8,9)],false), ([(2,5),(3,4),(6,7)],false)], 2493675620)
theorem r273_ok : Nat.card {f : D 10 // ∀ g ∈ r273.1, gEl 10 g • f = f} = r273.2 :=
  card_fixed_dual (sy := [some [(4,5)], some [(8,9)], some [(0,1)], none, some [(0,1)], some [(8,9)], some [(4,5)]]) (piv := pivHigh) (by native_decide)

def r300 : Gens × ℕ := ([([(4,6),(5,7),(8,9)],false), ([(4,7),(5,6),(8,9)],false), ([(0,2),(1,3),(8,9)],false), ([(0,3),(1,2),(8,9)],false), ([(2,3),(6,7),(8,9)],false), ([(2,3),(4,5),(8,9)],false), ([(0,1),(6,7),(8,9)],false), ([(0,1),(4,5),(8,9)],false)], 399885936)
theorem r300_ok : Nat.card {f : D 10 // ∀ g ∈ r300.1, gEl 10 g • f = f} = r300.2 :=
  card_fixed_dual (sy := [some [(8,9)], some [(0,1)], some [(8,9)], some [(0,7),(1,6),(2,4),(3,5)], some [(2,3)], some [(8,9)], some [(2,3)], none, some [(2,3)], some [(8,9)], some [(2,3)], some [(3,5),(2,4),(1,6),(0,7)], some [(8,9)], some [(0,1)], some [(8,9)]]) (piv := pivHigh) (by native_decide)

def r312 : Gens × ℕ := ([([(0,1),(2,6),(3,7),(4,8),(5,9)],false), ([(2,6),(3,7),(4,8),(5,9),(6,8),(7,9),(8,9)],false)], 294532)
theorem r312_ok : Nat.card {f : D 10 // ∀ g ∈ r312.1, gEl 10 g • f = f} = r312.2 :=
  card_fixed_dual (sy := [none]) (piv := pivHigh) (by native_decide)

def r326 : Gens × ℕ := ([([(2,6),(3,7),(4,8),(5,9)],true), ([(2,4),(3,5),(4,5),(6,7)],false)], 375152)
theorem r326_ok : Nat.card {f : D 10 // ∀ g ∈ r326.1, gEl 10 g • f = f} = r326.2 :=
  card_fixed_dual (sy := [none]) (piv := pivHigh) (by native_decide)

def r358 : Gens × ℕ := ([([(2,3)],false), ([(2,4),(3,5)],false), ([(6,8),(7,9),(8,9)],false), ([(0,1),(6,7)],false)], 188791008)
theorem r358_ok : Nat.card {f : D 10 // ∀ g ∈ r358.1, gEl 10 g • f = f} = r358.2 :=
  card_fixed_dual (sy := [some [(2,3),(4,5),(6,7),(8,9)], some [(0,1)], none, some [(0,1)], some [(8,9),(6,7),(4,5),(2,3)]]) (piv := pivHigh) (by native_decide)

def r369 : Gens × ℕ := ([([(2,3)],false), ([],true), ([(6,8),(7,9)],false), ([(2,4),(3,5),(6,7)],false)], 905692)
theorem r369_ok : Nat.card {f : D 10 // ∀ g ∈ r369.1, gEl 10 g • f = f} = r369.2 :=
  card_fixed_dual (sy := [some [(2,3),(4,5),(6,7),(8,9)], some [(0,1)], none, some [(0,1)], some [(8,9),(6,7),(4,5),(2,3)]]) (piv := pivHigh) (by native_decide)

def r376 : Gens × ℕ := ([([(2,3)],false), ([(2,4),(3,5)],true), ([(6,8),(7,9)],false), ([(2,4),(3,5),(6,7)],false)], 854612)
theorem r376_ok : Nat.card {f : D 10 // ∀ g ∈ r376.1, gEl 10 g • f = f} = r376.2 :=
  card_fixed_dual (sy := [some [(2,3),(4,5),(6,7),(8,9)], some [(0,1)], none, some [(0,1)], some [(8,9),(6,7),(4,5),(2,3)]]) (piv := pivHigh) (by native_decide)

def r400 : Gens × ℕ := ([([(2,6),(3,7),(4,8),(5,9)],false), ([(0,1)],false), ([(2,8),(3,9),(4,6),(5,7),(8,9)],false)], 2391756)
theorem r400_ok : Nat.card {f : D 10 // ∀ g ∈ r400.1, gEl 10 g • f = f} = r400.2 :=
  card_fixed_dual (sy := [some [(2,3),(4,5),(6,7),(8,9)], none, some [(8,9),(6,7),(4,5),(2,3)]]) (piv := pivHigh) (by native_decide)

def r403 : Gens × ℕ := ([([(2,6),(3,7),(4,8),(5,9)],false), ([],true), ([(2,4),(3,5),(4,5)],false)], 1440)
theorem r403_ok : Nat.card {f : D 10 // ∀ g ∈ r403.1, gEl 10 g • f = f} = r403.2 :=
  card_fixed_dual (sy := [some [(2,5),(3,4),(4,5),(6,9),(7,8),(8,9)], some [(0,1)], none, some [(0,1)], some [(8,9),(7,8),(6,9),(4,5),(3,4),(2,5)]]) (piv := pivHigh) (by native_decide)

def r415 : Gens × ℕ := ([([(2,6),(3,7),(4,8),(5,9)],false), ([(0,1),(2,4),(3,5)],false), ([(2,7),(3,6),(4,8),(5,9)],false)], 705228)
theorem r415_ok : Nat.card {f : D 10 // ∀ g ∈ r415.1, gEl 10 g • f = f} = r415.2 :=
  card_fixed_dual (sy := [some [(6,7)], some [(0,1)], some [(2,3),(4,5),(8,9)], some [(0,1)], none, some [(0,1)], some [(8,9),(4,5),(2,3)], some [(0,1)], some [(6,7)]]) (piv := pivHigh) (by native_decide)

def r445 : Gens × ℕ := ([([(2,6),(3,7),(4,8),(5,9),(6,8),(7,9)],false), ([(2,4),(3,5)],true), ([(2,7),(3,6),(4,8),(5,9),(6,8),(7,9)],false)], 7056)
theorem r445_ok : Nat.card {f : D 10 // ∀ g ∈ r445.1, gEl 10 g • f = f} = r445.2 :=
  card_fixed_dual (sy := [some [(2,3),(4,5),(6,7),(8,9)], some [(0,1)], none, some [(0,1)], some [(8,9),(6,7),(4,5),(2,3)]]) (piv := pivHigh) (by native_decide)

def r470 : Gens × ℕ := ([([(2,4),(3,5)],false), ([],true), ([(2,6),(3,7),(4,8),(5,9),(6,7)],false)], 1440)
theorem r470_ok : Nat.card {f : D 10 // ∀ g ∈ r470.1, gEl 10 g • f = f} = r470.2 :=
  card_fixed_dual (sy := [some [(2,3),(4,5),(6,7),(8,9)], some [(0,1)], none, some [(0,1)], some [(8,9),(6,7),(4,5),(2,3)]]) (piv := pivHigh) (by native_decide)

def r471 : Gens × ℕ := ([([(2,4),(3,5)],false), ([(2,6),(3,7),(4,8),(5,9),(6,7)],false), ([(0,1),(2,3)],false)], 88708)
theorem r471_ok : Nat.card {f : D 10 // ∀ g ∈ r471.1, gEl 10 g • f = f} = r471.2 :=
  card_fixed_dual (sy := [some [(2,3),(4,5),(6,7),(8,9)], some [(0,1)], none, some [(0,1)], some [(8,9),(6,7),(4,5),(2,3)]]) (piv := pivHigh) (by native_decide)

end Dedekind.M10mod32
