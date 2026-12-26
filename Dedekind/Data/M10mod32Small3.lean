import Dedekind.Dual

/-! Generated file. Certified fixed-point counts. -/

namespace Dedekind.M10mod32

def r14 : Gens × ℕ := ([([(6,8),(7,9),(8,9)],true), ([(6,9),(7,8),(8,9)],true), ([(4,5)],false), ([(2,3)],false), ([(2,4),(3,5)],false), ([(2,5),(3,4)],false)], 1028909436)
theorem r14_ok : Nat.card {f : D 10 // ∀ g ∈ r14.1, gEl 10 g • f = f} = r14.2 :=
  card_fixed_dual (sy := [some [(0,1)], some [(8,9)], some [(0,1)], some [(6,8),(7,9)], some [(6,7)], some [(0,1)], some [(6,7)], none, some [(6,7)], some [(0,1)], some [(6,7)], some [(7,9),(6,8)], some [(0,1)], some [(8,9)], some [(0,1)]]) (piv := pivHigh) (by native_decide)

def r46 : Gens × ℕ := ([([],true), ([(2,3)],false), ([(6,8),(7,9),(8,9)],false), ([(6,9),(7,8),(8,9)],false), ([(4,5),(8,9)],false), ([(4,5),(6,7)],false)], 133846164)
theorem r46_ok : Nat.card {f : D 10 // ∀ g ∈ r46.1, gEl 10 g • f = f} = r46.2 :=
  card_fixed_dual (sy := [some [(8,9)], some [(0,1)], some [(4,5)], none, some [(4,5)], some [(0,1)], some [(8,9)]]) (piv := pivHigh) (by native_decide)

def r51 : Gens × ℕ := ([([(8,9)],false), ([(6,7)],false), ([(0,1),(2,3),(4,5),(6,8),(7,9)],false), ([(0,1),(2,3),(4,5),(6,9),(7,8)],false), ([(2,3),(4,5)],false), ([(0,1),(4,5)],false), ([(0,1),(2,3)],false)], 3903402052588)
theorem r51_ok : Nat.card {f : D 10 // ∀ g ∈ r51.1, gEl 10 g • f = f} = r51.2 :=
  card_fixed_dual (sy := [some [(0,1)], some [(2,4),(3,5)], some [(2,3)], some [(0,2),(1,3)], some [(0,1)], some [(0,4),(1,5)], some [(4,5)], some [(2,4),(3,5)], some [(2,3)], some [(0,2),(1,3)], some [(0,1)], none, some [(0,1)], some [(1,3),(0,2)], some [(2,3)], some [(3,5),(2,4)], some [(4,5)], some [(1,5),(0,4)], some [(0,1)], some [(1,3),(0,2)], some [(2,3)], some [(3,5),(2,4)], some [(0,1)]]) (piv := pivHigh) (by native_decide)

def r67 : Gens × ℕ := ([([(8,9)],true), ([(6,7)],true), ([(4,5)],false), ([(2,3)],false), ([(2,4),(3,5),(6,8),(7,9)],true), ([(2,4),(3,5),(6,9),(7,8)],true), ([(2,5),(3,4),(6,8),(7,9)],true), ([(2,5),(3,4),(6,9),(7,8)],true)], 17483160)
theorem r67_ok : Nat.card {f : D 10 // ∀ g ∈ r67.1, gEl 10 g • f = f} = r67.2 :=
  card_fixed_dual (sy := [some [(0,1)], some [(8,9)], some [(0,1)], some [(2,5),(3,4)], some [(0,1)], some [(8,9)], some [(0,1)], none, some [(0,1)], some [(8,9)], some [(0,1)], some [(3,4),(2,5)], some [(0,1)], some [(8,9)], some [(0,1)]]) (piv := pivHigh) (by native_decide)

def r99 : Gens × ℕ := ([([(0,1)],false), ([(6,8),(7,9),(8,9)],false), ([(6,9),(7,8),(8,9)],false), ([(4,5),(8,9)],true), ([(4,5),(6,7)],true), ([(2,3),(8,9)],true), ([(2,3),(6,7)],true)], 5490288)
theorem r99_ok : Nat.card {f : D 10 // ∀ g ∈ r99.1, gEl 10 g • f = f} = r99.2 :=
  card_fixed_dual (sy := [some [(4,5)], some [(8,9)], some [(4,5)], some [(2,4),(3,5)], some [(8,9)], some [(2,3)], some [(8,9)], none, some [(8,9)], some [(2,3)], some [(8,9)], some [(3,5),(2,4)], some [(4,5)], some [(8,9)], some [(4,5)]]) (piv := pivHigh) (by native_decide)

def r119 : Gens × ℕ := ([([(2,4),(3,5)],false), ([],true), ([(2,3),(6,8),(7,9),(8,9)],false)], 1433664)
theorem r119_ok : Nat.card {f : D 10 // ∀ g ∈ r119.1, gEl 10 g • f = f} = r119.2 :=
  card_fixed_dual (sy := [none]) (piv := pivHigh) (by native_decide)

def r120 : Gens × ℕ := ([([(2,4),(3,5)],false), ([],true), ([(2,6),(3,7),(4,8),(5,9),(6,9),(7,8)],false)], 62284)
theorem r120_ok : Nat.card {f : D 10 // ∀ g ∈ r120.1, gEl 10 g • f = f} = r120.2 :=
  card_fixed_dual (sy := [none]) (piv := pivHigh) (by native_decide)

def r126 : Gens × ℕ := ([([(6,8),(7,9),(8,9)],false), ([(6,9),(7,8),(8,9)],false), ([(2,4),(3,5)],false), ([(2,5),(3,4)],false), ([(0,1),(4,5)],false), ([(0,1),(2,3)],false)], 660676360)
theorem r126_ok : Nat.card {f : D 10 // ∀ g ∈ r126.1, gEl 10 g • f = f} = r126.2 :=
  card_fixed_dual (sy := [some [(4,5)], some [(8,9)], some [(0,1)], none, some [(0,1)], some [(8,9)], some [(4,5)]]) (piv := pivHigh) (by native_decide)

def r131 : Gens × ℕ := ([([(4,5)],true), ([(2,3)],true), ([(2,4),(3,5)],false), ([(2,5),(3,4)],false), ([(6,7),(8,9)],false), ([(6,8),(7,9)],false), ([(6,9),(7,8)],false)], 51628560)
theorem r131_ok : Nat.card {f : D 10 // ∀ g ∈ r131.1, gEl 10 g • f = f} = r131.2 :=
  card_fixed_dual (sy := [some [(0,1)], some [(8,9)], some [(0,1)], some [(7,8)], some [(7,9)], some [(0,1)], some [(7,9)], some [(6,7)], some [(7,8)], some [(0,1)], some [(7,8)], some [(4,5)], some [(7,9)], some [(0,1)], some [(8,9)], some [(0,1)], some [(7,8)], some [(7,9)], some [(0,1)], some [(7,9)], some [(8,9)], some [(7,8)], some [(0,1)], none, some [(0,1)], some [(7,8)], some [(8,9)], some [(7,9)], some [(0,1)], some [(7,9)], some [(7,8)], some [(0,1)], some [(8,9)], some [(0,1)], some [(7,9)], some [(4,5)], some [(7,8)], some [(0,1)], some [(7,8)], some [(6,7)], some [(7,9)], some [(0,1)], some [(7,9)], some [(7,8)], some [(0,1)], some [(8,9)], some [(0,1)]]) (piv := pivHigh) (by native_decide)

def r132 : Gens × ℕ := ([([(6,7),(8,9)],true), ([(6,9),(7,8)],true), ([(4,5)],true), ([(2,3)],true), ([(2,4),(3,5)],false), ([(2,5),(3,4)],false)], 8318396)
theorem r132_ok : Nat.card {f : D 10 // ∀ g ∈ r132.1, gEl 10 g • f = f} = r132.2 :=
  card_fixed_dual (sy := [some [(0,1)], some [(7,9)], some [(0,1)], some [(4,5)], some [(6,8)], some [(0,1)], some [(6,8)], none, some [(6,8)], some [(0,1)], some [(6,8)], some [(4,5)], some [(0,1)], some [(7,9)], some [(0,1)]]) (piv := pivHigh) (by native_decide)

def r216 : Gens × ℕ := ([([],true), ([(2,4),(3,5),(6,8),(7,9),(8,9)],false), ([(2,4),(3,5),(6,9),(7,8),(8,9)],false), ([(2,4),(3,5),(4,5),(6,8),(7,9)],false), ([(2,4),(3,5),(4,5),(6,9),(7,8)],false), ([(2,5),(3,4),(4,5),(6,8),(7,9)],false), ([(2,5),(3,4),(4,5),(6,9),(7,8)],false), ([(2,5),(3,4),(6,8),(7,9),(8,9)],false), ([(2,5),(3,4),(6,9),(7,8),(8,9)],false)], 5926252)
theorem r216_ok : Nat.card {f : D 10 // ∀ g ∈ r216.1, gEl 10 g • f = f} = r216.2 :=
  card_fixed_dual (sy := [some [(0,1)], some [(4,5)], some [(0,1)], some [(2,4),(3,5)], some [(0,1)], some [(6,7)], some [(0,1)], some [(2,8),(3,9),(4,6),(5,7)], some [(0,1)], some [(6,7)], some [(0,1)], some [(6,8),(7,9)], some [(0,1)], some [(8,9)], some [(0,1)], none, some [(0,1)], some [(8,9)], some [(0,1)], some [(7,9),(6,8)], some [(0,1)], some [(6,7)], some [(0,1)], some [(5,7),(4,6),(3,9),(2,8)], some [(0,1)], some [(6,7)], some [(0,1)], some [(3,5),(2,4)], some [(0,1)], some [(4,5)], some [(0,1)]]) (piv := pivHigh) (by native_decide)

def r243 : Gens × ℕ := ([([(6,8),(7,9)],true), ([(6,9),(7,8)],true), ([(2,4),(3,5),(4,5)],false), ([(2,5),(3,4),(4,5)],false), ([(4,5),(8,9)],false), ([(4,5),(6,7)],false), ([(2,3),(8,9)],false), ([(2,3),(6,7)],false)], 114091664)
theorem r243_ok : Nat.card {f : D 10 // ∀ g ∈ r243.1, gEl 10 g • f = f} = r243.2 :=
  card_fixed_dual (sy := [some [(0,1)], some [(4,5)], some [(0,1)], some [(6,8),(7,9)], some [(6,7)], some [(0,1)], some [(6,7)], none, some [(6,7)], some [(0,1)], some [(6,7)], some [(7,9),(6,8)], some [(0,1)], some [(4,5)], some [(0,1)]]) (piv := pivHigh) (by native_decide)

def r270 : Gens × ℕ := ([([(6,8),(7,9),(8,9)],true), ([(6,9),(7,8),(8,9)],true), ([(4,5)],true), ([(0,1)],true), ([(2,3),(8,9)],true), ([(2,3),(6,7)],true)], 1844464)
theorem r270_ok : Nat.card {f : D 10 // ∀ g ∈ r270.1, gEl 10 g • f = f} = r270.2 :=
  card_fixed_dual (sy := [some [(0,1)], some [(2,3)], some [(4,5)], some [(0,4),(1,5)], some [(2,3)], some [(0,1)], some [(2,3)], none, some [(2,3)], some [(0,1)], some [(2,3)], some [(1,5),(0,4)], some [(4,5)], some [(2,3)], some [(0,1)]]) (piv := pivHigh) (by native_decide)

def r281 : Gens × ℕ := ([([(0,1),(2,3)],false), ([(6,8),(7,9)],true), ([(2,4),(3,5),(4,5),(6,8),(7,9),(8,9)],false)], 355360)
theorem r281_ok : Nat.card {f : D 10 // ∀ g ∈ r281.1, gEl 10 g • f = f} = r281.2 :=
  card_fixed_dual (sy := [none]) (piv := pivHigh) (by native_decide)

def r282 : Gens × ℕ := ([([(0,1),(2,3)],false), ([(2,4),(3,5),(4,5),(6,8),(7,9)],false), ([(6,8),(7,9),(8,9)],true)], 675168)
theorem r282_ok : Nat.card {f : D 10 // ∀ g ∈ r282.1, gEl 10 g • f = f} = r282.2 :=
  card_fixed_dual (sy := [none]) (piv := pivHigh) (by native_decide)

def r287 : Gens × ℕ := ([([(2,3)],true), ([(2,4),(3,5),(6,8),(7,9)],false), ([(0,1),(2,4),(3,5),(6,7)],false)], 283032)
theorem r287_ok : Nat.card {f : D 10 // ∀ g ∈ r287.1, gEl 10 g • f = f} = r287.2 :=
  card_fixed_dual (sy := [none]) (piv := pivHigh) (by native_decide)

def r289 : Gens × ℕ := ([([(2,3)],true), ([(0,1),(6,8),(7,9)],false), ([(2,4),(3,5),(4,5),(6,8),(7,9),(8,9)],false)], 89312)
theorem r289_ok : Nat.card {f : D 10 // ∀ g ∈ r289.1, gEl 10 g • f = f} = r289.2 :=
  card_fixed_dual (sy := [none]) (piv := pivHigh) (by native_decide)

def r314 : Gens × ℕ := ([([(0,1),(6,7),(8,9)],false), ([(0,1),(2,3),(4,5)],false), ([(4,5),(6,8),(7,9)],false), ([(2,3),(6,9),(7,8)],false), ([(2,4),(3,5),(8,9)],false), ([(2,5),(3,4),(6,7)],false), ([(2,6),(3,7),(4,8),(5,9),(6,7),(8,9)],false), ([(2,7),(3,6),(4,9),(5,8),(6,7),(8,9)],false), ([(2,8),(3,9),(4,7),(5,6),(6,7),(8,9)],false), ([(2,9),(3,8),(4,6),(5,7),(6,7),(8,9)],false)], 904712)
theorem r314_ok : Nat.card {f : D 10 // ∀ g ∈ r314.1, gEl 10 g • f = f} = r314.2 :=
  card_fixed_dual (sy := [some [(0,1)], none, some [(0,1)]]) (piv := pivHigh) (by native_decide)

def r336 : Gens × ℕ := ([([(6,8),(7,9),(8,9)],true), ([(6,9),(7,8),(8,9)],true), ([(2,4),(3,5),(4,5)],true), ([(2,5),(3,4),(4,5)],true), ([(4,5),(8,9)],false), ([(4,5),(6,7)],false), ([(2,3),(8,9)],false), ([(2,3),(6,7)],false)], 11836932)
theorem r336_ok : Nat.card {f : D 10 // ∀ g ∈ r336.1, gEl 10 g • f = f} = r336.2 :=
  card_fixed_dual (sy := [some [(0,1)], some [(4,5)], some [(0,1)], some [(2,5),(3,4)], some [(6,7)], some [(0,1)], some [(6,7)], some [(2,6),(3,7),(4,8),(5,9)], some [(2,3)], some [(0,1)], some [(2,3)], some [(2,4),(3,5)], some [(4,5)], some [(0,1)], some [(4,5)], none, some [(4,5)], some [(0,1)], some [(4,5)], some [(3,5),(2,4)], some [(2,3)], some [(0,1)], some [(2,3)], some [(5,9),(4,8),(3,7),(2,6)], some [(6,7)], some [(0,1)], some [(6,7)], some [(3,4),(2,5)], some [(0,1)], some [(4,5)], some [(0,1)]]) (piv := pivHigh) (by native_decide)

def r348 : Gens × ℕ := ([([(2,3)],false), ([(2,4),(3,5)],false), ([(0,1)],false), ([(6,8),(7,9),(8,9)],false)], 188791008)
theorem r348_ok : Nat.card {f : D 10 // ∀ g ∈ r348.1, gEl 10 g • f = f} = r348.2 :=
  card_fixed_dual (sy := [some [(0,1),(2,3),(4,5),(6,8),(7,9),(8,9)], none, some [(8,9),(7,9),(6,8),(4,5),(2,3),(0,1)]]) (piv := pivHigh) (by native_decide)

def r351 : Gens × ℕ := ([([(2,3)],false), ([(2,4),(3,5)],false), ([],true), ([(6,8),(7,9),(8,9)],false)], 258456)
theorem r351_ok : Nat.card {f : D 10 // ∀ g ∈ r351.1, gEl 10 g • f = f} = r351.2 :=
  card_fixed_dual (sy := [some [(2,3),(4,5),(6,7),(8,9)], some [(0,1)], none, some [(0,1)], some [(8,9),(6,7),(4,5),(2,3)]]) (piv := pivHigh) (by native_decide)

def r380 : Gens × ℕ := ([([(2,4),(3,5)],false), ([(2,6),(3,7),(4,8),(5,9)],false), ([(0,1)],false), ([(2,5),(3,4)],false)], 6581412)
theorem r380_ok : Nat.card {f : D 10 // ∀ g ∈ r380.1, gEl 10 g • f = f} = r380.2 :=
  card_fixed_dual (sy := [some [(2,3),(6,7)], some [(4,5),(8,9)], none, some [(8,9),(4,5)], some [(6,7),(2,3)]]) (piv := pivHigh) (by native_decide)

def r381 : Gens × ℕ := ([([(2,4),(3,5)],false), ([(2,6),(3,7),(4,8),(5,9)],false), ([],true), ([(2,5),(3,4)],false)], 23336)
theorem r381_ok : Nat.card {f : D 10 // ∀ g ∈ r381.1, gEl 10 g • f = f} = r381.2 :=
  card_fixed_dual (sy := [some [(2,3),(6,7)], some [(0,1)], some [(4,5),(8,9)], some [(0,1)], none, some [(0,1)], some [(8,9),(4,5)], some [(0,1)], some [(6,7),(2,3)]]) (piv := pivHigh) (by native_decide)

def r395 : Gens × ℕ := ([([(2,4),(3,5)],false), ([(2,6),(3,7),(4,8),(5,9)],true), ([(2,3),(6,7)],false)], 375152)
theorem r395_ok : Nat.card {f : D 10 // ∀ g ∈ r395.1, gEl 10 g • f = f} = r395.2 :=
  card_fixed_dual (sy := [some [(2,3),(4,5),(6,7),(8,9)], some [(0,1)], none, some [(0,1)], some [(8,9),(6,7),(4,5),(2,3)]]) (piv := pivHigh) (by native_decide)

def r410 : Gens × ℕ := ([([(2,6),(3,7),(4,8),(5,9)],false), ([(2,4),(3,5),(4,5)],false), ([(2,7),(3,6),(4,8),(5,9)],true)], 1440)
theorem r410_ok : Nat.card {f : D 10 // ∀ g ∈ r410.1, gEl 10 g • f = f} = r410.2 :=
  card_fixed_dual (sy := [some [(2,3),(4,5),(6,7),(8,9)], some [(0,1)], none, some [(0,1)], some [(8,9),(6,7),(4,5),(2,3)]]) (piv := pivHigh) (by native_decide)

def r453 : Gens × ℕ := ([([(0,1)],false), ([(0,2),(1,3)],false), ([(8,9)],false), ([(4,5)],false), ([(4,6),(5,7)],false)], 188791008)
theorem r453_ok : Nat.card {f : D 10 // ∀ g ∈ r453.1, gEl 10 g • f = f} = r453.2 :=
  card_fixed_dual (sy := [some [(0,1),(2,3)], some [(0,4),(1,5),(2,6),(3,7)], none, some [(3,7),(2,6),(1,5),(0,4)], some [(2,3),(0,1)]]) (piv := pivHigh) (by native_decide)

def r461 : Gens × ℕ := ([([(2,3)],false), ([(0,1)],false), ([(2,6),(3,7),(4,8),(5,9),(6,8),(7,9)],false)], 397972)
theorem r461_ok : Nat.card {f : D 10 // ∀ g ∈ r461.1, gEl 10 g • f = f} = r461.2 :=
  card_fixed_dual (sy := [some [(0,1)], none, some [(0,1)]]) (piv := pivHigh) (by native_decide)

def r469 : Gens × ℕ := ([([(2,4),(3,5)],false), ([(0,1)],false), ([(2,6),(3,7),(4,8),(5,9),(6,7)],false)], 88708)
theorem r469_ok : Nat.card {f : D 10 // ∀ g ∈ r469.1, gEl 10 g • f = f} = r469.2 :=
  card_fixed_dual (sy := [some [(0,1)], none, some [(0,1)]]) (piv := pivHigh) (by native_decide)

def r476 : Gens × ℕ := ([([(2,6),(3,7),(4,8),(5,9)],false), ([(2,4),(3,5),(4,5)],false), ([(2,3)],true)], 1440)
theorem r476_ok : Nat.card {f : D 10 // ∀ g ∈ r476.1, gEl 10 g • f = f} = r476.2 :=
  card_fixed_dual (sy := [some [(2,3),(4,5),(6,7),(8,9)], some [(0,1)], none, some [(0,1)], some [(8,9),(6,7),(4,5),(2,3)]]) (piv := pivHigh) (by native_decide)

end Dedekind.M10mod32
