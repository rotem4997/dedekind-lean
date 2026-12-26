import Dedekind.Dual

/-! Generated file. Certified fixed-point counts. -/

namespace Dedekind.M10mod32

def r16 : Gens × ℕ := ([([],true), ([(4,5)],false), ([(2,3)],false), ([(2,4),(3,5),(6,8),(7,9)],false), ([(2,4),(3,5),(6,9),(7,8)],false), ([(2,5),(3,4),(6,8),(7,9)],false), ([(2,5),(3,4),(6,9),(7,8)],false)], 53017892)
theorem r16_ok : Nat.card {f : D 10 // ∀ g ∈ r16.1, gEl 10 g • f = f} = r16.2 :=
  card_fixed_dual (sy := [some [(0,1)], some [(8,9)], some [(0,1)], some [(2,4),(3,5)], some [(6,7)], some [(0,1)], some [(6,7)], none, some [(6,7)], some [(0,1)], some [(6,7)], some [(3,5),(2,4)], some [(0,1)], some [(8,9)], some [(0,1)]]) (piv := pivHigh) (by native_decide)

def r45 : Gens × ℕ := ([([],true), ([(2,3)],false), ([(6,8),(7,9)],false), ([(6,9),(7,8)],false), ([(4,5),(8,9)],false), ([(4,5),(6,7)],false)], 472260740)
theorem r45_ok : Nat.card {f : D 10 // ∀ g ∈ r45.1, gEl 10 g • f = f} = r45.2 :=
  card_fixed_dual (sy := [some [(8,9)], some [(0,1)], some [(4,5)], none, some [(4,5)], some [(0,1)], some [(8,9)]]) (piv := pivHigh) (by native_decide)

def r68 : Gens × ℕ := ([([(4,5)],false), ([(2,3)],false), ([(0,1),(8,9)],true), ([(0,1),(6,7)],true), ([(2,4),(3,5),(6,8),(7,9)],true), ([(2,4),(3,5),(6,9),(7,8)],true), ([(2,5),(3,4),(6,8),(7,9)],true), ([(2,5),(3,4),(6,9),(7,8)],true)], 8554320)
theorem r68_ok : Nat.card {f : D 10 // ∀ g ∈ r68.1, gEl 10 g • f = f} = r68.2 :=
  card_fixed_dual (sy := [some [(0,1)], some [(8,9)], some [(0,1)], some [(2,5),(3,4)], some [(0,1)], some [(6,7)], some [(0,1)], none, some [(0,1)], some [(6,7)], some [(0,1)], some [(3,4),(2,5)], some [(0,1)], some [(8,9)], some [(0,1)]]) (piv := pivHigh) (by native_decide)

def r112 : Gens × ℕ := ([([(0,1)],false), ([(6,8),(7,9),(8,9)],false), ([(6,9),(7,8),(8,9)],false), ([(2,3),(4,5),(8,9)],false), ([(2,3),(4,5),(6,7)],false), ([(2,5),(3,4),(8,9)],false), ([(2,5),(3,4),(6,7)],false)], 6593422392)
theorem r112_ok : Nat.card {f : D 10 // ∀ g ∈ r112.1, gEl 10 g • f = f} = r112.2 :=
  card_fixed_dual (sy := [some [(8,9)], some [(3,5)], some [(8,9)], none, some [(8,9)], some [(3,5)], some [(8,9)]]) (piv := pivHigh) (by native_decide)

def r125 : Gens × ℕ := ([([(6,8),(7,9)],false), ([(6,9),(7,8)],false), ([(0,1),(2,3),(4,5),(8,9)],false), ([(0,1),(2,3),(4,5),(6,7)],false), ([(2,3),(4,5)],false), ([(0,1),(4,5)],false), ([(0,1),(2,3)],false)], 2992544370312)
theorem r125_ok : Nat.card {f : D 10 // ∀ g ∈ r125.1, gEl 10 g • f = f} = r125.2 :=
  card_fixed_dual (sy := [some [(0,1)], some [(2,4),(3,5)], some [(2,3)], some [(0,2),(1,3)], some [(0,1)], some [(0,4),(1,5)], some [(4,5)], some [(2,4),(3,5)], some [(2,3)], some [(0,2),(1,3)], some [(0,1)], none, some [(0,1)], some [(1,3),(0,2)], some [(2,3)], some [(3,5),(2,4)], some [(4,5)], some [(1,5),(0,4)], some [(0,1)], some [(1,3),(0,2)], some [(2,3)], some [(3,5),(2,4)], some [(0,1)]]) (piv := pivHigh) (by native_decide)

def r158 : Gens × ℕ := ([([(2,4),(3,5)],false), ([(6,7)],true), ([(2,3),(6,8),(7,9),(8,9)],false)], 1479540)
theorem r158_ok : Nat.card {f : D 10 // ∀ g ∈ r158.1, gEl 10 g • f = f} = r158.2 :=
  card_fixed_dual (sy := [none]) (piv := pivHigh) (by native_decide)

def r163 : Gens × ℕ := ([([(2,4),(3,5)],false), ([(2,5),(3,4)],false), ([(6,8),(7,9)],true), ([(0,1),(6,8),(7,9),(8,9)],false)], 620224)
theorem r163_ok : Nat.card {f : D 10 // ∀ g ∈ r163.1, gEl 10 g • f = f} = r163.2 :=
  card_fixed_dual (sy := [none]) (piv := pivHigh) (by native_decide)

def r195 : Gens × ℕ := ([([(2,6),(3,7),(4,8),(5,9)],false), ([(2,7),(3,6),(4,8),(5,9),(6,8),(7,9)],true)], 230964)
theorem r195_ok : Nat.card {f : D 10 // ∀ g ∈ r195.1, gEl 10 g • f = f} = r195.2 :=
  card_fixed_dual (sy := [none]) (piv := pivHigh) (by native_decide)

def r201 : Gens × ℕ := ([([(0,1)],false), ([(2,4),(3,5),(4,5)],false), ([(2,5),(3,4),(4,5)],false), ([(4,5),(6,8),(7,9),(8,9)],false), ([(4,5),(6,9),(7,8),(8,9)],false), ([(2,3),(6,8),(7,9),(8,9)],false), ([(2,3),(6,9),(7,8),(8,9)],false)], 188791008)
theorem r201_ok : Nat.card {f : D 10 // ∀ g ∈ r201.1, gEl 10 g • f = f} = r201.2 :=
  card_fixed_dual (sy := [some [(8,9)], some [(2,3)], some [(6,7)], none, some [(6,7)], some [(2,3)], some [(8,9)]]) (piv := pivHigh) (by native_decide)

def r211 : Gens × ℕ := ([([],true), ([(6,8),(7,9),(8,9)],false), ([(6,9),(7,8),(8,9)],false), ([(4,5),(8,9)],false), ([(4,5),(6,7)],false), ([(2,3),(8,9)],false), ([(2,3),(6,7)],false)], 133846164)
theorem r211_ok : Nat.card {f : D 10 // ∀ g ∈ r211.1, gEl 10 g • f = f} = r211.2 :=
  card_fixed_dual (sy := [some [(8,9)], some [(0,1)], some [(4,5)], some [(2,4),(3,5)], some [(0,1)], some [(2,3)], some [(0,1)], none, some [(0,1)], some [(2,3)], some [(0,1)], some [(3,5),(2,4)], some [(4,5)], some [(0,1)], some [(8,9)]]) (piv := pivHigh) (by native_decide)

def r213 : Gens × ℕ := ([([],true), ([(6,8),(7,9),(8,9)],false), ([(0,1),(4,5)],false), ([(0,1),(2,3)],false)], 1883980)
theorem r213_ok : Nat.card {f : D 10 // ∀ g ∈ r213.1, gEl 10 g • f = f} = r213.2 :=
  card_fixed_dual (sy := [none]) (piv := pivHigh) (by native_decide)

def r215 : Gens × ℕ := ([([],true), ([(2,4),(3,5),(4,5)],false), ([(2,3),(6,8),(7,9),(8,9)],false)], 258456)
theorem r215_ok : Nat.card {f : D 10 // ∀ g ∈ r215.1, gEl 10 g • f = f} = r215.2 :=
  card_fixed_dual (sy := [none]) (piv := pivHigh) (by native_decide)

def r248 : Gens × ℕ := ([([(2,4),(3,5),(4,5)],false), ([(2,5),(3,4),(4,5)],false), ([(0,1),(6,8),(7,9),(8,9)],false), ([(0,1),(6,9),(7,8),(8,9)],false), ([(4,5),(6,8),(7,9)],false), ([(4,5),(6,9),(7,8)],false), ([(2,3),(6,8),(7,9)],false), ([(2,3),(6,9),(7,8)],false)], 660676360)
theorem r248_ok : Nat.card {f : D 10 // ∀ g ∈ r248.1, gEl 10 g • f = f} = r248.2 :=
  card_fixed_dual (sy := [some [(0,1)], some [(2,3)], some [(0,1)], none, some [(0,1)], some [(2,3)], some [(0,1)]]) (piv := pivHigh) (by native_decide)

def r274 : Gens × ℕ := ([([(0,1),(6,8),(7,9)],false), ([(0,1),(6,9),(7,8)],false), ([(0,1),(4,5)],false), ([(0,1),(2,3)],false), ([(2,4),(3,5),(6,8),(7,9),(8,9)],false), ([(2,4),(3,5),(6,9),(7,8),(8,9)],false), ([(2,5),(3,4),(6,8),(7,9),(8,9)],false), ([(2,5),(3,4),(6,9),(7,8),(8,9)],false)], 1223585960)
theorem r274_ok : Nat.card {f : D 10 // ∀ g ∈ r274.1, gEl 10 g • f = f} = r274.2 :=
  card_fixed_dual (sy := [some [(4,5)], some [(8,9)], some [(0,1)], none, some [(0,1)], some [(8,9)], some [(4,5)]]) (piv := pivHigh) (by native_decide)

def r277 : Gens × ℕ := ([([(0,1),(6,8),(7,9),(8,9)],false), ([(0,1),(6,9),(7,8),(8,9)],false), ([(0,1),(4,5)],false), ([(0,1),(2,3)],false), ([(2,4),(3,5),(6,8),(7,9)],false), ([(2,4),(3,5),(6,9),(7,8)],false), ([(2,5),(3,4),(6,8),(7,9)],false), ([(2,5),(3,4),(6,9),(7,8)],false)], 283393656)
theorem r277_ok : Nat.card {f : D 10 // ∀ g ∈ r277.1, gEl 10 g • f = f} = r277.2 :=
  card_fixed_dual (sy := [some [(4,5)], some [(8,9)], some [(0,1)], none, some [(0,1)], some [(8,9)], some [(4,5)]]) (piv := pivHigh) (by native_decide)

def r288 : Gens × ℕ := ([([(2,3)],true), ([(0,1),(6,8),(7,9)],false), ([(2,4),(3,5),(6,8),(7,9),(8,9)],false)], 289296)
theorem r288_ok : Nat.card {f : D 10 // ∀ g ∈ r288.1, gEl 10 g • f = f} = r288.2 :=
  card_fixed_dual (sy := [none]) (piv := pivHigh) (by native_decide)

def r301 : Gens × ℕ := ([([(0,1),(2,4),(3,5)],false), ([(2,4),(3,5),(6,8),(7,9)],false), ([(2,3),(6,7)],true)], 1061776)
theorem r301_ok : Nat.card {f : D 10 // ∀ g ∈ r301.1, gEl 10 g • f = f} = r301.2 :=
  card_fixed_dual (sy := [none]) (piv := pivHigh) (by native_decide)

def r305 : Gens × ℕ := ([([(6,8),(7,9),(8,9)],true), ([(6,9),(7,8),(8,9)],true), ([(2,4),(3,5)],true), ([(2,5),(3,4)],true), ([(4,5),(8,9)],false), ([(4,5),(6,7)],false), ([(2,3),(8,9)],false), ([(2,3),(6,7)],false)], 6354972)
theorem r305_ok : Nat.card {f : D 10 // ∀ g ∈ r305.1, gEl 10 g • f = f} = r305.2 :=
  card_fixed_dual (sy := [some [(0,1)], some [(4,5)], some [(0,1)], some [(2,4),(3,5)], some [(0,1)], some [(6,7)], some [(0,1)], none, some [(0,1)], some [(6,7)], some [(0,1)], some [(3,5),(2,4)], some [(0,1)], some [(4,5)], some [(0,1)]]) (piv := pivHigh) (by native_decide)

def r311 : Gens × ℕ := ([([(2,4),(3,5)],true), ([(0,1),(2,3),(6,7)],false), ([(2,4),(3,5),(6,8),(7,9),(8,9)],false)], 219312)
theorem r311_ok : Nat.card {f : D 10 // ∀ g ∈ r311.1, gEl 10 g • f = f} = r311.2 :=
  card_fixed_dual (sy := [none]) (piv := pivHigh) (by native_decide)

def r319 : Gens × ℕ := ([([(0,1),(2,6),(3,7),(4,8),(5,9)],false), ([(2,7),(3,6),(4,8),(5,9),(6,8),(7,9)],true)], 59776)
theorem r319_ok : Nat.card {f : D 10 // ∀ g ∈ r319.1, gEl 10 g • f = f} = r319.2 :=
  card_fixed_dual (sy := [none]) (piv := pivHigh) (by native_decide)

def r328 : Gens × ℕ := ([([(2,6),(3,7),(4,8),(5,9),(6,8),(7,9),(8,9)],false), ([(2,6),(3,7),(4,8),(5,9),(6,9),(7,8),(8,9)],false), ([(2,6),(3,7),(4,9),(5,8),(6,9),(7,8),(8,9)],false), ([(2,6),(3,7),(4,9),(5,8),(6,8),(7,9),(8,9)],false), ([(2,7),(3,6),(4,8),(5,9),(6,8),(7,9),(8,9)],false), ([(2,7),(3,6),(4,8),(5,9),(6,9),(7,8),(8,9)],false), ([(2,7),(3,6),(4,9),(5,8),(6,9),(7,8),(8,9)],false), ([(2,7),(3,6),(4,9),(5,8),(6,8),(7,9),(8,9)],false), ([(2,8),(3,9),(4,6),(5,7),(6,8),(7,9),(8,9)],false), ([(2,8),(3,9),(4,6),(5,7),(6,9),(7,8),(8,9)],false), ([(2,8),(3,9),(4,7),(5,6),(6,8),(7,9),(8,9)],false), ([(2,8),(3,9),(4,7),(5,6),(6,9),(7,8),(8,9)],false), ([(2,9),(3,8),(4,6),(5,7),(6,9),(7,8),(8,9)],false), ([(2,9),(3,8),(4,6),(5,7),(6,8),(7,9),(8,9)],false), ([(2,9),(3,8),(4,7),(5,6),(6,9),(7,8),(8,9)],false), ([(2,9),(3,8),(4,7),(5,6),(6,8),(7,9),(8,9)],false)], 28023444)
theorem r328_ok : Nat.card {f : D 10 // ∀ g ∈ r328.1, gEl 10 g • f = f} = r328.2 :=
  card_fixed_dual (sy := [some [(0,1)], some [(4,5)], some [(0,1)], some [(2,5),(3,4)], some [(6,7)], some [(0,1)], some [(6,7)], none, some [(6,7)], some [(0,1)], some [(6,7)], some [(3,4),(2,5)], some [(0,1)], some [(4,5)], some [(0,1)]]) (piv := pivHigh) (by native_decide)

def r349 : Gens × ℕ := ([([(6,7)],false), ([(6,8),(7,9)],false), ([(4,5)],false), ([(0,1)],true), ([(0,1),(2,3)],false)], 5490288)
theorem r349_ok : Nat.card {f : D 10 // ∀ g ∈ r349.1, gEl 10 g • f = f} = r349.2 :=
  card_fixed_dual (sy := [some [(0,1),(6,7),(8,9)], some [(2,3)], none, some [(2,3)], some [(8,9),(6,7),(0,1)]]) (piv := pivHigh) (by native_decide)

def r354 : Gens × ℕ := ([([(2,3)],false), ([(2,4),(3,5)],false), ([(6,7)],false), ([(0,1),(6,8),(7,9)],false)], 4475379180)
theorem r354_ok : Nat.card {f : D 10 // ∀ g ∈ r354.1, gEl 10 g • f = f} = r354.2 :=
  card_fixed_dual (sy := [some [(2,3),(4,5),(6,7),(8,9)], some [(0,1)], none, some [(0,1)], some [(8,9),(6,7),(4,5),(2,3)]]) (piv := pivHigh) (by native_decide)

def r359 : Gens × ℕ := ([([(2,3)],false), ([(2,4),(3,5)],false), ([(6,8),(7,9),(8,9)],false), ([(6,7)],true)], 258456)
theorem r359_ok : Nat.card {f : D 10 // ∀ g ∈ r359.1, gEl 10 g • f = f} = r359.2 :=
  card_fixed_dual (sy := [some [(2,3),(4,5),(6,7),(8,9)], some [(0,1)], none, some [(0,1)], some [(8,9),(6,7),(4,5),(2,3)]]) (piv := pivHigh) (by native_decide)

def r397 : Gens × ℕ := ([([(2,4),(3,5)],false), ([(2,6),(3,7),(4,8),(5,9),(6,7)],true)], 392836)
theorem r397_ok : Nat.card {f : D 10 // ∀ g ∈ r397.1, gEl 10 g • f = f} = r397.2 :=
  card_fixed_dual (sy := [some [(2,3),(4,5),(6,7),(8,9)], some [(0,1)], none, some [(0,1)], some [(8,9),(6,7),(4,5),(2,3)]]) (piv := pivHigh) (by native_decide)

def r412 : Gens × ℕ := ([([(2,6),(3,7),(4,8),(5,9)],false), ([(0,1),(2,3)],false), ([(2,8),(3,9),(4,6),(5,7),(8,9)],false)], 2391756)
theorem r412_ok : Nat.card {f : D 10 // ∀ g ∈ r412.1, gEl 10 g • f = f} = r412.2 :=
  card_fixed_dual (sy := [some [(2,3),(4,5),(6,7),(8,9)], some [(0,1)], none, some [(0,1)], some [(8,9),(6,7),(4,5),(2,3)]]) (piv := pivHigh) (by native_decide)

def r427 : Gens × ℕ := ([([],true), ([(2,6),(3,7),(4,8),(5,9),(6,8),(7,9)],false), ([(2,7),(3,6),(4,8),(5,9),(6,8),(7,9)],false)], 7216)
theorem r427_ok : Nat.card {f : D 10 // ∀ g ∈ r427.1, gEl 10 g • f = f} = r427.2 :=
  card_fixed_dual (sy := [some [(4,5),(6,7),(8,9)], some [(2,3)], some [(0,1)], some [(2,3)], none, some [(2,3)], some [(0,1)], some [(2,3)], some [(8,9),(6,7),(4,5)]]) (piv := pivHigh) (by native_decide)

def r442 : Gens × ℕ := ([([(2,3)],true), ([(2,6),(3,7),(4,8),(5,9),(6,8),(7,9)],false)], 8172)
theorem r442_ok : Nat.card {f : D 10 // ∀ g ∈ r442.1, gEl 10 g • f = f} = r442.2 :=
  card_fixed_dual (sy := [some [(2,3),(4,5),(6,7),(8,9)], some [(0,1)], none, some [(0,1)], some [(8,9),(6,7),(4,5),(2,3)]]) (piv := pivHigh) (by native_decide)

def r444 : Gens × ℕ := ([([(2,6),(3,7),(4,8),(5,9),(6,8),(7,9)],false), ([(0,1),(2,4),(3,5)],false), ([(2,7),(3,6),(4,8),(5,9),(6,8),(7,9)],false)], 416508)
theorem r444_ok : Nat.card {f : D 10 // ∀ g ∈ r444.1, gEl 10 g • f = f} = r444.2 :=
  card_fixed_dual (sy := [some [(2,3),(4,5),(6,7),(8,9)], some [(0,1)], none, some [(0,1)], some [(8,9),(6,7),(4,5),(2,3)]]) (piv := pivHigh) (by native_decide)

end Dedekind.M10mod32
