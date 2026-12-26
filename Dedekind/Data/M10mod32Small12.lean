import Dedekind.Dual

/-! Generated file. Certified fixed-point counts. -/

namespace Dedekind.M10mod32

def r50 : Gens × ℕ := ([([(4,5)],false), ([(2,3)],false), ([(0,1),(6,7),(8,9)],false), ([(0,1),(6,9),(7,8)],false), ([(0,1),(2,4),(3,5)],false), ([(0,1),(2,5),(3,4)],false)], 34559431576)
theorem r50_ok : Nat.card {f : D 10 // ∀ g ∈ r50.1, gEl 10 g • f = f} = r50.2 :=
  card_fixed_dual (sy := [some [(0,1)], some [(7,9)], some [(0,1)], none, some [(0,1)], some [(7,9)], some [(0,1)]]) (piv := pivHigh) (by native_decide)

def r71 : Gens × ℕ := ([([(4,5)],true), ([(0,1)],false), ([(6,8),(7,9)],false), ([(6,9),(7,8)],false), ([(2,3),(8,9)],true), ([(2,3),(6,7)],true)], 35433672)
theorem r71_ok : Nat.card {f : D 10 // ∀ g ∈ r71.1, gEl 10 g • f = f} = r71.2 :=
  card_fixed_dual (sy := [some [(4,5)], some [(2,3)], some [(4,5)], none, some [(4,5)], some [(2,3)], some [(4,5)]]) (piv := pivHigh) (by native_decide)

def r84 : Gens × ℕ := ([([(4,5)],false), ([(2,3)],false), ([(0,1),(6,8),(7,9),(8,9)],false), ([(0,1),(6,9),(7,8),(8,9)],false), ([(2,4),(3,5),(8,9)],false), ([(2,4),(3,5),(6,7)],false), ([(2,5),(3,4),(8,9)],false), ([(2,5),(3,4),(6,7)],false)], 8656762056)
theorem r84_ok : Nat.card {f : D 10 // ∀ g ∈ r84.1, gEl 10 g • f = f} = r84.2 :=
  card_fixed_dual (sy := [some [(0,1)], some [(8,9)], some [(0,1)], none, some [(0,1)], some [(8,9)], some [(0,1)]]) (piv := pivHigh) (by native_decide)

def r88 : Gens × ℕ := ([([(6,8),(7,9),(8,9)],false), ([(6,9),(7,8),(8,9)],false), ([(4,5)],false), ([(2,3)],false), ([(0,1),(2,4),(3,5),(8,9)],false), ([(0,1),(2,4),(3,5),(6,7)],false), ([(0,1),(2,5),(3,4),(8,9)],false), ([(0,1),(2,5),(3,4),(6,7)],false)], 4475379180)
theorem r88_ok : Nat.card {f : D 10 // ∀ g ∈ r88.1, gEl 10 g • f = f} = r88.2 :=
  card_fixed_dual (sy := [some [(0,1)], some [(8,9)], some [(0,1)], none, some [(0,1)], some [(8,9)], some [(0,1)]]) (piv := pivHigh) (by native_decide)

def r94 : Gens × ℕ := ([([(6,8),(7,9),(8,9)],true), ([(6,9),(7,8),(8,9)],true), ([(4,5)],false), ([(2,3)],false), ([(0,1),(2,4),(3,5),(8,9)],true), ([(0,1),(2,4),(3,5),(6,7)],true), ([(0,1),(2,5),(3,4),(8,9)],true), ([(0,1),(2,5),(3,4),(6,7)],true)], 15031092)
theorem r94_ok : Nat.card {f : D 10 // ∀ g ∈ r94.1, gEl 10 g • f = f} = r94.2 :=
  card_fixed_dual (sy := [some [(0,1)], some [(8,9)], some [(0,1)], some [(6,8),(7,9)], some [(6,7)], some [(0,1)], some [(6,7)], none, some [(6,7)], some [(0,1)], some [(6,7)], some [(7,9),(6,8)], some [(0,1)], some [(8,9)], some [(0,1)]]) (piv := pivHigh) (by native_decide)

def r97 : Gens × ℕ := ([([(0,1)],false), ([(6,8),(7,9)],false), ([(6,9),(7,8)],false), ([(4,5),(8,9)],true), ([(4,5),(6,7)],true), ([(2,3),(8,9)],true), ([(2,3),(6,7)],true)], 110347680)
theorem r97_ok : Nat.card {f : D 10 // ∀ g ∈ r97.1, gEl 10 g • f = f} = r97.2 :=
  card_fixed_dual (sy := [some [(4,5)], some [(8,9)], some [(4,5)], some [(2,4),(3,5)], some [(8,9)], some [(2,3)], some [(8,9)], none, some [(8,9)], some [(2,3)], some [(8,9)], some [(3,5),(2,4)], some [(4,5)], some [(8,9)], some [(4,5)]]) (piv := pivHigh) (by native_decide)

def r104 : Gens × ℕ := ([([(2,6),(3,7),(4,8),(5,9)],false), ([(2,7),(3,6),(4,9),(5,8)],false), ([(2,8),(3,9),(4,6),(5,7)],false), ([(2,9),(3,8),(4,7),(5,6)],false), ([(6,7),(8,9)],false), ([(6,8),(7,9)],false), ([(6,9),(7,8)],false), ([(2,3),(4,5)],false), ([(2,4),(3,5)],false), ([(2,5),(3,4)],false)], 1272664388)
theorem r104_ok : Nat.card {f : D 10 // ∀ g ∈ r104.1, gEl 10 g • f = f} = r104.2 :=
  card_fixed_dual (sy := [some [(0,1)], some [(2,3),(6,7)], some [(0,1)], some [(3,4),(7,8)], some [(0,1)], some [(3,5),(7,9)], some [(0,1)], some [(4,5),(8,9)], some [(0,1)], some [(3,4),(7,8)], some [(0,1)], none, some [(0,1)], some [(7,8),(3,4)], some [(0,1)], some [(8,9),(4,5)], some [(0,1)], some [(7,9),(3,5)], some [(0,1)], some [(7,8),(3,4)], some [(0,1)], some [(6,7),(2,3)], some [(0,1)]]) (piv := pivHigh) (by native_decide)

def r121 : Gens × ℕ := ([([],true), ([(6,8),(7,9),(8,9)],false), ([(6,9),(7,8),(8,9)],false), ([(2,3),(4,5),(8,9)],false), ([(2,3),(4,5),(6,7)],false), ([(2,5),(3,4),(8,9)],false), ([(2,5),(3,4),(6,7)],false)], 2629600)
theorem r121_ok : Nat.card {f : D 10 // ∀ g ∈ r121.1, gEl 10 g • f = f} = r121.2 :=
  card_fixed_dual (sy := [some [(0,1)], some [(8,9)], some [(0,1)], some [(3,5)], some [(8,9)], some [(0,1)], some [(8,9)], none, some [(8,9)], some [(0,1)], some [(8,9)], some [(3,5)], some [(0,1)], some [(8,9)], some [(0,1)]]) (piv := pivHigh) (by native_decide)

def r123 : Gens × ℕ := ([([(2,3),(8,9)],false), ([(0,1),(8,9)],false), ([(0,2),(1,3)],false), ([(0,3),(1,2)],false), ([(4,5),(6,7)],false), ([(4,6),(5,7)],false), ([(4,7),(5,6)],false)], 32188631848)
theorem r123_ok : Nat.card {f : D 10 // ∀ g ∈ r123.1, gEl 10 g • f = f} = r123.2 :=
  card_fixed_dual (sy := [some [(8,9)], some [(6,7)], some [(8,9)], some [(4,7)], some [(5,7)], some [(8,9)], some [(5,7)], some [(6,7)], some [(5,6)], some [(8,9)], some [(5,6)], none, some [(5,6)], some [(8,9)], some [(5,6)], some [(6,7)], some [(5,7)], some [(8,9)], some [(5,7)], some [(4,7)], some [(8,9)], some [(6,7)], some [(8,9)]]) (piv := pivHigh) (by native_decide)

def r187 : Gens × ℕ := ([([(2,4),(3,5),(6,8),(7,9)],true), ([(2,4),(3,5),(6,9),(7,8)],true), ([(2,5),(3,4),(6,8),(7,9)],true), ([(2,5),(3,4),(6,9),(7,8)],true), ([(2,8),(3,9),(4,6),(5,7)],true), ([(2,8),(3,9),(4,7),(5,6)],true), ([(2,9),(3,8),(4,6),(5,7)],true), ([(2,9),(3,8),(4,7),(5,6)],true)], 8588492)
theorem r187_ok : Nat.card {f : D 10 // ∀ g ∈ r187.1, gEl 10 g • f = f} = r187.2 :=
  card_fixed_dual (sy := [some [(0,1)], some [(4,5)], some [(0,1)], some [(4,8),(5,9)], some [(4,5)], some [(0,1)], some [(4,5)], some [(2,9),(3,8),(4,7),(5,6)], some [(4,5)], some [(0,1)], some [(2,3)], some [(2,6),(3,7)], some [(6,7)], some [(0,1)], some [(6,7)], none, some [(6,7)], some [(0,1)], some [(6,7)], some [(3,7),(2,6)], some [(2,3)], some [(0,1)], some [(4,5)], some [(5,6),(4,7),(3,8),(2,9)], some [(4,5)], some [(0,1)], some [(4,5)], some [(5,9),(4,8)], some [(0,1)], some [(4,5)], some [(0,1)]]) (piv := pivHigh) (by native_decide)

def r188 : Gens × ℕ := ([([(0,1),(2,4),(3,5),(6,8),(7,9),(8,9)],false), ([(0,1),(2,4),(3,5),(6,9),(7,8),(8,9)],false), ([(0,1),(2,4),(3,5),(4,5),(6,8),(7,9)],false), ([(0,1),(2,4),(3,5),(4,5),(6,9),(7,8)],false), ([(0,1),(2,5),(3,4),(4,5),(6,8),(7,9)],false), ([(0,1),(2,5),(3,4),(4,5),(6,9),(7,8)],false), ([(0,1),(2,5),(3,4),(6,8),(7,9),(8,9)],false), ([(0,1),(2,5),(3,4),(6,9),(7,8),(8,9)],false), ([(0,1),(2,8),(3,9),(4,6),(5,7),(8,9)],false), ([(0,1),(2,8),(3,9),(4,6),(5,7),(6,7)],false), ([(0,1),(2,8),(3,9),(4,7),(5,6),(6,7)],false), ([(0,1),(2,8),(3,9),(4,7),(5,6),(8,9)],false), ([(0,1),(2,9),(3,8),(4,6),(5,7),(8,9)],false), ([(0,1),(2,9),(3,8),(4,6),(5,7),(6,7)],false), ([(0,1),(2,9),(3,8),(4,7),(5,6),(6,7)],false), ([(0,1),(2,9),(3,8),(4,7),(5,6),(8,9)],false)], 79726284)
theorem r188_ok : Nat.card {f : D 10 // ∀ g ∈ r188.1, gEl 10 g • f = f} = r188.2 :=
  card_fixed_dual (sy := [some [(0,1)], some [(4,5)], some [(0,1)], some [(4,8),(5,9)], some [(4,5)], some [(0,1)], some [(4,5)], none, some [(4,5)], some [(0,1)], some [(4,5)], some [(5,9),(4,8)], some [(0,1)], some [(4,5)], some [(0,1)]]) (piv := pivHigh) (by native_decide)

def r231 : Gens × ℕ := ([([(6,8),(7,9),(8,9)],false), ([(6,9),(7,8),(8,9)],false), ([(4,5),(8,9)],false), ([(4,5),(6,7)],false), ([(2,3)],true), ([(0,1)],true)], 5490288)
theorem r231_ok : Nat.card {f : D 10 // ∀ g ∈ r231.1, gEl 10 g • f = f} = r231.2 :=
  card_fixed_dual (sy := [some [(8,9)], some [(0,1)], some [(6,7)], some [(0,2),(1,3)], some [(0,1)], some [(4,5)], some [(0,1)], none, some [(0,1)], some [(4,5)], some [(0,1)], some [(1,3),(0,2)], some [(6,7)], some [(0,1)], some [(8,9)]]) (piv := pivHigh) (by native_decide)

def r266 : Gens × ℕ := ([([(0,1),(2,8),(3,9),(4,6),(5,7)],false), ([(0,1),(2,8),(3,9),(4,7),(5,6)],false), ([(0,1),(2,9),(3,8),(4,6),(5,7)],false), ([(0,1),(2,9),(3,8),(4,7),(5,6)],false), ([(2,6),(3,7),(4,8),(5,9),(8,9)],false), ([(2,6),(3,7),(4,8),(5,9),(6,7)],false), ([(2,6),(3,7),(4,9),(5,8),(8,9)],false), ([(2,6),(3,7),(4,9),(5,8),(6,7)],false), ([(2,7),(3,6),(4,8),(5,9),(6,7)],false), ([(2,7),(3,6),(4,8),(5,9),(8,9)],false), ([(2,7),(3,6),(4,9),(5,8),(6,7)],false), ([(2,7),(3,6),(4,9),(5,8),(8,9)],false)], 52639244)
theorem r266_ok : Nat.card {f : D 10 // ∀ g ∈ r266.1, gEl 10 g • f = f} = r266.2 :=
  card_fixed_dual (sy := [some [(0,1)], some [(4,5)], some [(0,1)], none, some [(0,1)], some [(4,5)], some [(0,1)]]) (piv := pivHigh) (by native_decide)

def r272 : Gens × ℕ := ([([(6,8),(7,9),(8,9)],true), ([(6,9),(7,8),(8,9)],true), ([(2,3),(8,9)],true), ([(2,3),(6,7)],true), ([(2,3),(4,5)],true), ([(0,1),(2,3)],true)], 16024936)
theorem r272_ok : Nat.card {f : D 10 // ∀ g ∈ r272.1, gEl 10 g • f = f} = r272.2 :=
  card_fixed_dual (sy := [some [(0,1)], some [(2,3)], some [(4,5)], some [(0,4),(1,5)], some [(2,3)], some [(0,1)], some [(2,3)], none, some [(2,3)], some [(0,1)], some [(2,3)], some [(1,5),(0,4)], some [(4,5)], some [(2,3)], some [(0,1)]]) (piv := pivHigh) (by native_decide)

def r284 : Gens × ℕ := ([([(2,3)],true), ([(2,3),(6,8),(7,9)],false), ([(2,4),(3,5),(4,5),(6,7)],false)], 905692)
theorem r284_ok : Nat.card {f : D 10 // ∀ g ∈ r284.1, gEl 10 g • f = f} = r284.2 :=
  card_fixed_dual (sy := [none]) (piv := pivHigh) (by native_decide)

def r292 : Gens × ℕ := ([([(2,6),(3,7),(4,8),(5,9),(6,8),(7,9)],false), ([(0,1),(2,7),(3,6),(4,8),(5,9)],false)], 1211180)
theorem r292_ok : Nat.card {f : D 10 // ∀ g ∈ r292.1, gEl 10 g • f = f} = r292.2 :=
  card_fixed_dual (sy := [none]) (piv := pivHigh) (by native_decide)

def r295 : Gens × ℕ := ([([(2,6),(3,7),(4,8),(5,9),(6,8),(7,9)],false), ([(2,7),(3,6),(4,8),(5,9),(6,8),(7,9)],true)], 73952)
theorem r295_ok : Nat.card {f : D 10 // ∀ g ∈ r295.1, gEl 10 g • f = f} = r295.2 :=
  card_fixed_dual (sy := [none]) (piv := pivHigh) (by native_decide)

def r297 : Gens × ℕ := ([([(0,1),(6,8),(7,9),(8,9)],false), ([(0,1),(6,9),(7,8),(8,9)],false), ([(0,1),(2,4),(3,5)],false), ([(0,1),(2,5),(3,4)],false), ([(4,5),(8,9)],false), ([(4,5),(6,7)],false), ([(2,3),(8,9)],false), ([(2,3),(6,7)],false)], 1103883160)
theorem r297_ok : Nat.card {f : D 10 // ∀ g ∈ r297.1, gEl 10 g • f = f} = r297.2 :=
  card_fixed_dual (sy := [some [(0,1)], some [(4,5)], some [(0,1)], none, some [(0,1)], some [(4,5)], some [(0,1)]]) (piv := pivHigh) (by native_decide)

def r306 : Gens × ℕ := ([([(2,4),(3,5)],true), ([(2,3),(6,8),(7,9)],false), ([(2,4),(3,5),(4,5),(6,7)],false)], 854612)
theorem r306_ok : Nat.card {f : D 10 // ∀ g ∈ r306.1, gEl 10 g • f = f} = r306.2 :=
  card_fixed_dual (sy := [none]) (piv := pivHigh) (by native_decide)

def r317 : Gens × ℕ := ([([(0,1),(2,6),(3,7),(4,8),(5,9)],false), ([(2,3),(4,5)],false), ([(2,8),(3,9),(4,6),(5,7),(6,9),(7,8),(8,9)],true)], 15968)
theorem r317_ok : Nat.card {f : D 10 // ∀ g ∈ r317.1, gEl 10 g • f = f} = r317.2 :=
  card_fixed_dual (sy := [none]) (piv := pivHigh) (by native_decide)

def r343 : Gens × ℕ := ([([(0,1),(2,6),(3,7),(4,8),(5,9),(6,8),(7,9),(8,9)],false), ([(0,1),(2,6),(3,7),(4,8),(5,9),(6,9),(7,8),(8,9)],false), ([(0,1),(2,6),(3,7),(4,9),(5,8),(6,9),(7,8),(8,9)],false), ([(0,1),(2,6),(3,7),(4,9),(5,8),(6,8),(7,9),(8,9)],false), ([(0,1),(2,7),(3,6),(4,8),(5,9),(6,8),(7,9),(8,9)],false), ([(0,1),(2,7),(3,6),(4,8),(5,9),(6,9),(7,8),(8,9)],false), ([(0,1),(2,7),(3,6),(4,9),(5,8),(6,9),(7,8),(8,9)],false), ([(0,1),(2,7),(3,6),(4,9),(5,8),(6,8),(7,9),(8,9)],false), ([(0,1),(2,8),(3,9),(4,6),(5,7),(6,8),(7,9),(8,9)],false), ([(0,1),(2,8),(3,9),(4,6),(5,7),(6,9),(7,8),(8,9)],false), ([(0,1),(2,8),(3,9),(4,7),(5,6),(6,8),(7,9),(8,9)],false), ([(0,1),(2,8),(3,9),(4,7),(5,6),(6,9),(7,8),(8,9)],false), ([(0,1),(2,9),(3,8),(4,6),(5,7),(6,9),(7,8),(8,9)],false), ([(0,1),(2,9),(3,8),(4,6),(5,7),(6,8),(7,9),(8,9)],false), ([(0,1),(2,9),(3,8),(4,7),(5,6),(6,9),(7,8),(8,9)],false), ([(0,1),(2,9),(3,8),(4,7),(5,6),(6,8),(7,9),(8,9)],false)], 22317180)
theorem r343_ok : Nat.card {f : D 10 // ∀ g ∈ r343.1, gEl 10 g • f = f} = r343.2 :=
  card_fixed_dual (sy := [some [(0,1)], some [(4,5)], some [(0,1)], some [(2,5),(3,4)], some [(6,7)], some [(0,1)], some [(6,7)], none, some [(6,7)], some [(0,1)], some [(6,7)], some [(3,4),(2,5)], some [(0,1)], some [(4,5)], some [(0,1)]]) (piv := pivHigh) (by native_decide)

def r347 : Gens × ℕ := ([([(0,1)],false), ([(0,2),(1,3)],false), ([(8,9)],false), ([(4,6),(5,7)],false), ([(4,7),(5,6)],false)], 6593422392)
theorem r347_ok : Nat.card {f : D 10 // ∀ g ∈ r347.1, gEl 10 g • f = f} = r347.2 :=
  card_fixed_dual (sy := [some [(4,6),(5,7)], some [(6,7)], none, some [(6,7)], some [(5,7),(4,6)]]) (piv := pivHigh) (by native_decide)

def r353 : Gens × ℕ := ([([(2,3)],false), ([(2,4),(3,5)],false), ([(6,7)],false), ([(6,8),(7,9)],false)], 102021748324)
theorem r353_ok : Nat.card {f : D 10 // ∀ g ∈ r353.1, gEl 10 g • f = f} = r353.2 :=
  card_fixed_dual (sy := [some [(2,3),(4,5),(6,7),(8,9)], some [(0,1)], some [(2,6),(3,7),(4,8),(5,9)], some [(0,1)], none, some [(0,1)], some [(5,9),(4,8),(3,7),(2,6)], some [(0,1)], some [(8,9),(6,7),(4,5),(2,3)]]) (piv := pivHigh) (by native_decide)

def r360 : Gens × ℕ := ([([(2,3)],false), ([(2,4),(3,5)],false), ([(0,1),(6,8),(7,9)],false), ([(6,8),(7,9),(8,9)],true)], 261572)
theorem r360_ok : Nat.card {f : D 10 // ∀ g ∈ r360.1, gEl 10 g • f = f} = r360.2 :=
  card_fixed_dual (sy := [some [(2,3),(4,5),(6,7),(8,9)], some [(0,1)], none, some [(0,1)], some [(8,9),(6,7),(4,5),(2,3)]]) (piv := pivHigh) (by native_decide)

def r391 : Gens × ℕ := ([([(2,4),(3,5)],false), ([(0,1),(2,3)],false), ([(2,3),(6,7)],false), ([(2,3),(6,8),(7,9)],false)], 188791008)
theorem r391_ok : Nat.card {f : D 10 // ∀ g ∈ r391.1, gEl 10 g • f = f} = r391.2 :=
  card_fixed_dual (sy := [some [(2,3),(4,5),(6,7),(8,9)], some [(0,1)], none, some [(0,1)], some [(8,9),(6,7),(4,5),(2,3)]]) (piv := pivHigh) (by native_decide)

def r407 : Gens × ℕ := ([([(2,6),(3,7),(4,8),(5,9)],false), ([],true), ([(2,7),(3,6),(4,8),(5,9),(6,8),(7,9)],false)], 2516)
theorem r407_ok : Nat.card {f : D 10 // ∀ g ∈ r407.1, gEl 10 g • f = f} = r407.2 :=
  card_fixed_dual (sy := [some [(2,3),(4,5),(6,7),(8,9)], some [(0,1)], none, some [(0,1)], some [(8,9),(6,7),(4,5),(2,3)]]) (piv := pivHigh) (by native_decide)

def r440 : Gens × ℕ := ([([(0,1),(2,3)],false), ([(2,6),(3,7),(4,8),(5,9),(6,8),(7,9)],false)], 617780)
theorem r440_ok : Nat.card {f : D 10 // ∀ g ∈ r440.1, gEl 10 g • f = f} = r440.2 :=
  card_fixed_dual (sy := [some [(2,3),(4,5),(6,7),(8,9)], some [(0,1)], none, some [(0,1)], some [(8,9),(6,7),(4,5),(2,3)]]) (piv := pivHigh) (by native_decide)

def r457 : Gens × ℕ := ([([(0,1)],false), ([(0,4),(1,5),(2,6),(3,7)],false), ([(8,9)],false), ([(0,6),(1,7),(2,4),(3,5)],false)], 2391756)
theorem r457_ok : Nat.card {f : D 10 // ∀ g ∈ r457.1, gEl 10 g • f = f} = r457.2 :=
  card_fixed_dual (sy := [some [(4,6),(5,7)], none, some [(5,7),(4,6)]]) (piv := pivHigh) (by native_decide)

def r458 : Gens × ℕ := ([([(0,1)],false), ([(0,4),(1,5),(2,6),(3,7)],false), ([],true), ([(0,6),(1,7),(2,4),(3,5)],false)], 12272)
theorem r458_ok : Nat.card {f : D 10 // ∀ g ∈ r458.1, gEl 10 g • f = f} = r458.2 :=
  card_fixed_dual (sy := [some [(8,9)], some [(4,6),(5,7)], some [(8,9)], none, some [(8,9)], some [(5,7),(4,6)], some [(8,9)]]) (piv := pivHigh) (by native_decide)

def r459 : Gens × ℕ := ([([(2,3)],false), ([(2,6),(3,7),(4,8),(5,9)],false), ([(0,1),(2,4),(3,5)],false)], 283188)
theorem r459_ok : Nat.card {f : D 10 // ∀ g ∈ r459.1, gEl 10 g • f = f} = r459.2 :=
  card_fixed_dual (sy := [some [(2,3),(4,5),(6,7),(8,9)], some [(0,1)], none, some [(0,1)], some [(8,9),(6,7),(4,5),(2,3)]]) (piv := pivHigh) (by native_decide)

def r467 : Gens × ℕ := ([([(2,4),(3,5)],false), ([(2,6),(3,7),(4,8),(5,9)],false), ([(0,1),(2,3)],false)], 133980)
theorem r467_ok : Nat.card {f : D 10 // ∀ g ∈ r467.1, gEl 10 g • f = f} = r467.2 :=
  card_fixed_dual (sy := [some [(2,3),(4,5),(6,7),(8,9)], some [(0,1)], none, some [(0,1)], some [(8,9),(6,7),(4,5),(2,3)]]) (piv := pivHigh) (by native_decide)

def r472 : Gens × ℕ := ([([(2,4),(3,5)],false), ([(2,6),(3,7),(4,8),(5,9),(6,7)],false), ([(2,3)],true)], 1440)
theorem r472_ok : Nat.card {f : D 10 // ∀ g ∈ r472.1, gEl 10 g • f = f} = r472.2 :=
  card_fixed_dual (sy := [some [(2,3),(4,5),(6,7),(8,9)], some [(0,1)], none, some [(0,1)], some [(8,9),(6,7),(4,5),(2,3)]]) (piv := pivHigh) (by native_decide)

def r477 : Gens × ℕ := ([([(0,1)],false), ([(2,4),(3,5),(4,5)],false), ([(2,6),(3,7),(4,8),(5,9),(6,7)],false)], 88708)
theorem r477_ok : Nat.card {f : D 10 // ∀ g ∈ r477.1, gEl 10 g • f = f} = r477.2 :=
  card_fixed_dual (sy := [some [(0,1)], none, some [(0,1)]]) (piv := pivHigh) (by native_decide)

end Dedekind.M10mod32
