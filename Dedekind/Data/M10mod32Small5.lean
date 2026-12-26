import Dedekind.Dual

/-! Generated file. Certified fixed-point counts. -/

namespace Dedekind.M10mod32

def r87 : Gens × ℕ := ([([(6,8),(7,9),(8,9)],true), ([(6,9),(7,8),(8,9)],true), ([(4,5)],false), ([(2,3)],false), ([(2,4),(3,5),(8,9)],true), ([(2,4),(3,5),(6,7)],true), ([(2,5),(3,4),(8,9)],true), ([(2,5),(3,4),(6,7)],true)], 63041716)
theorem r87_ok : Nat.card {f : D 10 // ∀ g ∈ r87.1, gEl 10 g • f = f} = r87.2 :=
  card_fixed_dual (sy := [some [(0,1)], some [(8,9)], some [(0,1)], some [(2,4),(3,5)], some [(6,7)], some [(0,1)], some [(6,7)], none, some [(6,7)], some [(0,1)], some [(6,7)], some [(3,5),(2,4)], some [(0,1)], some [(8,9)], some [(0,1)]]) (piv := pivHigh) (by native_decide)

def r101 : Gens × ℕ := ([([(0,1)],false), ([(8,9)],true), ([(6,7)],true), ([(4,5),(6,8),(7,9)],true), ([(4,5),(6,9),(7,8)],true), ([(2,3),(6,8),(7,9)],true), ([(2,3),(6,9),(7,8)],true)], 3320984)
theorem r101_ok : Nat.card {f : D 10 // ∀ g ∈ r101.1, gEl 10 g • f = f} = r101.2 :=
  card_fixed_dual (sy := [some [(4,5)], some [(8,9)], some [(4,5)], some [(2,4),(3,5)], some [(8,9)], some [(2,3)], some [(8,9)], none, some [(8,9)], some [(2,3)], some [(8,9)], some [(3,5),(2,4)], some [(4,5)], some [(8,9)], some [(4,5)]]) (piv := pivHigh) (by native_decide)

def r102 : Gens × ℕ := ([([(0,1)],false), ([(6,8),(7,9)],false), ([(2,4),(3,5)],false), ([(2,6),(3,7),(4,8),(5,9)],false), ([(2,7),(3,6),(4,9),(5,8)],false), ([(2,8),(3,9),(4,6),(5,7)],false), ([(2,9),(3,8),(4,7),(5,6)],false)], 133864956)
theorem r102_ok : Nat.card {f : D 10 // ∀ g ∈ r102.1, gEl 10 g • f = f} = r102.2 :=
  card_fixed_dual (sy := [some [(2,3),(4,5)], some [(3,5),(6,8)], some [(6,7),(8,9)], none, some [(8,9),(6,7)], some [(6,8),(3,5)], some [(4,5),(2,3)]]) (piv := pivHigh) (by native_decide)

def r105 : Gens × ℕ := ([([(2,6),(3,7),(4,8),(5,9)],false), ([(2,7),(3,6),(4,9),(5,8)],false), ([(2,8),(3,9),(4,6),(5,7)],false), ([(2,9),(3,8),(4,7),(5,6)],false), ([(0,1),(6,7),(8,9)],false), ([(0,1),(6,9),(7,8)],false), ([(0,1),(2,3),(4,5)],false), ([(0,1),(2,5),(3,4)],false)], 18575036)
theorem r105_ok : Nat.card {f : D 10 // ∀ g ∈ r105.1, gEl 10 g • f = f} = r105.2 :=
  card_fixed_dual (sy := [some [(0,1)], some [(3,5),(7,9)], some [(0,1)], none, some [(0,1)], some [(7,9),(3,5)], some [(0,1)]]) (piv := pivHigh) (by native_decide)

def r109 : Gens × ℕ := ([([(6,8),(7,9),(8,9)],false), ([(6,9),(7,8),(8,9)],false), ([(0,1),(2,3),(4,5)],false), ([(0,1),(2,4),(3,5)],false), ([(0,1),(2,5),(3,4)],false)], 6593422392)
theorem r109_ok : Nat.card {f : D 10 // ∀ g ∈ r109.1, gEl 10 g • f = f} = r109.2 :=
  card_fixed_dual (sy := [some [(8,9)], some [(4,5)], some [(8,9)], some [(3,4)], some [(3,5)], some [(8,9)], some [(3,5)], some [(2,3)], some [(3,4)], some [(8,9)], some [(3,4)], none, some [(3,4)], some [(8,9)], some [(3,4)], some [(2,3)], some [(3,5)], some [(8,9)], some [(3,5)], some [(3,4)], some [(8,9)], some [(4,5)], some [(8,9)]]) (piv := pivHigh) (by native_decide)

def r118 : Gens × ℕ := ([([],true), ([(6,8),(7,9)],false), ([(6,9),(7,8)],false), ([(2,3),(4,5),(8,9)],false), ([(2,3),(4,5),(6,7)],false), ([(0,1),(2,3),(8,9)],false), ([(0,1),(2,3),(6,7)],false)], 6598252)
theorem r118_ok : Nat.card {f : D 10 // ∀ g ∈ r118.1, gEl 10 g • f = f} = r118.2 :=
  card_fixed_dual (sy := [some [(0,1)], some [(8,9)], some [(0,1)], some [(0,4),(1,5)], some [(8,9)], some [(4,5)], some [(8,9)], none, some [(8,9)], some [(4,5)], some [(8,9)], some [(1,5),(0,4)], some [(0,1)], some [(8,9)], some [(0,1)]]) (piv := pivHigh) (by native_decide)

def r141 : Gens × ℕ := ([([(6,8),(7,9)],false), ([(6,9),(7,8)],false), ([(2,4),(3,5)],false), ([(2,5),(3,4)],false), ([(4,5),(8,9)],false), ([(4,5),(6,7)],false), ([(2,3),(8,9)],false), ([(2,3),(6,7)],false)], 296296324160)
theorem r141_ok : Nat.card {f : D 10 // ∀ g ∈ r141.1, gEl 10 g • f = f} = r141.2 :=
  card_fixed_dual (sy := [some [(0,1)], some [(4,5)], some [(0,1)], some [(2,7),(3,6),(4,8),(5,9)], some [(4,5)], some [(0,1)], some [(4,5)], none, some [(4,5)], some [(0,1)], some [(4,5)], some [(5,9),(4,8),(3,6),(2,7)], some [(0,1)], some [(4,5)], some [(0,1)]]) (piv := pivHigh) (by native_decide)

def r151 : Gens × ℕ := ([([(2,4),(3,5)],false), ([(2,5),(3,4)],false), ([(0,1),(6,8),(7,9),(8,9)],false), ([(0,1),(6,9),(7,8),(8,9)],false), ([(4,5),(6,8),(7,9)],false), ([(4,5),(6,9),(7,8)],false), ([(2,3),(6,8),(7,9)],false), ([(2,3),(6,9),(7,8)],false)], 1263986156)
theorem r151_ok : Nat.card {f : D 10 // ∀ g ∈ r151.1, gEl 10 g • f = f} = r151.2 :=
  card_fixed_dual (sy := [some [(0,1)], some [(2,3)], some [(0,1)], none, some [(0,1)], some [(2,3)], some [(0,1)]]) (piv := pivHigh) (by native_decide)

def r155 : Gens × ℕ := ([([(6,8),(7,9),(8,9)],false), ([(6,9),(7,8),(8,9)],false), ([(2,4),(3,5)],false), ([(2,5),(3,4)],false), ([(0,1),(4,5),(8,9)],false), ([(0,1),(4,5),(6,7)],false), ([(0,1),(2,3),(8,9)],false), ([(0,1),(2,3),(6,7)],false)], 660676360)
theorem r155_ok : Nat.card {f : D 10 // ∀ g ∈ r155.1, gEl 10 g • f = f} = r155.2 :=
  card_fixed_dual (sy := [some [(0,1)], some [(2,3)], some [(0,1)], none, some [(0,1)], some [(2,3)], some [(0,1)]]) (piv := pivHigh) (by native_decide)

def r160 : Gens × ℕ := ([([(2,4),(3,5)],false), ([(2,5),(3,4)],false), ([(0,1),(6,8),(7,9)],false), ([(6,8),(7,9),(8,9)],true)], 2464252)
theorem r160_ok : Nat.card {f : D 10 // ∀ g ∈ r160.1, gEl 10 g • f = f} = r160.2 :=
  card_fixed_dual (sy := [none]) (piv := pivHigh) (by native_decide)

def r186 : Gens × ℕ := ([([(0,1),(2,4),(3,5),(6,8),(7,9)],false), ([(0,1),(2,4),(3,5),(6,9),(7,8)],false), ([(0,1),(2,5),(3,4),(6,8),(7,9)],false), ([(0,1),(2,5),(3,4),(6,9),(7,8)],false), ([(0,1),(2,8),(3,9),(4,6),(5,7)],false), ([(0,1),(2,8),(3,9),(4,7),(5,6)],false), ([(0,1),(2,9),(3,8),(4,6),(5,7)],false), ([(0,1),(2,9),(3,8),(4,7),(5,6)],false)], 120714460)
theorem r186_ok : Nat.card {f : D 10 // ∀ g ∈ r186.1, gEl 10 g • f = f} = r186.2 :=
  card_fixed_dual (sy := [some [(0,1)], some [(4,5)], some [(0,1)], some [(4,8),(5,9)], some [(4,5)], some [(0,1)], some [(4,5)], none, some [(4,5)], some [(0,1)], some [(4,5)], some [(5,9),(4,8)], some [(0,1)], some [(4,5)], some [(0,1)]]) (piv := pivHigh) (by native_decide)

def r205 : Gens × ℕ := ([([(8,9)],false), ([(2,3),(4,6),(5,7)],false), ([(2,3),(4,7),(5,6)],false), ([(0,1),(4,6),(5,7)],false), ([(0,1),(4,7),(5,6)],false), ([(0,2),(1,3),(6,7)],false), ([(0,2),(1,3),(4,5)],false), ([(0,3),(1,2),(6,7)],false), ([(0,3),(1,2),(4,5)],false)], 8391167032)
theorem r205_ok : Nat.card {f : D 10 // ∀ g ∈ r205.1, gEl 10 g • f = f} = r205.2 :=
  card_fixed_dual (sy := [some [(6,7)], some [(0,1)], some [(6,7)], some [(0,4),(1,5),(2,7),(3,6)], some [(2,3)], some [(6,7)], some [(0,1)], none, some [(0,1)], some [(6,7)], some [(2,3)], some [(3,6),(2,7),(1,5),(0,4)], some [(6,7)], some [(0,1)], some [(6,7)]]) (piv := pivHigh) (by native_decide)

def r210 : Gens × ℕ := ([([(0,1)],false), ([(2,3),(4,5)],false), ([(2,3),(6,8),(7,9)],true), ([(2,4),(3,5),(6,7)],true)], 726592)
theorem r210_ok : Nat.card {f : D 10 // ∀ g ∈ r210.1, gEl 10 g • f = f} = r210.2 :=
  card_fixed_dual (sy := [none]) (piv := pivHigh) (by native_decide)

def r235 : Gens × ℕ := ([([(2,4),(3,5),(4,5)],false), ([(2,3)],true), ([(6,8),(7,9),(8,9)],false)], 258456)
theorem r235_ok : Nat.card {f : D 10 // ∀ g ∈ r235.1, gEl 10 g • f = f} = r235.2 :=
  card_fixed_dual (sy := [none]) (piv := pivHigh) (by native_decide)

def r258 : Gens × ℕ := ([([(2,4),(3,5),(4,5)],false), ([(6,8),(7,9)],true), ([(0,1),(6,8),(7,9),(8,9)],false)], 77840)
theorem r258_ok : Nat.card {f : D 10 // ∀ g ∈ r258.1, gEl 10 g • f = f} = r258.2 :=
  card_fixed_dual (sy := [none]) (piv := pivHigh) (by native_decide)

def r276 : Gens × ℕ := ([([(0,1),(6,8),(7,9),(8,9)],false), ([(0,1),(6,9),(7,8),(8,9)],false), ([(0,1),(4,5)],false), ([(0,1),(2,3)],false), ([(2,4),(3,5),(8,9)],false), ([(2,4),(3,5),(6,7)],false), ([(2,5),(3,4),(8,9)],false), ([(2,5),(3,4),(6,7)],false)], 388200004)
theorem r276_ok : Nat.card {f : D 10 // ∀ g ∈ r276.1, gEl 10 g • f = f} = r276.2 :=
  card_fixed_dual (sy := [some [(4,5)], some [(8,9)], some [(0,1)], none, some [(0,1)], some [(8,9)], some [(4,5)]]) (piv := pivHigh) (by native_decide)

def r296 : Gens × ℕ := ([([(4,6),(5,7),(8,9)],false), ([(4,7),(5,6),(8,9)],false), ([(0,2),(1,3),(8,9)],false), ([(0,3),(1,2),(8,9)],false), ([(2,3),(6,7)],false), ([(2,3),(4,5)],false), ([(0,1),(6,7)],false), ([(0,1),(4,5)],false)], 2408891256)
theorem r296_ok : Nat.card {f : D 10 // ∀ g ∈ r296.1, gEl 10 g • f = f} = r296.2 :=
  card_fixed_dual (sy := [some [(8,9)], some [(0,1)], some [(8,9)], some [(0,7),(1,6),(2,4),(3,5)], some [(2,3)], some [(8,9)], some [(2,3)], none, some [(2,3)], some [(8,9)], some [(2,3)], some [(3,5),(2,4),(1,6),(0,7)], some [(8,9)], some [(0,1)], some [(8,9)]]) (piv := pivHigh) (by native_decide)

def r299 : Gens × ℕ := ([([(0,1),(2,4),(3,5)],false), ([(2,3),(6,8),(7,9)],false), ([(2,4),(3,5),(6,7)],true)], 880560)
theorem r299_ok : Nat.card {f : D 10 // ∀ g ∈ r299.1, gEl 10 g • f = f} = r299.2 :=
  card_fixed_dual (sy := [none]) (piv := pivHigh) (by native_decide)

def r304 : Gens × ℕ := ([([(6,8),(7,9)],true), ([(6,9),(7,8)],true), ([(2,4),(3,5)],true), ([(2,5),(3,4)],true), ([(4,5),(8,9)],false), ([(4,5),(6,7)],false), ([(2,3),(8,9)],false), ([(2,3),(6,7)],false)], 11197440)
theorem r304_ok : Nat.card {f : D 10 // ∀ g ∈ r304.1, gEl 10 g • f = f} = r304.2 :=
  card_fixed_dual (sy := [some [(0,1)], some [(4,5)], some [(0,1)], some [(2,5),(3,4)], some [(6,7)], some [(0,1)], some [(6,7)], some [(2,6),(3,7),(4,8),(5,9)], some [(2,3)], some [(0,1)], some [(2,3)], some [(2,4),(3,5)], some [(4,5)], some [(0,1)], some [(4,5)], none, some [(4,5)], some [(0,1)], some [(4,5)], some [(3,5),(2,4)], some [(2,3)], some [(0,1)], some [(2,3)], some [(5,9),(4,8),(3,7),(2,6)], some [(6,7)], some [(0,1)], some [(6,7)], some [(3,4),(2,5)], some [(0,1)], some [(4,5)], some [(0,1)]]) (piv := pivHigh) (by native_decide)

def r325 : Gens × ℕ := ([([(2,6),(3,7),(4,8),(5,9)],true), ([(2,3),(4,5)],false), ([(0,1),(2,8),(3,9),(4,6),(5,7),(6,9),(7,8),(8,9)],false)], 7424)
theorem r325_ok : Nat.card {f : D 10 // ∀ g ∈ r325.1, gEl 10 g • f = f} = r325.2 :=
  card_fixed_dual (sy := [none]) (piv := pivHigh) (by native_decide)

def r330 : Gens × ℕ := ([([(2,6),(3,7),(4,8),(5,9),(6,8),(7,9),(8,9)],false), ([(2,8),(3,9),(4,6),(5,7),(6,9),(7,8),(8,9)],true)], 11240)
theorem r330_ok : Nat.card {f : D 10 // ∀ g ∈ r330.1, gEl 10 g • f = f} = r330.2 :=
  card_fixed_dual (sy := [none]) (piv := pivHigh) (by native_decide)

def r361 : Gens × ℕ := ([([(2,3)],false), ([(2,4),(3,5)],false), ([(6,8),(7,9)],true), ([(0,1),(6,8),(7,9),(8,9)],false)], 77840)
theorem r361_ok : Nat.card {f : D 10 // ∀ g ∈ r361.1, gEl 10 g • f = f} = r361.2 :=
  card_fixed_dual (sy := [some [(2,3),(4,5),(6,7),(8,9)], some [(0,1)], none, some [(0,1)], some [(8,9),(6,7),(4,5),(2,3)]]) (piv := pivHigh) (by native_decide)

def r368 : Gens × ℕ := ([([(2,3)],false), ([(0,1)],false), ([(2,4),(3,5),(6,7)],false), ([(2,4),(3,5),(6,8),(7,9)],false)], 188791008)
theorem r368_ok : Nat.card {f : D 10 // ∀ g ∈ r368.1, gEl 10 g • f = f} = r368.2 :=
  card_fixed_dual (sy := [some [(2,3),(4,5),(6,7),(8,9)], none, some [(8,9),(6,7),(4,5),(2,3)]]) (piv := pivHigh) (by native_decide)

def r370 : Gens × ℕ := ([([(2,3)],false), ([],true), ([(2,4),(3,5),(6,7)],false), ([(2,4),(3,5),(6,8),(7,9)],false)], 258456)
theorem r370_ok : Nat.card {f : D 10 // ∀ g ∈ r370.1, gEl 10 g • f = f} = r370.2 :=
  card_fixed_dual (sy := [some [(2,3),(4,5),(6,7),(8,9)], some [(0,1)], none, some [(0,1)], some [(8,9),(6,7),(4,5),(2,3)]]) (piv := pivHigh) (by native_decide)

def r375 : Gens × ℕ := ([([(2,3)],false), ([(2,4),(3,5)],true), ([(6,7)],false), ([(2,4),(3,5),(6,8),(7,9)],false)], 6354972)
theorem r375_ok : Nat.card {f : D 10 // ∀ g ∈ r375.1, gEl 10 g • f = f} = r375.2 :=
  card_fixed_dual (sy := [some [(2,3),(4,5),(6,7),(8,9)], some [(0,1)], none, some [(0,1)], some [(8,9),(6,7),(4,5),(2,3)]]) (piv := pivHigh) (by native_decide)

def r389 : Gens × ℕ := ([([(2,4),(3,5)],false), ([(2,6),(3,7),(4,8),(5,9),(6,7)],false)], 3746844)
theorem r389_ok : Nat.card {f : D 10 // ∀ g ∈ r389.1, gEl 10 g • f = f} = r389.2 :=
  card_fixed_dual (sy := [some [(2,3),(4,5),(6,7),(8,9)], some [(0,1)], none, some [(0,1)], some [(8,9),(6,7),(4,5),(2,3)]]) (piv := pivHigh) (by native_decide)

def r392 : Gens × ℕ := ([([(2,4),(3,5)],false), ([(2,3)],true), ([(6,8),(7,9)],false), ([(2,3),(6,7)],false)], 448352)
theorem r392_ok : Nat.card {f : D 10 // ∀ g ∈ r392.1, gEl 10 g • f = f} = r392.2 :=
  card_fixed_dual (sy := [some [(2,3),(4,5),(6,7),(8,9)], some [(0,1)], none, some [(0,1)], some [(8,9),(6,7),(4,5),(2,3)]]) (piv := pivHigh) (by native_decide)

def r419 : Gens × ℕ := ([([(2,6),(3,7),(4,8),(5,9)],false), ([(0,1),(2,4),(3,5),(4,5)],false), ([(2,7),(3,6),(4,8),(5,9)],false)], 437268)
theorem r419_ok : Nat.card {f : D 10 // ∀ g ∈ r419.1, gEl 10 g • f = f} = r419.2 :=
  card_fixed_dual (sy := [some [(6,7)], some [(0,1)], some [(2,3),(4,5),(8,9)], some [(0,1)], none, some [(0,1)], some [(8,9),(4,5),(2,3)], some [(0,1)], some [(6,7)]]) (piv := pivHigh) (by native_decide)

def r432 : Gens × ℕ := ([([(2,4),(3,5),(4,5)],false), ([(0,1),(2,6),(3,7),(4,8),(5,9)],false), ([(2,3),(6,7)],false)], 1144212)
theorem r432_ok : Nat.card {f : D 10 // ∀ g ∈ r432.1, gEl 10 g • f = f} = r432.2 :=
  card_fixed_dual (sy := [some [(2,3),(4,5),(6,7),(8,9)], some [(0,1)], none, some [(0,1)], some [(8,9),(6,7),(4,5),(2,3)]]) (piv := pivHigh) (by native_decide)

def r448 : Gens × ℕ := ([([(0,1),(2,4),(3,5)],false), ([(2,6),(3,7),(4,8),(5,9),(6,8),(7,9),(8,9)],false)], 162932)
theorem r448_ok : Nat.card {f : D 10 // ∀ g ∈ r448.1, gEl 10 g • f = f} = r448.2 :=
  card_fixed_dual (sy := [some [(2,3),(4,5),(6,7),(8,9)], some [(0,1)], none, some [(0,1)], some [(8,9),(6,7),(4,5),(2,3)]]) (piv := pivHigh) (by native_decide)

def r451 : Gens × ℕ := ([([(2,6),(3,7),(4,8),(5,9)],true), ([(2,6),(3,7),(4,8),(5,9),(6,8),(7,9),(8,9)],false), ([(2,8),(3,9),(4,6),(5,7),(6,9),(7,8),(8,9)],false)], 3844)
theorem r451_ok : Nat.card {f : D 10 // ∀ g ∈ r451.1, gEl 10 g • f = f} = r451.2 :=
  card_fixed_dual (sy := [some [(2,3),(4,5),(6,7),(8,9)], some [(0,1)], none, some [(0,1)], some [(8,9),(6,7),(4,5),(2,3)]]) (piv := pivHigh) (by native_decide)

end Dedekind.M10mod32
