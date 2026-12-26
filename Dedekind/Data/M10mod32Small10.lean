import Dedekind.Dual

/-! Generated file. Certified fixed-point counts. -/

namespace Dedekind.M10mod32

def r10 : Gens × ℕ := ([([(6,8),(7,9),(8,9)],false), ([(6,9),(7,8),(8,9)],false), ([(4,5)],false), ([(2,3)],false), ([(2,4),(3,5)],false), ([(2,5),(3,4)],false)], 102021748324)
theorem r10_ok : Nat.card {f : D 10 // ∀ g ∈ r10.1, gEl 10 g • f = f} = r10.2 :=
  card_fixed_dual (sy := [some [(0,1)], some [(8,9)], some [(0,1)], none, some [(0,1)], some [(8,9)], some [(0,1)]]) (piv := pivHigh) (by native_decide)

def r22 : Gens × ℕ := ([([(4,5)],false), ([(2,3)],false), ([(6,7),(8,9)],true), ([(6,8),(7,9)],true), ([(6,9),(7,8)],true)], 4528487456)
theorem r22_ok : Nat.card {f : D 10 // ∀ g ∈ r22.1, gEl 10 g • f = f} = r22.2 :=
  card_fixed_dual (sy := [some [(8,9)], some [(7,8)], some [(7,9)], some [(8,9)], some [(7,8)], some [(0,1)], some [(7,9)], some [(8,9)], some [(7,8)], some [(7,9)], some [(8,9)], some [(2,4),(3,5)], some [(0,1)], some [(6,8)], some [(8,9)], some [(7,8)], some [(7,9)], some [(8,9)], some [(0,1)], some [(7,9)], some [(8,9)], some [(7,8)], some [(7,9)], none, some [(7,9)], some [(7,8)], some [(8,9)], some [(7,9)], some [(0,1)], some [(8,9)], some [(7,9)], some [(7,8)], some [(8,9)], some [(6,8)], some [(0,1)], some [(3,5),(2,4)], some [(8,9)], some [(7,9)], some [(7,8)], some [(8,9)], some [(7,9)], some [(0,1)], some [(7,8)], some [(8,9)], some [(7,9)], some [(7,8)], some [(8,9)]]) (piv := pivHigh) (by native_decide)

def r40 : Gens × ℕ := ([([(6,8),(7,9)],true), ([(6,9),(7,8)],true), ([(4,5)],false), ([(0,1)],false), ([(2,3),(8,9)],true), ([(2,3),(6,7)],true)], 28058768)
theorem r40_ok : Nat.card {f : D 10 // ∀ g ∈ r40.1, gEl 10 g • f = f} = r40.2 :=
  card_fixed_dual (sy := [some [(8,9)], some [(2,3)], some [(6,7)], some [(0,5),(1,4)], some [(2,3)], some [(6,7)], some [(2,3)], none, some [(2,3)], some [(6,7)], some [(2,3)], some [(1,4),(0,5)], some [(6,7)], some [(2,3)], some [(8,9)]]) (piv := pivHigh) (by native_decide)

def r48 : Gens × ℕ := ([([(8,9)],false), ([(6,7)],false), ([(6,8),(7,9)],true), ([(6,9),(7,8)],true), ([(4,5)],true), ([(2,3)],true)], 415066096)
theorem r48_ok : Nat.card {f : D 10 // ∀ g ∈ r48.1, gEl 10 g • f = f} = r48.2 :=
  card_fixed_dual (sy := [some [(4,5)], some [(0,1)], some [(4,5)], some [(2,4),(3,5)], some [(0,1)], some [(2,3)], some [(0,1)], none, some [(0,1)], some [(2,3)], some [(0,1)], some [(3,5),(2,4)], some [(4,5)], some [(0,1)], some [(4,5)]]) (piv := pivHigh) (by native_decide)

def r49 : Gens × ℕ := ([([(2,3)],false), ([(0,1)],false), ([(0,2),(1,3),(8,9)],false), ([(0,3),(1,2),(8,9)],false), ([(4,5),(6,7)],false), ([(4,6),(5,7)],false), ([(4,7),(5,6)],false)], 285598652520)
theorem r49_ok : Nat.card {f : D 10 // ∀ g ∈ r49.1, gEl 10 g • f = f} = r49.2 :=
  card_fixed_dual (sy := [some [(8,9)], some [(6,7)], some [(8,9)], some [(4,7)], some [(5,7)], some [(8,9)], some [(5,7)], some [(6,7)], some [(5,6)], some [(8,9)], some [(5,6)], none, some [(5,6)], some [(8,9)], some [(5,6)], some [(6,7)], some [(5,7)], some [(8,9)], some [(5,7)], some [(4,7)], some [(8,9)], some [(6,7)], some [(8,9)]]) (piv := pivHigh) (by native_decide)

def r53 : Gens × ℕ := ([([(8,9)],false), ([(6,7)],false), ([(4,5),(6,8),(7,9)],false), ([(4,5),(6,9),(7,8)],false), ([(2,3)],true), ([(0,1)],true)], 73203312)
theorem r53_ok : Nat.card {f : D 10 // ∀ g ∈ r53.1, gEl 10 g • f = f} = r53.2 :=
  card_fixed_dual (sy := [some [(4,5)], some [(0,1)], some [(4,5)], some [(0,2),(1,3)], some [(0,1)], some [(4,5)], some [(0,1)], none, some [(0,1)], some [(4,5)], some [(0,1)], some [(1,3),(0,2)], some [(4,5)], some [(0,1)], some [(4,5)]]) (piv := pivHigh) (by native_decide)

def r82 : Gens × ℕ := ([([(4,5)],false), ([(2,3)],false), ([(0,1),(6,8),(7,9)],false), ([(0,1),(6,9),(7,8)],false), ([(2,4),(3,5),(8,9)],false), ([(2,4),(3,5),(6,7)],false), ([(2,5),(3,4),(8,9)],false), ([(2,5),(3,4),(6,7)],false)], 26131129748)
theorem r82_ok : Nat.card {f : D 10 // ∀ g ∈ r82.1, gEl 10 g • f = f} = r82.2 :=
  card_fixed_dual (sy := [some [(0,1)], some [(8,9)], some [(0,1)], none, some [(0,1)], some [(8,9)], some [(0,1)]]) (piv := pivHigh) (by native_decide)

def r90 : Gens × ℕ := ([([(4,5)],false), ([(2,3)],false), ([(0,1),(6,8),(7,9)],false), ([(0,1),(6,9),(7,8)],false), ([(2,4),(3,5),(6,8),(7,9),(8,9)],false), ([(2,4),(3,5),(6,9),(7,8),(8,9)],false), ([(2,5),(3,4),(6,8),(7,9),(8,9)],false), ([(2,5),(3,4),(6,9),(7,8),(8,9)],false)], 6482460664)
theorem r90_ok : Nat.card {f : D 10 // ∀ g ∈ r90.1, gEl 10 g • f = f} = r90.2 :=
  card_fixed_dual (sy := [some [(0,1)], some [(8,9)], some [(0,1)], none, some [(0,1)], some [(8,9)], some [(0,1)]]) (piv := pivHigh) (by native_decide)

def r93 : Gens × ℕ := ([([(6,8),(7,9)],true), ([(6,9),(7,8)],true), ([(4,5)],false), ([(2,3)],false), ([(0,1),(2,4),(3,5),(8,9)],true), ([(0,1),(2,4),(3,5),(6,7)],true), ([(0,1),(2,5),(3,4),(8,9)],true), ([(0,1),(2,5),(3,4),(6,7)],true)], 8442496)
theorem r93_ok : Nat.card {f : D 10 // ∀ g ∈ r93.1, gEl 10 g • f = f} = r93.2 :=
  card_fixed_dual (sy := [some [(0,1)], some [(8,9)], some [(0,1)], some [(2,5),(3,4)], some [(0,1)], some [(6,7)], some [(0,1)], none, some [(0,1)], some [(6,7)], some [(0,1)], some [(3,4),(2,5)], some [(0,1)], some [(8,9)], some [(0,1)]]) (piv := pivHigh) (by native_decide)

def r133 : Gens × ℕ := ([([(6,8),(7,9),(8,9)],false), ([(6,9),(7,8),(8,9)],false), ([(4,5)],true), ([(2,3)],true), ([(2,4),(3,5)],false), ([(2,5),(3,4)],false)], 2968504)
theorem r133_ok : Nat.card {f : D 10 // ∀ g ∈ r133.1, gEl 10 g • f = f} = r133.2 :=
  card_fixed_dual (sy := [some [(0,1)], some [(8,9)], some [(0,1)], some [(4,5)], some [(8,9)], some [(0,1)], some [(8,9)], none, some [(8,9)], some [(0,1)], some [(8,9)], some [(4,5)], some [(0,1)], some [(8,9)], some [(0,1)]]) (piv := pivHigh) (by native_decide)

def r146 : Gens × ℕ := ([([(6,8),(7,9)],true), ([(6,9),(7,8)],true), ([(2,4),(3,5)],false), ([(2,5),(3,4)],false), ([(4,5),(8,9)],false), ([(4,5),(6,7)],false), ([(2,3),(8,9)],false), ([(2,3),(6,7)],false)], 186942820)
theorem r146_ok : Nat.card {f : D 10 // ∀ g ∈ r146.1, gEl 10 g • f = f} = r146.2 :=
  card_fixed_dual (sy := [some [(0,1)], some [(4,5)], some [(0,1)], some [(6,8),(7,9)], some [(6,7)], some [(0,1)], some [(6,7)], none, some [(6,7)], some [(0,1)], some [(6,7)], some [(7,9),(6,8)], some [(0,1)], some [(4,5)], some [(0,1)]]) (piv := pivHigh) (by native_decide)

def r153 : Gens × ℕ := ([([(6,8),(7,9),(8,9)],false), ([(6,9),(7,8),(8,9)],false), ([(0,1),(8,9)],false), ([(0,1),(6,7)],false), ([(2,3),(4,5)],false), ([(2,4),(3,5)],false), ([(2,5),(3,4)],false)], 6593422392)
theorem r153_ok : Nat.card {f : D 10 // ∀ g ∈ r153.1, gEl 10 g • f = f} = r153.2 :=
  card_fixed_dual (sy := [some [(6,7)], some [(4,5)], some [(0,1)], some [(3,4)], some [(3,5)], some [(0,1)], some [(3,5)], some [(2,3)], some [(3,4)], some [(0,1)], some [(3,4)], none, some [(3,4)], some [(0,1)], some [(3,4)], some [(2,3)], some [(3,5)], some [(0,1)], some [(3,5)], some [(3,4)], some [(0,1)], some [(4,5)], some [(6,7)]]) (piv := pivHigh) (by native_decide)

def r166 : Gens × ℕ := ([([(2,4),(3,5)],false), ([(0,1),(2,3),(6,8),(7,9)],false), ([(0,1),(6,7)],true)], 1435852)
theorem r166_ok : Nat.card {f : D 10 // ∀ g ∈ r166.1, gEl 10 g • f = f} = r166.2 :=
  card_fixed_dual (sy := [none]) (piv := pivHigh) (by native_decide)

def r189 : Gens × ℕ := ([([(2,4),(3,5),(6,8),(7,9),(8,9)],true), ([(2,4),(3,5),(6,9),(7,8),(8,9)],true), ([(2,4),(3,5),(4,5),(6,8),(7,9)],true), ([(2,4),(3,5),(4,5),(6,9),(7,8)],true), ([(2,5),(3,4),(4,5),(6,8),(7,9)],true), ([(2,5),(3,4),(4,5),(6,9),(7,8)],true), ([(2,5),(3,4),(6,8),(7,9),(8,9)],true), ([(2,5),(3,4),(6,9),(7,8),(8,9)],true), ([(2,8),(3,9),(4,6),(5,7),(8,9)],true), ([(2,8),(3,9),(4,6),(5,7),(6,7)],true), ([(2,8),(3,9),(4,7),(5,6),(6,7)],true), ([(2,8),(3,9),(4,7),(5,6),(8,9)],true), ([(2,9),(3,8),(4,6),(5,7),(8,9)],true), ([(2,9),(3,8),(4,6),(5,7),(6,7)],true), ([(2,9),(3,8),(4,7),(5,6),(6,7)],true), ([(2,9),(3,8),(4,7),(5,6),(8,9)],true)], 8995464)
theorem r189_ok : Nat.card {f : D 10 // ∀ g ∈ r189.1, gEl 10 g • f = f} = r189.2 :=
  card_fixed_dual (sy := [some [(0,1)], some [(4,5)], some [(0,1)], some [(4,8),(5,9)], some [(4,5)], some [(0,1)], some [(4,5)], some [(2,9),(3,8),(4,7),(5,6)], some [(4,5)], some [(0,1)], some [(2,3)], some [(2,6),(3,7)], some [(6,7)], some [(0,1)], some [(6,7)], none, some [(6,7)], some [(0,1)], some [(6,7)], some [(3,7),(2,6)], some [(2,3)], some [(0,1)], some [(4,5)], some [(5,6),(4,7),(3,8),(2,9)], some [(4,5)], some [(0,1)], some [(4,5)], some [(5,9),(4,8)], some [(0,1)], some [(4,5)], some [(0,1)]]) (piv := pivHigh) (by native_decide)

def r193 : Gens × ℕ := ([([(2,6),(3,7),(4,8),(5,9)],false), ([(2,7),(3,6),(4,9),(5,8)],false), ([(2,8),(3,9),(4,6),(5,7)],false), ([(2,9),(3,8),(4,7),(5,6)],false), ([(4,5),(6,8),(7,9),(8,9)],false), ([(4,5),(6,9),(7,8),(8,9)],false), ([(2,3),(6,8),(7,9),(8,9)],false), ([(2,3),(6,9),(7,8),(8,9)],false), ([(2,4),(3,5),(4,5),(8,9)],false), ([(2,4),(3,5),(4,5),(6,7)],false), ([(2,5),(3,4),(4,5),(8,9)],false), ([(2,5),(3,4),(4,5),(6,7)],false)], 13081776)
theorem r193_ok : Nat.card {f : D 10 // ∀ g ∈ r193.1, gEl 10 g • f = f} = r193.2 :=
  card_fixed_dual (sy := [some [(0,1)], some [(4,5),(6,7)], some [(0,1)], none, some [(0,1)], some [(6,7),(4,5)], some [(0,1)]]) (piv := pivHigh) (by native_decide)

def r199 : Gens × ℕ := ([([(2,6),(3,7),(4,8),(5,9)],false), ([(2,3),(4,5)],false), ([(2,8),(3,9),(4,6),(5,7),(6,9),(7,8),(8,9)],true)], 69228)
theorem r199_ok : Nat.card {f : D 10 // ∀ g ∈ r199.1, gEl 10 g • f = f} = r199.2 :=
  card_fixed_dual (sy := [none]) (piv := pivHigh) (by native_decide)

def r209 : Gens × ℕ := ([([(0,1)],false), ([(2,4),(3,5),(4,5),(6,8),(7,9)],false), ([(2,4),(3,5),(6,7)],true)], 1170976)
theorem r209_ok : Nat.card {f : D 10 // ∀ g ∈ r209.1, gEl 10 g • f = f} = r209.2 :=
  card_fixed_dual (sy := [none]) (piv := pivHigh) (by native_decide)

def r220 : Gens × ℕ := ([([],true), ([(2,6),(3,7),(4,8),(5,9),(6,8),(7,9),(8,9)],false), ([(2,6),(3,7),(4,8),(5,9),(6,9),(7,8),(8,9)],false)], 11600)
theorem r220_ok : Nat.card {f : D 10 // ∀ g ∈ r220.1, gEl 10 g • f = f} = r220.2 :=
  card_fixed_dual (sy := [none]) (piv := pivHigh) (by native_decide)

def r257 : Gens × ℕ := ([([(2,4),(3,5),(4,5)],false), ([(6,8),(7,9)],true), ([(2,3),(6,8),(7,9),(8,9)],false)], 258456)
theorem r257_ok : Nat.card {f : D 10 // ∀ g ∈ r257.1, gEl 10 g • f = f} = r257.2 :=
  card_fixed_dual (sy := [none]) (piv := pivHigh) (by native_decide)

def r260 : Gens × ℕ := ([([(2,4),(3,5),(4,5)],false), ([(0,1),(2,3),(6,8),(7,9)],false), ([(6,8),(7,9),(8,9)],true)], 261572)
theorem r260_ok : Nat.card {f : D 10 // ∀ g ∈ r260.1, gEl 10 g • f = f} = r260.2 :=
  card_fixed_dual (sy := [none]) (piv := pivHigh) (by native_decide)

def r271 : Gens × ℕ := ([([(6,8),(7,9)],true), ([(6,9),(7,8)],true), ([(2,3),(8,9)],true), ([(2,3),(6,7)],true), ([(2,3),(4,5)],true), ([(0,1),(2,3)],true)], 14512232)
theorem r271_ok : Nat.card {f : D 10 // ∀ g ∈ r271.1, gEl 10 g • f = f} = r271.2 :=
  card_fixed_dual (sy := [some [(0,1)], some [(2,3)], some [(4,5)], some [(0,4),(1,5)], some [(2,3)], some [(0,1)], some [(2,3)], none, some [(2,3)], some [(0,1)], some [(2,3)], some [(1,5),(0,4)], some [(4,5)], some [(2,3)], some [(0,1)]]) (piv := pivHigh) (by native_decide)

def r279 : Gens × ℕ := ([([(0,1),(4,5)],false), ([(0,1),(2,3)],false), ([(6,8),(7,9)],true), ([(0,1),(6,8),(7,9),(8,9)],false)], 1639360)
theorem r279_ok : Nat.card {f : D 10 // ∀ g ∈ r279.1, gEl 10 g • f = f} = r279.2 :=
  card_fixed_dual (sy := [none]) (piv := pivHigh) (by native_decide)

def r298 : Gens × ℕ := ([([(0,1),(6,8),(7,9),(8,9)],false), ([(0,1),(6,9),(7,8),(8,9)],false), ([(0,1),(2,4),(3,5)],false), ([(0,1),(2,5),(3,4)],false), ([(4,5),(6,8),(7,9)],false), ([(4,5),(6,9),(7,8)],false), ([(2,3),(6,8),(7,9)],false), ([(2,3),(6,9),(7,8)],false)], 388200004)
theorem r298_ok : Nat.card {f : D 10 // ∀ g ∈ r298.1, gEl 10 g • f = f} = r298.2 :=
  card_fixed_dual (sy := [some [(0,1)], some [(2,3)], some [(0,1)], none, some [(0,1)], some [(2,3)], some [(0,1)]]) (piv := pivHigh) (by native_decide)

def r322 : Gens × ℕ := ([([(2,6),(3,7),(4,8),(5,9)],true), ([(2,8),(3,9),(4,6),(5,7),(6,9),(7,8),(8,9)],false), ([(2,6),(3,7),(4,8),(5,9),(6,7),(8,9)],false)], 13328)
theorem r322_ok : Nat.card {f : D 10 // ∀ g ∈ r322.1, gEl 10 g • f = f} = r322.2 :=
  card_fixed_dual (sy := [none]) (piv := pivHigh) (by native_decide)

def r339 : Gens × ℕ := ([([(2,4),(3,5),(4,5)],true), ([(2,3),(6,8),(7,9),(8,9)],false), ([(0,1),(2,4),(3,5),(6,8),(7,9)],false)], 76240)
theorem r339_ok : Nat.card {f : D 10 // ∀ g ∈ r339.1, gEl 10 g • f = f} = r339.2 :=
  card_fixed_dual (sy := [none]) (piv := pivHigh) (by native_decide)

def r365 : Gens × ℕ := ([([(2,3)],false), ([(2,6),(3,7),(4,8),(5,9)],false), ([(0,1),(2,8),(3,9),(4,6),(5,7)],false)], 52639244)
theorem r365_ok : Nat.card {f : D 10 // ∀ g ∈ r365.1, gEl 10 g • f = f} = r365.2 :=
  card_fixed_dual (sy := [some [(2,3),(4,5),(6,7),(8,9)], some [(0,1)], none, some [(0,1)], some [(8,9),(6,7),(4,5),(2,3)]]) (piv := pivHigh) (by native_decide)

def r371 : Gens × ℕ := ([([(2,3)],false), ([(2,6),(3,7),(4,8),(5,9),(6,8),(7,9)],false)], 28023444)
theorem r371_ok : Nat.card {f : D 10 // ∀ g ∈ r371.1, gEl 10 g • f = f} = r371.2 :=
  card_fixed_dual (sy := [some [(2,3),(4,5),(6,7),(8,9)], some [(0,1)], none, some [(0,1)], some [(8,9),(6,7),(4,5),(2,3)]]) (piv := pivHigh) (by native_decide)

def r386 : Gens × ℕ := ([([(2,4),(3,5)],false), ([(0,1)],false), ([(2,3),(6,7)],false), ([(2,3),(6,8),(7,9)],false)], 188791008)
theorem r386_ok : Nat.card {f : D 10 // ∀ g ∈ r386.1, gEl 10 g • f = f} = r386.2 :=
  card_fixed_dual (sy := [some [(2,3),(4,5),(6,7),(8,9)], none, some [(8,9),(6,7),(4,5),(2,3)]]) (piv := pivHigh) (by native_decide)

def r399 : Gens × ℕ := ([([(2,6),(3,7),(4,8),(5,9)],false), ([(0,1)],false), ([(2,7),(3,6),(4,8),(5,9)],false), ([(2,8),(3,9),(4,6),(5,7)],false), ([(2,3),(4,5)],false)], 6018020)
theorem r399_ok : Nat.card {f : D 10 // ∀ g ∈ r399.1, gEl 10 g • f = f} = r399.2 :=
  card_fixed_dual (sy := [some [(2,3),(4,5),(6,7),(8,9)], none, some [(8,9),(6,7),(4,5),(2,3)]]) (piv := pivHigh) (by native_decide)

def r401 : Gens × ℕ := ([([(2,6),(3,7),(4,8),(5,9)],false), ([(0,1)],false), ([(2,8),(3,9),(4,6),(5,7),(6,9),(7,8),(8,9)],false), ([(2,3),(4,5)],false)], 485344)
theorem r401_ok : Nat.card {f : D 10 // ∀ g ∈ r401.1, gEl 10 g • f = f} = r401.2 :=
  card_fixed_dual (sy := [some [(2,3),(4,5),(6,7),(8,9)], none, some [(8,9),(6,7),(4,5),(2,3)]]) (piv := pivHigh) (by native_decide)

def r463 : Gens × ℕ := ([([(2,3)],false), ([(2,6),(3,7),(4,8),(5,9),(6,8),(7,9)],false), ([(0,1),(2,4),(3,5)],false)], 162932)
theorem r463_ok : Nat.card {f : D 10 // ∀ g ∈ r463.1, gEl 10 g • f = f} = r463.2 :=
  card_fixed_dual (sy := [some [(2,3),(4,5),(6,7),(8,9)], some [(0,1)], none, some [(0,1)], some [(8,9),(6,7),(4,5),(2,3)]]) (piv := pivHigh) (by native_decide)

def r464 : Gens × ℕ := ([([(2,3)],false), ([(2,6),(3,7),(4,8),(5,9),(6,8),(7,9)],false), ([(2,4),(3,5)],true)], 3844)
theorem r464_ok : Nat.card {f : D 10 // ∀ g ∈ r464.1, gEl 10 g • f = f} = r464.2 :=
  card_fixed_dual (sy := [some [(2,3),(4,5),(6,7),(8,9)], some [(0,1)], none, some [(0,1)], some [(8,9),(6,7),(4,5),(2,3)]]) (piv := pivHigh) (by native_decide)

end Dedekind.M10mod32
