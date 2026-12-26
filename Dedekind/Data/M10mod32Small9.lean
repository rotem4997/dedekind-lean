import Dedekind.Dual

/-! Generated file. Certified fixed-point counts. -/

namespace Dedekind.M10mod32

def r12 : Gens × ℕ := ([([(8,9)],false), ([(6,7)],false), ([(6,8),(7,9)],false), ([(6,9),(7,8)],false), ([(2,3),(4,5)],true), ([(0,1),(2,3)],true)], 941404712)
theorem r12_ok : Nat.card {f : D 10 // ∀ g ∈ r12.1, gEl 10 g • f = f} = r12.2 :=
  card_fixed_dual (sy := [some [(0,1)], some [(2,3)], some [(4,5)], some [(0,4),(1,5)], some [(2,3)], some [(0,1)], some [(2,3)], none, some [(2,3)], some [(0,1)], some [(2,3)], some [(1,5),(0,4)], some [(4,5)], some [(2,3)], some [(0,1)]]) (piv := pivHigh) (by native_decide)

def r19 : Gens × ℕ := ([([(8,9)],true), ([(6,7)],true), ([(4,5)],false), ([(2,3)],false), ([(2,4),(3,5),(6,8),(7,9)],false), ([(2,4),(3,5),(6,9),(7,8)],false), ([(2,5),(3,4),(6,8),(7,9)],false), ([(2,5),(3,4),(6,9),(7,8)],false)], 58299932)
theorem r19_ok : Nat.card {f : D 10 // ∀ g ∈ r19.1, gEl 10 g • f = f} = r19.2 :=
  card_fixed_dual (sy := [some [(0,1)], some [(8,9)], some [(0,1)], some [(2,4),(3,5)], some [(6,7)], some [(0,1)], some [(6,7)], none, some [(6,7)], some [(0,1)], some [(6,7)], some [(3,5),(2,4)], some [(0,1)], some [(8,9)], some [(0,1)]]) (piv := pivHigh) (by native_decide)

def r56 : Gens × ℕ := ([([(8,9)],false), ([(6,7)],false), ([(4,5),(6,8),(7,9)],false), ([(4,5),(6,9),(7,8)],false), ([(2,3),(4,5)],true), ([(0,1),(4,5)],true)], 82740248)
theorem r56_ok : Nat.card {f : D 10 // ∀ g ∈ r56.1, gEl 10 g • f = f} = r56.2 :=
  card_fixed_dual (sy := [some [(4,5)], some [(0,1)], some [(4,5)], some [(0,2),(1,3)], some [(0,1)], some [(4,5)], some [(0,1)], none, some [(0,1)], some [(4,5)], some [(0,1)], some [(1,3),(0,2)], some [(4,5)], some [(0,1)], some [(4,5)]]) (piv := pivHigh) (by native_decide)

def r72 : Gens × ℕ := ([([(0,1)],false), ([(6,8),(7,9),(8,9)],false), ([(6,9),(7,8),(8,9)],false), ([(4,5)],true), ([(2,3)],true)], 5490288)
theorem r72_ok : Nat.card {f : D 10 // ∀ g ∈ r72.1, gEl 10 g • f = f} = r72.2 :=
  card_fixed_dual (sy := [some [(4,5)], some [(8,9)], some [(4,5)], some [(2,4),(3,5)], some [(8,9)], some [(2,3)], some [(8,9)], none, some [(8,9)], some [(2,3)], some [(8,9)], some [(3,5),(2,4)], some [(4,5)], some [(8,9)], some [(4,5)]]) (piv := pivHigh) (by native_decide)

def r79 : Gens × ℕ := ([([(6,8),(7,9)],false), ([(6,9),(7,8)],false), ([(4,5)],false), ([(2,3)],false), ([(0,1),(2,4),(3,5),(8,9)],false), ([(0,1),(2,4),(3,5),(6,7)],false), ([(0,1),(2,5),(3,4),(8,9)],false), ([(0,1),(2,5),(3,4),(6,7)],false)], 93747983764)
theorem r79_ok : Nat.card {f : D 10 // ∀ g ∈ r79.1, gEl 10 g • f = f} = r79.2 :=
  card_fixed_dual (sy := [some [(0,1)], some [(8,9)], some [(0,1)], none, some [(0,1)], some [(8,9)], some [(0,1)]]) (piv := pivHigh) (by native_decide)

def r110 : Gens × ℕ := ([([(0,1)],false), ([(2,4),(3,5)],false), ([(2,5),(3,4)],false), ([(4,5),(6,8),(7,9),(8,9)],false), ([(4,5),(6,9),(7,8),(8,9)],false), ([(2,3),(6,8),(7,9),(8,9)],false), ([(2,3),(6,9),(7,8),(8,9)],false)], 2340735480)
theorem r110_ok : Nat.card {f : D 10 // ∀ g ∈ r110.1, gEl 10 g • f = f} = r110.2 :=
  card_fixed_dual (sy := [some [(8,9)], some [(2,3)], some [(6,7)], none, some [(6,7)], some [(2,3)], some [(8,9)]]) (piv := pivHigh) (by native_decide)

def r111 : Gens × ℕ := ([([(0,1)],false), ([(2,6),(3,7),(4,8),(5,9),(6,7),(8,9)],false), ([(2,6),(3,7),(4,8),(5,9),(6,9),(7,8)],false), ([(2,7),(3,6),(4,9),(5,8),(6,7),(8,9)],false), ([(2,7),(3,6),(4,9),(5,8),(6,9),(7,8)],false), ([(2,8),(3,9),(4,6),(5,7),(6,9),(7,8)],false), ([(2,8),(3,9),(4,6),(5,7),(6,7),(8,9)],false), ([(2,9),(3,8),(4,7),(5,6),(6,9),(7,8)],false), ([(2,9),(3,8),(4,7),(5,6),(6,7),(8,9)],false)], 27763164)
theorem r111_ok : Nat.card {f : D 10 // ∀ g ∈ r111.1, gEl 10 g • f = f} = r111.2 :=
  card_fixed_dual (sy := [some [(2,3),(4,5)], some [(3,5),(6,8)], some [(6,7),(8,9)], none, some [(8,9),(6,7)], some [(6,8),(3,5)], some [(4,5),(2,3)]]) (piv := pivHigh) (by native_decide)

def r138 : Gens × ℕ := ([([(0,1),(6,7),(8,9)],false), ([(0,1),(6,9),(7,8)],false), ([(0,1),(2,3),(4,5)],false), ([(0,1),(2,5),(3,4)],false), ([(0,1),(2,6),(3,7),(4,8),(5,9)],false), ([(0,1),(2,7),(3,6),(4,9),(5,8)],false), ([(0,1),(2,8),(3,9),(4,6),(5,7)],false), ([(0,1),(2,9),(3,8),(4,7),(5,6)],false)], 11352084)
theorem r138_ok : Nat.card {f : D 10 // ∀ g ∈ r138.1, gEl 10 g • f = f} = r138.2 :=
  card_fixed_dual (sy := [some [(0,1)], some [(3,5),(7,9)], some [(0,1)], none, some [(0,1)], some [(7,9),(3,5)], some [(0,1)]]) (piv := pivHigh) (by native_decide)

def r139 : Gens × ℕ := ([([(2,4),(3,5)],false), ([(2,6),(3,7),(4,8),(5,9)],true), ([(2,5),(3,4)],false)], 45156268)
theorem r139_ok : Nat.card {f : D 10 // ∀ g ∈ r139.1, gEl 10 g • f = f} = r139.2 :=
  card_fixed_dual (sy := [none]) (piv := pivHigh) (by native_decide)

def r142 : Gens × ℕ := ([([(4,6),(5,7)],false), ([(4,7),(5,6)],false), ([(0,2),(1,3)],false), ([(0,3),(1,2)],false), ([(2,3),(6,7),(8,9)],false), ([(2,3),(4,5),(8,9)],false), ([(0,1),(6,7),(8,9)],false), ([(0,1),(4,5),(8,9)],false)], 4454036176)
theorem r142_ok : Nat.card {f : D 10 // ∀ g ∈ r142.1, gEl 10 g • f = f} = r142.2 :=
  card_fixed_dual (sy := [some [(8,9)], some [(0,1)], some [(8,9)], some [(0,7),(1,6),(2,4),(3,5)], some [(2,3)], some [(8,9)], some [(2,3)], none, some [(2,3)], some [(8,9)], some [(2,3)], some [(3,5),(2,4),(1,6),(0,7)], some [(8,9)], some [(0,1)], some [(8,9)]]) (piv := pivHigh) (by native_decide)

def r150 : Gens × ℕ := ([([(8,9)],true), ([(6,7)],true), ([(2,4),(3,5)],false), ([(2,5),(3,4)],false), ([(4,5),(6,8),(7,9)],false), ([(4,5),(6,9),(7,8)],false), ([(2,3),(6,8),(7,9)],false), ([(2,3),(6,9),(7,8)],false)], 9785292)
theorem r150_ok : Nat.card {f : D 10 // ∀ g ∈ r150.1, gEl 10 g • f = f} = r150.2 :=
  card_fixed_dual (sy := [some [(0,1)], some [(8,9)], some [(0,1)], some [(4,5)], some [(6,7)], some [(0,1)], some [(6,7)], none, some [(6,7)], some [(0,1)], some [(6,7)], some [(4,5)], some [(0,1)], some [(8,9)], some [(0,1)]]) (piv := pivHigh) (by native_decide)

def r154 : Gens × ℕ := ([([(2,4),(3,5)],false), ([(2,5),(3,4)],false), ([(6,8),(7,9),(8,9)],false), ([(6,7)],true)], 2629600)
theorem r154_ok : Nat.card {f : D 10 // ∀ g ∈ r154.1, gEl 10 g • f = f} = r154.2 :=
  card_fixed_dual (sy := [none]) (piv := pivHigh) (by native_decide)

def r164 : Gens × ℕ := ([([(2,4),(3,5)],false), ([(6,8),(7,9)],true), ([(0,1),(2,3),(6,8),(7,9),(8,9)],false)], 483592)
theorem r164_ok : Nat.card {f : D 10 // ∀ g ∈ r164.1, gEl 10 g • f = f} = r164.2 :=
  card_fixed_dual (sy := [none]) (piv := pivHigh) (by native_decide)

def r184 : Gens × ℕ := ([([(2,6),(3,7),(4,8),(5,9)],false), ([(2,7),(3,6),(4,8),(5,9)],false), ([(2,8),(3,9),(4,6),(5,7)],false), ([(2,3),(4,5)],true)], 197484)
theorem r184_ok : Nat.card {f : D 10 // ∀ g ∈ r184.1, gEl 10 g • f = f} = r184.2 :=
  card_fixed_dual (sy := [none]) (piv := pivHigh) (by native_decide)

def r204 : Gens × ℕ := ([([(0,1)],false), ([(4,5),(6,8),(7,9)],false), ([(2,3),(6,9),(7,8)],false), ([(2,4),(3,5),(6,7)],false), ([(2,5),(3,4),(8,9)],false), ([(2,6),(3,7),(4,8),(5,9),(6,8),(7,9),(8,9)],false), ([(2,7),(3,6),(4,9),(5,8),(6,8),(7,9),(8,9)],false), ([(2,8),(3,9),(4,7),(5,6),(6,9),(7,8),(8,9)],false), ([(2,9),(3,8),(4,6),(5,7),(6,9),(7,8),(8,9)],false)], 2552568)
theorem r204_ok : Nat.card {f : D 10 // ∀ g ∈ r204.1, gEl 10 g • f = f} = r204.2 :=
  card_fixed_dual (sy := [some [(2,3),(4,5)], none, some [(4,5),(2,3)]]) (piv := pivHigh) (by native_decide)

def r206 : Gens × ℕ := ([([(0,1)],false), ([(4,5),(6,8),(7,9)],false), ([(4,5),(6,9),(7,8)],false), ([(2,3),(6,8),(7,9)],false), ([(2,3),(6,9),(7,8)],false), ([(2,4),(3,5),(6,8),(7,9),(8,9)],false), ([(2,4),(3,5),(6,9),(7,8),(8,9)],false), ([(2,5),(3,4),(6,8),(7,9),(8,9)],false), ([(2,5),(3,4),(6,9),(7,8),(8,9)],false)], 1223585960)
theorem r206_ok : Nat.card {f : D 10 // ∀ g ∈ r206.1, gEl 10 g • f = f} = r206.2 :=
  card_fixed_dual (sy := [some [(8,9)], some [(4,5)], some [(6,7)], none, some [(6,7)], some [(4,5)], some [(8,9)]]) (piv := pivHigh) (by native_decide)

def r240 : Gens × ℕ := ([([(2,4),(3,5),(4,5)],false), ([(2,6),(3,7),(4,8),(5,9)],true)], 226972)
theorem r240_ok : Nat.card {f : D 10 // ∀ g ∈ r240.1, gEl 10 g • f = f} = r240.2 :=
  card_fixed_dual (sy := [none]) (piv := pivHigh) (by native_decide)

def r246 : Gens × ℕ := ([([(2,4),(3,5),(4,5)],false), ([(2,5),(3,4),(4,5)],false), ([(0,1),(8,9)],false), ([(0,1),(6,7)],false), ([(4,5),(6,8),(7,9)],false), ([(4,5),(6,9),(7,8)],false), ([(2,3),(6,8),(7,9)],false), ([(2,3),(6,9),(7,8)],false)], 660676360)
theorem r246_ok : Nat.card {f : D 10 // ∀ g ∈ r246.1, gEl 10 g • f = f} = r246.2 :=
  card_fixed_dual (sy := [some [(6,7)], some [(2,3)], some [(6,7)], none, some [(6,7)], some [(2,3)], some [(6,7)]]) (piv := pivHigh) (by native_decide)

def r254 : Gens × ℕ := ([([(2,4),(3,5),(4,5)],false), ([(2,5),(3,4),(4,5)],false), ([(0,1),(6,8),(7,9)],false), ([(0,1),(6,9),(7,8)],false), ([(4,5),(6,8),(7,9),(8,9)],false), ([(4,5),(6,9),(7,8),(8,9)],false), ([(2,3),(6,8),(7,9),(8,9)],false), ([(2,3),(6,9),(7,8),(8,9)],false)], 188791008)
theorem r254_ok : Nat.card {f : D 10 // ∀ g ∈ r254.1, gEl 10 g • f = f} = r254.2 :=
  card_fixed_dual (sy := [some [(0,1)], some [(2,3)], some [(0,1)], none, some [(0,1)], some [(2,3)], some [(0,1)]]) (piv := pivHigh) (by native_decide)

def r307 : Gens × ℕ := ([([(2,4),(3,5)],true), ([(2,3),(6,8),(7,9)],false), ([(0,1),(2,4),(3,5),(6,7)],false)], 494560)
theorem r307_ok : Nat.card {f : D 10 // ∀ g ∈ r307.1, gEl 10 g • f = f} = r307.2 :=
  card_fixed_dual (sy := [none]) (piv := pivHigh) (by native_decide)

def r327 : Gens × ℕ := ([([(2,6),(3,7),(4,8),(5,9)],true), ([(0,1),(2,7),(3,6),(4,8),(5,9),(6,8),(7,9)],false)], 33424)
theorem r327_ok : Nat.card {f : D 10 // ∀ g ∈ r327.1, gEl 10 g • f = f} = r327.2 :=
  card_fixed_dual (sy := [none]) (piv := pivHigh) (by native_decide)

def r331 : Gens × ℕ := ([([(4,6),(5,7),(6,7),(8,9)],false), ([(4,7),(5,6),(6,7),(8,9)],false), ([(0,2),(1,3),(2,3),(8,9)],false), ([(0,3),(1,2),(2,3),(8,9)],false), ([(2,3),(6,7)],false), ([(2,3),(4,5)],false), ([(0,1),(6,7)],false), ([(0,1),(4,5)],false)], 1749122480)
theorem r331_ok : Nat.card {f : D 10 // ∀ g ∈ r331.1, gEl 10 g • f = f} = r331.2 :=
  card_fixed_dual (sy := [some [(8,9)], some [(0,1)], some [(8,9)], some [(0,7),(1,6),(2,4),(3,5)], some [(2,3)], some [(8,9)], some [(2,3)], none, some [(2,3)], some [(8,9)], some [(2,3)], some [(3,5),(2,4),(1,6),(0,7)], some [(8,9)], some [(0,1)], some [(8,9)]]) (piv := pivHigh) (by native_decide)

def r335 : Gens × ℕ := ([([(0,2),(1,3),(2,3),(8,9)],false), ([(0,1),(4,5)],true), ([(0,2),(1,3),(4,6),(5,7)],true)], 42080)
theorem r335_ok : Nat.card {f : D 10 // ∀ g ∈ r335.1, gEl 10 g • f = f} = r335.2 :=
  card_fixed_dual (sy := [none]) (piv := pivHigh) (by native_decide)

def r342 : Gens × ℕ := ([([(2,6),(3,7),(4,8),(5,9),(6,8),(7,9)],true), ([(2,3),(6,7)],false)], 9748556)
theorem r342_ok : Nat.card {f : D 10 // ∀ g ∈ r342.1, gEl 10 g • f = f} = r342.2 :=
  card_fixed_dual (sy := [none]) (piv := pivHigh) (by native_decide)

def r345 : Gens × ℕ := ([([(6,7)],false), ([(6,8),(7,9)],false), ([(4,5)],false), ([],true), ([(2,3)],false)], 133846164)
theorem r345_ok : Nat.card {f : D 10 // ∀ g ∈ r345.1, gEl 10 g • f = f} = r345.2 :=
  card_fixed_dual (sy := [some [(2,3),(4,5),(6,7),(8,9)], some [(0,1)], some [(2,4),(3,5)], some [(0,1)], none, some [(0,1)], some [(3,5),(2,4)], some [(0,1)], some [(8,9),(6,7),(4,5),(2,3)]]) (piv := pivHigh) (by native_decide)

def r346 : Gens × ℕ := ([([(6,7)],false), ([(6,8),(7,9)],false), ([(4,5)],false), ([(0,1)],false), ([(2,3)],false)], 1968185215968)
theorem r346_ok : Nat.card {f : D 10 // ∀ g ∈ r346.1, gEl 10 g • f = f} = r346.2 :=
  card_fixed_dual (sy := [some [(0,1),(4,5)], some [(2,4),(3,5)], some [(0,2),(1,3)], some [(0,4),(1,5)], some [(2,4),(3,5)], some [(0,2),(1,3)], none, some [(1,3),(0,2)], some [(3,5),(2,4)], some [(1,5),(0,4)], some [(1,3),(0,2)], some [(3,5),(2,4)], some [(4,5),(0,1)]]) (piv := pivHigh) (by native_decide)

def r350 : Gens × ℕ := ([([(2,3)],false), ([(2,4),(3,5)],false), ([],true), ([(6,8),(7,9)],false), ([(6,9),(7,8)],false)], 2629600)
theorem r350_ok : Nat.card {f : D 10 // ∀ g ∈ r350.1, gEl 10 g • f = f} = r350.2 :=
  card_fixed_dual (sy := [some [(6,9),(7,8)], some [(0,1)], some [(8,9)], some [(0,1)], none, some [(0,1)], some [(8,9)], some [(0,1)], some [(7,8),(6,9)]]) (piv := pivHigh) (by native_decide)

def r405 : Gens × ℕ := ([([(2,6),(3,7),(4,8),(5,9)],false), ([],true), ([(2,8),(3,9),(4,6),(5,7),(8,9)],false)], 12272)
theorem r405_ok : Nat.card {f : D 10 // ∀ g ∈ r405.1, gEl 10 g • f = f} = r405.2 :=
  card_fixed_dual (sy := [some [(2,3),(4,5),(6,7),(8,9)], some [(0,1)], none, some [(0,1)], some [(8,9),(6,7),(4,5),(2,3)]]) (piv := pivHigh) (by native_decide)

def r409 : Gens × ℕ := ([([(2,6),(3,7),(4,8),(5,9)],false), ([(2,4),(3,5),(4,5)],false), ([(0,1),(2,7),(3,6),(4,8),(5,9)],false)], 88708)
theorem r409_ok : Nat.card {f : D 10 // ∀ g ∈ r409.1, gEl 10 g • f = f} = r409.2 :=
  card_fixed_dual (sy := [some [(2,3),(4,5),(6,7),(8,9)], some [(0,1)], none, some [(0,1)], some [(8,9),(6,7),(4,5),(2,3)]]) (piv := pivHigh) (by native_decide)

def r436 : Gens × ℕ := ([([(2,6),(3,7),(4,8),(5,9),(6,7)],false), ([(0,1),(2,4),(3,5)],false)], 283188)
theorem r436_ok : Nat.card {f : D 10 // ∀ g ∈ r436.1, gEl 10 g • f = f} = r436.2 :=
  card_fixed_dual (sy := [some [(2,3),(4,5),(6,7),(8,9)], some [(0,1)], none, some [(0,1)], some [(8,9),(6,7),(4,5),(2,3)]]) (piv := pivHigh) (by native_decide)

def r466 : Gens × ℕ := ([([(2,4),(3,5)],false), ([(2,6),(3,7),(4,8),(5,9)],false), ([],true), ([(2,7),(3,6),(4,8),(5,9)],false)], 2516)
theorem r466_ok : Nat.card {f : D 10 // ∀ g ∈ r466.1, gEl 10 g • f = f} = r466.2 :=
  card_fixed_dual (sy := [some [(6,7)], some [(0,1)], some [(2,3),(4,5),(8,9)], some [(0,1)], none, some [(0,1)], some [(8,9),(4,5),(2,3)], some [(0,1)], some [(6,7)]]) (piv := pivHigh) (by native_decide)

def r480 : Gens × ℕ := ([([(2,4),(3,5),(4,5)],false), ([(2,6),(3,7),(4,8),(5,9),(6,7)],false), ([(2,3)],true)], 1440)
theorem r480_ok : Nat.card {f : D 10 // ∀ g ∈ r480.1, gEl 10 g • f = f} = r480.2 :=
  card_fixed_dual (sy := [some [(2,3),(4,5),(6,7),(8,9)], some [(0,1)], none, some [(0,1)], some [(8,9),(6,7),(4,5),(2,3)]]) (piv := pivHigh) (by native_decide)

end Dedekind.M10mod32
