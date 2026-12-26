import Dedekind.Dual

/-! Generated file. Certified fixed-point counts. -/

namespace Dedekind.M10mod32

def r0 : Gens × ℕ := ([([],true), ([(4,5)],false), ([(8,9)],false), ([(6,7)],false), ([(6,8),(7,9)],false), ([(6,9),(7,8)],false)], 74408728976)
theorem r0_ok : Nat.card {f : D 10 // ∀ g ∈ r0.1, gEl 10 g • f = f} = r0.2 :=
  card_fixed_dual (sy := [some [(2,3)], some [(1,2)], some [(1,3)], some [(2,3)], some [(1,2)], some [(0,1)], some [(0,3)], some [(2,3)], some [(0,2)], some [(0,3)], some [(2,3)], some [(1,2)], some [(0,3)], some [(1,3)], some [(0,1)], some [(0,3)], some [(1,3)], some [(2,3)], some [(0,2)], some [(1,2)], some [(0,1)], some [(0,2)], some [(1,2)], none, some [(1,2)], some [(0,2)], some [(0,1)], some [(1,2)], some [(0,2)], some [(2,3)], some [(1,3)], some [(0,3)], some [(0,1)], some [(1,3)], some [(0,3)], some [(1,2)], some [(2,3)], some [(0,3)], some [(0,2)], some [(2,3)], some [(0,3)], some [(0,1)], some [(1,2)], some [(2,3)], some [(1,3)], some [(1,2)], some [(2,3)]]) (piv := pivHigh) (by native_decide)

def r31 : Gens × ℕ := ([([(6,8),(7,9),(8,9)],false), ([(6,9),(7,8),(8,9)],false), ([(4,5)],false), ([(2,3)],false), ([(0,1)],false)], 1968185215968)
theorem r31_ok : Nat.card {f : D 10 // ∀ g ∈ r31.1, gEl 10 g • f = f} = r31.2 :=
  card_fixed_dual (sy := [some [(8,9)], some [(2,4),(3,5)], some [(8,9)], some [(0,3),(1,2)], some [(8,9)], some [(0,4),(1,5)], some [(8,9)], some [(2,4),(3,5)], some [(8,9)], some [(0,2),(1,3)], some [(8,9)], none, some [(8,9)], some [(1,3),(0,2)], some [(8,9)], some [(3,5),(2,4)], some [(8,9)], some [(1,5),(0,4)], some [(8,9)], some [(1,2),(0,3)], some [(8,9)], some [(3,5),(2,4)], some [(8,9)]]) (piv := pivHigh) (by native_decide)

def r38 : Gens × ℕ := ([([(8,9)],true), ([(6,7)],true), ([(6,8),(7,9)],true), ([(6,9),(7,8)],true), ([(4,5)],false), ([(2,3)],false)], 133846164)
theorem r38_ok : Nat.card {f : D 10 // ∀ g ∈ r38.1, gEl 10 g • f = f} = r38.2 :=
  card_fixed_dual (sy := [some [(8,9)], some [(0,1)], some [(8,9)], some [(2,4),(3,5)], some [(0,1)], some [(8,9)], some [(0,1)], none, some [(0,1)], some [(8,9)], some [(0,1)], some [(3,5),(2,4)], some [(8,9)], some [(0,1)], some [(8,9)]]) (piv := pivHigh) (by native_decide)

def r54 : Gens × ℕ := ([([(2,3),(4,5)],true), ([(0,1)],true), ([(8,9)],false), ([(6,7)],false), ([(4,5),(6,8),(7,9)],false), ([(4,5),(6,9),(7,8)],false)], 30952580)
theorem r54_ok : Nat.card {f : D 10 // ∀ g ∈ r54.1, gEl 10 g • f = f} = r54.2 :=
  card_fixed_dual (sy := [some [(4,5)], some [(0,1)], some [(4,5)], none, some [(4,5)], some [(0,1)], some [(4,5)]]) (piv := pivHigh) (by native_decide)

def r65 : Gens × ℕ := ([([(4,5)],false), ([(2,3)],false), ([(0,1),(8,9)],true), ([(0,1),(6,7)],true), ([(2,4),(3,5),(6,8),(7,9),(8,9)],true), ([(2,4),(3,5),(6,9),(7,8),(8,9)],true), ([(2,5),(3,4),(6,8),(7,9),(8,9)],true), ([(2,5),(3,4),(6,9),(7,8),(8,9)],true)], 15714044)
theorem r65_ok : Nat.card {f : D 10 // ∀ g ∈ r65.1, gEl 10 g • f = f} = r65.2 :=
  card_fixed_dual (sy := [some [(0,1)], some [(8,9)], some [(0,1)], some [(6,8),(7,9)], some [(6,7)], some [(0,1)], some [(6,7)], none, some [(6,7)], some [(0,1)], some [(6,7)], some [(7,9),(6,8)], some [(0,1)], some [(8,9)], some [(0,1)]]) (piv := pivHigh) (by native_decide)

def r81 : Gens × ℕ := ([([(6,8),(7,9),(8,9)],false), ([(6,9),(7,8),(8,9)],false), ([(4,5)],false), ([(2,3)],false), ([(2,4),(3,5),(8,9)],false), ([(2,4),(3,5),(6,7)],false), ([(2,5),(3,4),(8,9)],false), ([(2,5),(3,4),(6,7)],false)], 102021748324)
theorem r81_ok : Nat.card {f : D 10 // ∀ g ∈ r81.1, gEl 10 g • f = f} = r81.2 :=
  card_fixed_dual (sy := [some [(0,1)], some [(8,9)], some [(0,1)], none, some [(0,1)], some [(8,9)], some [(0,1)]]) (piv := pivHigh) (by native_decide)

def r95 : Gens × ℕ := ([([(4,5)],false), ([(2,3)],false), ([(0,1),(6,8),(7,9),(8,9)],false), ([(0,1),(6,9),(7,8),(8,9)],false), ([(2,4),(3,5),(6,8),(7,9)],true), ([(2,4),(3,5),(6,9),(7,8)],true), ([(2,5),(3,4),(6,8),(7,9)],true), ([(2,5),(3,4),(6,9),(7,8)],true)], 19726464)
theorem r95_ok : Nat.card {f : D 10 // ∀ g ∈ r95.1, gEl 10 g • f = f} = r95.2 :=
  card_fixed_dual (sy := [some [(0,1)], some [(8,9)], some [(0,1)], some [(2,4),(3,5)], some [(8,9)], some [(0,1)], some [(8,9)], none, some [(8,9)], some [(0,1)], some [(8,9)], some [(3,5),(2,4)], some [(0,1)], some [(8,9)], some [(0,1)]]) (piv := pivHigh) (by native_decide)

def r103 : Gens × ℕ := ([([(2,4),(3,5)],false), ([(2,6),(3,7),(4,8),(5,9)],false), ([],true), ([(2,9),(3,8),(4,7),(5,6)],false)], 175384)
theorem r103_ok : Nat.card {f : D 10 // ∀ g ∈ r103.1, gEl 10 g • f = f} = r103.2 :=
  card_fixed_dual (sy := [none]) (piv := pivHigh) (by native_decide)

def r129 : Gens × ℕ := ([([(2,4),(3,5)],false), ([(2,5),(3,4)],false), ([(0,1),(6,8),(7,9),(8,9)],false), ([(0,1),(6,9),(7,8),(8,9)],false), ([(0,1),(4,5)],false), ([(0,1),(2,3)],false)], 548297340)
theorem r129_ok : Nat.card {f : D 10 // ∀ g ∈ r129.1, gEl 10 g • f = f} = r129.2 :=
  card_fixed_dual (sy := [some [(4,5)], some [(8,9)], some [(0,1)], none, some [(0,1)], some [(8,9)], some [(4,5)]]) (piv := pivHigh) (by native_decide)

def r137 : Gens × ℕ := ([([(0,1),(2,6),(3,7),(4,8),(5,9)],false), ([(0,1),(2,7),(3,6),(4,9),(5,8)],false), ([(0,1),(2,8),(3,9),(4,6),(5,7)],false), ([(0,1),(2,9),(3,8),(4,7),(5,6)],false), ([(6,7),(8,9)],false), ([(6,8),(7,9)],false), ([(6,9),(7,8)],false), ([(2,3),(4,5)],false), ([(2,4),(3,5)],false), ([(2,5),(3,4)],false)], 250842620)
theorem r137_ok : Nat.card {f : D 10 // ∀ g ∈ r137.1, gEl 10 g • f = f} = r137.2 :=
  card_fixed_dual (sy := [some [(0,1)], some [(2,3),(6,7)], some [(0,1)], some [(3,4),(7,8)], some [(0,1)], some [(3,5),(7,9)], some [(0,1)], some [(4,5),(8,9)], some [(0,1)], some [(3,4),(7,8)], some [(0,1)], none, some [(0,1)], some [(7,8),(3,4)], some [(0,1)], some [(8,9),(4,5)], some [(0,1)], some [(7,9),(3,5)], some [(0,1)], some [(7,8),(3,4)], some [(0,1)], some [(6,7),(2,3)], some [(0,1)]]) (piv := pivHigh) (by native_decide)

def r162 : Gens × ℕ := ([([(2,4),(3,5)],false), ([(6,8),(7,9)],true), ([(2,3),(6,8),(7,9),(8,9)],false)], 1348232)
theorem r162_ok : Nat.card {f : D 10 // ∀ g ∈ r162.1, gEl 10 g • f = f} = r162.2 :=
  card_fixed_dual (sy := [none]) (piv := pivHigh) (by native_decide)

def r169 : Gens × ℕ := ([([(6,8),(7,9),(8,9)],false), ([(6,9),(7,8),(8,9)],false), ([(0,1),(8,9)],false), ([(0,1),(6,7)],false), ([(0,1),(2,3),(4,5)],false), ([(0,1),(2,5),(3,4)],false)], 6593422392)
theorem r169_ok : Nat.card {f : D 10 // ∀ g ∈ r169.1, gEl 10 g • f = f} = r169.2 :=
  card_fixed_dual (sy := [some [(6,7)], some [(3,5)], some [(0,1)], none, some [(0,1)], some [(3,5)], some [(6,7)]]) (piv := pivHigh) (by native_decide)

def r208 : Gens × ℕ := ([([(0,1)],false), ([(4,5),(6,8),(7,9),(8,9)],true), ([(4,5),(6,9),(7,8),(8,9)],true), ([(2,3),(6,8),(7,9),(8,9)],true), ([(2,3),(6,9),(7,8),(8,9)],true), ([(2,4),(3,5),(4,5),(8,9)],true), ([(2,4),(3,5),(4,5),(6,7)],true), ([(2,5),(3,4),(4,5),(8,9)],true), ([(2,5),(3,4),(4,5),(6,7)],true)], 4228272)
theorem r208_ok : Nat.card {f : D 10 // ∀ g ∈ r208.1, gEl 10 g • f = f} = r208.2 :=
  card_fixed_dual (sy := [some [(8,9)], some [(4,5)], some [(8,9)], some [(6,8),(7,9)], some [(4,5)], some [(6,7)], some [(4,5)], some [(2,8),(3,9),(4,7),(5,6)], some [(4,5)], some [(8,9)], some [(2,3)], some [(2,4),(3,5)], some [(8,9)], some [(4,5)], some [(8,9)], none, some [(8,9)], some [(4,5)], some [(8,9)], some [(3,5),(2,4)], some [(2,3)], some [(8,9)], some [(4,5)], some [(5,6),(4,7),(3,9),(2,8)], some [(4,5)], some [(6,7)], some [(4,5)], some [(7,9),(6,8)], some [(8,9)], some [(4,5)], some [(8,9)]]) (piv := pivHigh) (by native_decide)

def r218 : Gens × ℕ := ([([],true), ([(4,5),(8,9)],false), ([(4,5),(6,7)],false), ([(2,3),(6,8),(7,9)],false), ([(2,3),(6,9),(7,8)],false), ([(0,1),(6,8),(7,9)],false), ([(0,1),(6,9),(7,8)],false)], 6328192)
theorem r218_ok : Nat.card {f : D 10 // ∀ g ∈ r218.1, gEl 10 g • f = f} = r218.2 :=
  card_fixed_dual (sy := [some [(8,9)], some [(0,1)], some [(6,7)], some [(0,2),(1,3)], some [(0,1)], some [(4,5)], some [(0,1)], none, some [(0,1)], some [(4,5)], some [(0,1)], some [(1,3),(0,2)], some [(6,7)], some [(0,1)], some [(8,9)]]) (piv := pivHigh) (by native_decide)

def r219 : Gens × ℕ := ([([],true), ([(4,5),(8,9)],false), ([(4,5),(6,7)],false), ([(2,3),(6,8),(7,9),(8,9)],false), ([(2,3),(6,9),(7,8),(8,9)],false), ([(0,1),(6,8),(7,9),(8,9)],false), ([(0,1),(6,9),(7,8),(8,9)],false)], 3036640)
theorem r219_ok : Nat.card {f : D 10 // ∀ g ∈ r219.1, gEl 10 g • f = f} = r219.2 :=
  card_fixed_dual (sy := [some [(8,9)], some [(0,1)], some [(6,7)], some [(0,2),(1,3)], some [(0,1)], some [(4,5)], some [(0,1)], none, some [(0,1)], some [(4,5)], some [(0,1)], some [(1,3),(0,2)], some [(6,7)], some [(0,1)], some [(8,9)]]) (piv := pivHigh) (by native_decide)

def r224 : Gens × ℕ := ([([],true), ([(2,4),(3,5),(6,8),(7,9)],false), ([(2,4),(3,5),(4,5),(6,7)],false)], 427740)
theorem r224_ok : Nat.card {f : D 10 // ∀ g ∈ r224.1, gEl 10 g • f = f} = r224.2 :=
  card_fixed_dual (sy := [none]) (piv := pivHigh) (by native_decide)

def r227 : Gens × ℕ := ([([],true), ([(2,3),(4,5)],false), ([(0,1),(2,3),(6,8),(7,9)],false), ([(0,1),(2,4),(3,5),(6,7)],false)], 161440)
theorem r227_ok : Nat.card {f : D 10 // ∀ g ∈ r227.1, gEl 10 g • f = f} = r227.2 :=
  card_fixed_dual (sy := [none]) (piv := pivHigh) (by native_decide)

def r238 : Gens × ℕ := ([([(2,4),(3,5),(4,5)],false), ([(2,3)],true), ([(2,3),(6,8),(7,9),(8,9)],false)], 258456)
theorem r238_ok : Nat.card {f : D 10 // ∀ g ∈ r238.1, gEl 10 g • f = f} = r238.2 :=
  card_fixed_dual (sy := [none]) (piv := pivHigh) (by native_decide)

def r259 : Gens × ℕ := ([([(2,4),(3,5),(4,5)],false), ([(6,8),(7,9)],true), ([(0,1),(2,3),(6,8),(7,9),(8,9)],false)], 77840)
theorem r259_ok : Nat.card {f : D 10 // ∀ g ∈ r259.1, gEl 10 g • f = f} = r259.2 :=
  card_fixed_dual (sy := [none]) (piv := pivHigh) (by native_decide)

def r285 : Gens × ℕ := ([([(2,3)],true), ([(2,4),(3,5),(6,7)],false), ([(2,4),(3,5),(4,5),(6,8),(7,9)],false)], 854612)
theorem r285_ok : Nat.card {f : D 10 // ∀ g ∈ r285.1, gEl 10 g • f = f} = r285.2 :=
  card_fixed_dual (sy := [none]) (piv := pivHigh) (by native_decide)

def r316 : Gens × ℕ := ([([(0,1),(2,6),(3,7),(4,8),(5,9)],false), ([(0,1),(2,7),(3,6),(4,9),(5,8)],false), ([(0,1),(2,8),(3,9),(4,7),(5,6)],false), ([(0,1),(2,9),(3,8),(4,6),(5,7)],false), ([(4,5),(6,8),(7,9)],false), ([(4,5),(6,9),(7,8)],false), ([(2,3),(6,8),(7,9)],false), ([(2,3),(6,9),(7,8)],false), ([(2,4),(3,5),(8,9)],false), ([(2,4),(3,5),(6,7)],false), ([(2,5),(3,4),(8,9)],false), ([(2,5),(3,4),(6,7)],false)], 12063992)
theorem r316_ok : Nat.card {f : D 10 // ∀ g ∈ r316.1, gEl 10 g • f = f} = r316.2 :=
  card_fixed_dual (sy := [some [(0,1)], some [(2,3),(6,7)], some [(0,1)], none, some [(0,1)], some [(6,7),(2,3)], some [(0,1)]]) (piv := pivHigh) (by native_decide)

def r318 : Gens × ℕ := ([([(0,1),(2,6),(3,7),(4,8),(5,9)],false), ([(0,1),(2,7),(3,6),(4,9),(5,8)],false), ([(0,1),(2,8),(3,9),(4,6),(5,7)],false), ([(0,1),(2,9),(3,8),(4,7),(5,6)],false), ([(4,5),(6,8),(7,9),(8,9)],false), ([(4,5),(6,9),(7,8),(8,9)],false), ([(2,3),(6,8),(7,9),(8,9)],false), ([(2,3),(6,9),(7,8),(8,9)],false), ([(2,4),(3,5),(4,5),(8,9)],false), ([(2,4),(3,5),(4,5),(6,7)],false), ([(2,5),(3,4),(4,5),(8,9)],false), ([(2,5),(3,4),(4,5),(6,7)],false)], 2546708)
theorem r318_ok : Nat.card {f : D 10 // ∀ g ∈ r318.1, gEl 10 g • f = f} = r318.2 :=
  card_fixed_dual (sy := [some [(0,1)], some [(4,5),(6,7)], some [(0,1)], none, some [(0,1)], some [(6,7),(4,5)], some [(0,1)]]) (piv := pivHigh) (by native_decide)

def r324 : Gens × ℕ := ([([(2,6),(3,7),(4,8),(5,9)],true), ([(2,3),(4,5)],false), ([(2,3),(6,8),(7,9)],false)], 2749004)
theorem r324_ok : Nat.card {f : D 10 // ∀ g ∈ r324.1, gEl 10 g • f = f} = r324.2 :=
  card_fixed_dual (sy := [none]) (piv := pivHigh) (by native_decide)

def r332 : Gens × ℕ := ([([(4,6),(5,7),(6,7),(8,9)],false), ([(4,7),(5,6),(6,7),(8,9)],false), ([(0,2),(1,3),(2,3),(8,9)],false), ([(0,3),(1,2),(2,3),(8,9)],false), ([(2,3),(6,7),(8,9)],false), ([(2,3),(4,5),(8,9)],false), ([(0,1),(6,7),(8,9)],false), ([(0,1),(4,5),(8,9)],false)], 797973032)
theorem r332_ok : Nat.card {f : D 10 // ∀ g ∈ r332.1, gEl 10 g • f = f} = r332.2 :=
  card_fixed_dual (sy := [some [(8,9)], some [(0,1)], some [(8,9)], some [(0,4),(1,5),(2,7),(3,6)], some [(2,3)], some [(8,9)], some [(2,3)], none, some [(2,3)], some [(8,9)], some [(2,3)], some [(3,6),(2,7),(1,5),(0,4)], some [(8,9)], some [(0,1)], some [(8,9)]]) (piv := pivHigh) (by native_decide)

def r364 : Gens × ℕ := ([([(2,3)],false), ([(2,6),(3,7),(4,8),(5,9)],false), ([(2,8),(3,9),(4,6),(5,7)],false)], 309578588)
theorem r364_ok : Nat.card {f : D 10 // ∀ g ∈ r364.1, gEl 10 g • f = f} = r364.2 :=
  card_fixed_dual (sy := [some [(2,3),(4,5),(6,7),(8,9)], some [(0,1)], some [(6,8),(7,9)], some [(0,1)], none, some [(0,1)], some [(7,9),(6,8)], some [(0,1)], some [(8,9),(6,7),(4,5),(2,3)]]) (piv := pivHigh) (by native_decide)

def r367 : Gens × ℕ := ([([(2,3)],false), ([(0,1)],false), ([(6,8),(7,9)],false), ([(2,4),(3,5),(6,7)],false)], 1223585960)
theorem r367_ok : Nat.card {f : D 10 // ∀ g ∈ r367.1, gEl 10 g • f = f} = r367.2 :=
  card_fixed_dual (sy := [some [(2,3),(4,5),(6,7),(8,9)], none, some [(8,9),(6,7),(4,5),(2,3)]]) (piv := pivHigh) (by native_decide)

def r377 : Gens × ℕ := ([([(2,3)],false), ([(2,4),(3,5)],true), ([(2,4),(3,5),(6,7)],false), ([(2,4),(3,5),(6,8),(7,9)],false)], 258456)
theorem r377_ok : Nat.card {f : D 10 // ∀ g ∈ r377.1, gEl 10 g • f = f} = r377.2 :=
  card_fixed_dual (sy := [some [(2,3),(4,5),(6,7),(8,9)], some [(0,1)], none, some [(0,1)], some [(8,9),(6,7),(4,5),(2,3)]]) (piv := pivHigh) (by native_decide)

def r404 : Gens × ℕ := ([([(0,4),(1,5),(2,6),(3,7)],false), ([],true), ([(0,5),(1,4),(2,6),(3,7)],false), ([(0,6),(1,7),(2,4),(3,5)],false), ([(0,1),(2,3)],false)], 22052)
theorem r404_ok : Nat.card {f : D 10 // ∀ g ∈ r404.1, gEl 10 g • f = f} = r404.2 :=
  card_fixed_dual (sy := [some [(8,9)], none, some [(8,9)]]) (piv := pivHigh) (by native_decide)

def r421 : Gens × ℕ := ([([(2,6),(3,7),(4,8),(5,9)],false), ([(2,4),(3,5),(4,5)],true), ([(2,7),(3,6),(4,8),(5,9)],false)], 27528)
theorem r421_ok : Nat.card {f : D 10 // ∀ g ∈ r421.1, gEl 10 g • f = f} = r421.2 :=
  card_fixed_dual (sy := [some [(6,7)], some [(0,1)], some [(2,3),(4,5),(8,9)], some [(0,1)], none, some [(0,1)], some [(8,9),(4,5),(2,3)], some [(0,1)], some [(6,7)]]) (piv := pivHigh) (by native_decide)

def r422 : Gens × ℕ := ([([(2,6),(3,7),(4,8),(5,9)],false), ([(2,4),(3,5),(4,5)],true), ([(2,8),(3,9),(4,6),(5,7),(6,9),(7,8),(8,9)],false)], 4300)
theorem r422_ok : Nat.card {f : D 10 // ∀ g ∈ r422.1, gEl 10 g • f = f} = r422.2 :=
  card_fixed_dual (sy := [some [(2,3),(4,5),(6,7),(8,9)], some [(0,1)], none, some [(0,1)], some [(8,9),(6,7),(4,5),(2,3)]]) (piv := pivHigh) (by native_decide)

def r430 : Gens × ℕ := ([([(0,2),(1,3),(2,3)],false), ([(0,1),(8,9)],false), ([(0,1),(4,5)],false), ([(0,1),(4,6),(5,7)],false)], 188791008)
theorem r430_ok : Nat.card {f : D 10 // ∀ g ∈ r430.1, gEl 10 g • f = f} = r430.2 :=
  card_fixed_dual (sy := [some [(0,1),(2,3)], some [(8,9)], none, some [(8,9)], some [(2,3),(0,1)]]) (piv := pivHigh) (by native_decide)

end Dedekind.M10mod32
