import Dedekind.Dual

/-! Generated file. Certified fixed-point counts. -/

namespace Dedekind.M10mod32

def r11 : Gens × ℕ := ([([(8,9)],false), ([(6,7)],false), ([(6,8),(7,9)],false), ([(6,9),(7,8)],false), ([(2,3),(4,5)],false), ([(0,1),(4,5)],false), ([(0,1),(2,3)],false)], 6386864841412)
theorem r11_ok : Nat.card {f : D 10 // ∀ g ∈ r11.1, gEl 10 g • f = f} = r11.2 :=
  card_fixed_dual (sy := [some [(0,1)], some [(2,4),(3,5)], some [(2,3)], some [(0,2),(1,3)], some [(0,1)], some [(0,4),(1,5)], some [(4,5)], some [(2,4),(3,5)], some [(2,3)], some [(0,2),(1,3)], some [(0,1)], none, some [(0,1)], some [(1,3),(0,2)], some [(2,3)], some [(3,5),(2,4)], some [(4,5)], some [(1,5),(0,4)], some [(0,1)], some [(1,3),(0,2)], some [(2,3)], some [(3,5),(2,4)], some [(0,1)]]) (piv := pivHigh) (by native_decide)

def r44 : Gens × ℕ := ([([],true), ([(4,5)],false), ([(2,3)],false), ([(2,4),(3,5),(6,8),(7,9),(8,9)],false), ([(2,4),(3,5),(6,9),(7,8),(8,9)],false), ([(2,5),(3,4),(6,8),(7,9),(8,9)],false), ([(2,5),(3,4),(6,9),(7,8),(8,9)],false)], 18083864)
theorem r44_ok : Nat.card {f : D 10 // ∀ g ∈ r44.1, gEl 10 g • f = f} = r44.2 :=
  card_fixed_dual (sy := [some [(0,1)], some [(8,9)], some [(0,1)], some [(2,5),(3,4)], some [(0,1)], some [(8,9)], some [(0,1)], none, some [(0,1)], some [(8,9)], some [(0,1)], some [(3,4),(2,5)], some [(0,1)], some [(8,9)], some [(0,1)]]) (piv := pivHigh) (by native_decide)

def r69 : Gens × ℕ := ([([(4,5)],true), ([(2,3)],true), ([(0,1),(6,7),(8,9)],false), ([(0,1),(6,8),(7,9)],false), ([(0,1),(6,9),(7,8)],false)], 96214408)
theorem r69_ok : Nat.card {f : D 10 // ∀ g ∈ r69.1, gEl 10 g • f = f} = r69.2 :=
  card_fixed_dual (sy := [some [(4,5)], some [(8,9)], some [(4,5)], some [(7,8)], some [(7,9)], some [(4,5)], some [(7,9)], some [(6,7)], some [(7,8)], some [(4,5)], some [(7,8)], some [(2,4),(3,5)], some [(7,9)], some [(2,3)], some [(8,9)], some [(2,3)], some [(7,8)], some [(7,9)], some [(2,3)], some [(7,9)], some [(8,9)], some [(7,8)], some [(2,3)], none, some [(2,3)], some [(7,8)], some [(8,9)], some [(7,9)], some [(2,3)], some [(7,9)], some [(7,8)], some [(2,3)], some [(8,9)], some [(2,3)], some [(7,9)], some [(3,5),(2,4)], some [(7,8)], some [(4,5)], some [(7,8)], some [(6,7)], some [(7,9)], some [(4,5)], some [(7,9)], some [(7,8)], some [(4,5)], some [(8,9)], some [(4,5)]]) (piv := pivHigh) (by native_decide)

def r116 : Gens × ℕ := ([([(2,4),(3,5)],false), ([],true), ([(2,5),(3,4)],false), ([(6,8),(7,9),(8,9)],false)], 2629600)
theorem r116_ok : Nat.card {f : D 10 // ∀ g ∈ r116.1, gEl 10 g • f = f} = r116.2 :=
  card_fixed_dual (sy := [none]) (piv := pivHigh) (by native_decide)

def r135 : Gens × ℕ := ([([(8,9)],true), ([(6,7)],true), ([(6,8),(7,9)],false), ([(6,9),(7,8)],false), ([(2,3),(4,5)],true), ([(0,1),(2,3)],true)], 6173932)
theorem r135_ok : Nat.card {f : D 10 // ∀ g ∈ r135.1, gEl 10 g • f = f} = r135.2 :=
  card_fixed_dual (sy := [some [(0,1)], some [(8,9)], some [(4,5)], some [(0,4),(1,5)], some [(8,9)], some [(0,1)], some [(8,9)], none, some [(8,9)], some [(0,1)], some [(8,9)], some [(1,5),(0,4)], some [(4,5)], some [(8,9)], some [(0,1)]]) (piv := pivHigh) (by native_decide)

def r143 : Gens × ℕ := ([([(6,8),(7,9)],false), ([(6,9),(7,8)],false), ([(2,4),(3,5)],false), ([(2,5),(3,4)],false), ([(4,5),(8,9)],true), ([(4,5),(6,7)],true), ([(2,3),(8,9)],true), ([(2,3),(6,7)],true)], 55892860)
theorem r143_ok : Nat.card {f : D 10 // ∀ g ∈ r143.1, gEl 10 g • f = f} = r143.2 :=
  card_fixed_dual (sy := [some [(0,1)], some [(8,9)], some [(0,1)], some [(4,5)], some [(8,9)], some [(0,1)], some [(8,9)], some [(2,8),(3,9),(4,7),(5,6)], some [(0,1)], some [(4,5)], some [(0,1)], some [(8,9)], some [(4,5)], some [(0,1)], some [(4,5)], none, some [(4,5)], some [(0,1)], some [(4,5)], some [(8,9)], some [(0,1)], some [(4,5)], some [(0,1)], some [(5,6),(4,7),(3,9),(2,8)], some [(8,9)], some [(0,1)], some [(8,9)], some [(4,5)], some [(0,1)], some [(8,9)], some [(0,1)]]) (piv := pivHigh) (by native_decide)

def r174 : Gens × ℕ := ([([],true), ([(4,5),(8,9)],false), ([(4,5),(6,7)],false), ([(2,3),(8,9)],false), ([(2,3),(6,7)],false), ([(2,4),(3,5),(6,8),(7,9)],false), ([(2,4),(3,5),(6,9),(7,8)],false), ([(2,5),(3,4),(6,8),(7,9)],false), ([(2,5),(3,4),(6,9),(7,8)],false)], 10424936)
theorem r174_ok : Nat.card {f : D 10 // ∀ g ∈ r174.1, gEl 10 g • f = f} = r174.2 :=
  card_fixed_dual (sy := [some [(0,1)], some [(4,5)], some [(0,1)], some [(2,5),(3,4)], some [(6,7)], some [(0,1)], some [(6,7)], some [(2,6),(3,7),(4,8),(5,9)], some [(2,3)], some [(0,1)], some [(2,3)], some [(2,4),(3,5)], some [(4,5)], some [(0,1)], some [(4,5)], none, some [(4,5)], some [(0,1)], some [(4,5)], some [(3,5),(2,4)], some [(2,3)], some [(0,1)], some [(2,3)], some [(5,9),(4,8),(3,7),(2,6)], some [(6,7)], some [(0,1)], some [(6,7)], some [(3,4),(2,5)], some [(0,1)], some [(4,5)], some [(0,1)]]) (piv := pivHigh) (by native_decide)

def r191 : Gens × ℕ := ([([(0,1),(6,7),(8,9)],false), ([(0,1),(2,3),(4,5)],false), ([(4,5),(6,9),(7,8)],false), ([(2,3),(6,8),(7,9)],false), ([(2,4),(3,5),(6,7)],false), ([(2,5),(3,4),(8,9)],false), ([(2,6),(3,7),(4,8),(5,9)],false), ([(2,7),(3,6),(4,9),(5,8)],false), ([(2,8),(3,9),(4,7),(5,6)],false), ([(2,9),(3,8),(4,6),(5,7)],false)], 1455768)
theorem r191_ok : Nat.card {f : D 10 // ∀ g ∈ r191.1, gEl 10 g • f = f} = r191.2 :=
  card_fixed_dual (sy := [some [(0,1)], none, some [(0,1)]]) (piv := pivHigh) (by native_decide)

def r192 : Gens × ℕ := ([([(2,6),(3,7),(4,8),(5,9)],false), ([(2,8),(3,9),(4,6),(5,7),(6,9),(7,8),(8,9)],false), ([(2,3),(4,5)],true)], 37004)
theorem r192_ok : Nat.card {f : D 10 // ∀ g ∈ r192.1, gEl 10 g • f = f} = r192.2 :=
  card_fixed_dual (sy := [none]) (piv := pivHigh) (by native_decide)

def r212 : Gens × ℕ := ([([],true), ([(2,4),(3,5),(4,5)],false), ([(6,8),(7,9),(8,9)],false)], 258456)
theorem r212_ok : Nat.card {f : D 10 // ∀ g ∈ r212.1, gEl 10 g • f = f} = r212.2 :=
  card_fixed_dual (sy := [none]) (piv := pivHigh) (by native_decide)

def r226 : Gens × ℕ := ([([],true), ([(2,4),(3,5),(4,5),(6,8),(7,9)],false), ([(0,1),(2,4),(3,5),(6,7)],false)], 89416)
theorem r226_ok : Nat.card {f : D 10 // ∀ g ∈ r226.1, gEl 10 g • f = f} = r226.2 :=
  card_fixed_dual (sy := [none]) (piv := pivHigh) (by native_decide)

def r232 : Gens × ℕ := ([([(2,3),(4,5)],true), ([(0,1)],true), ([(6,8),(7,9),(8,9)],false), ([(6,9),(7,8),(8,9)],false), ([(4,5),(8,9)],false), ([(4,5),(6,7)],false)], 5490288)
theorem r232_ok : Nat.card {f : D 10 // ∀ g ∈ r232.1, gEl 10 g • f = f} = r232.2 :=
  card_fixed_dual (sy := [some [(8,9)], some [(0,1)], some [(8,9)], none, some [(8,9)], some [(0,1)], some [(8,9)]]) (piv := pivHigh) (by native_decide)

def r249 : Gens × ℕ := ([([(2,4),(3,5),(4,5)],false), ([(2,3),(6,8),(7,9)],false), ([(2,3),(6,7)],true)], 2968504)
theorem r249_ok : Nat.card {f : D 10 // ∀ g ∈ r249.1, gEl 10 g • f = f} = r249.2 :=
  card_fixed_dual (sy := [none]) (piv := pivHigh) (by native_decide)

def r302 : Gens × ℕ := ([([(0,1),(2,4),(3,5)],false), ([(2,3),(6,8),(7,9),(8,9)],false), ([(2,4),(3,5),(6,7)],true)], 138768)
theorem r302_ok : Nat.card {f : D 10 // ∀ g ∈ r302.1, gEl 10 g • f = f} = r302.2 :=
  card_fixed_dual (sy := [none]) (piv := pivHigh) (by native_decide)

def r338 : Gens × ℕ := ([([(2,4),(3,5),(4,5)],true), ([(2,3),(6,8),(7,9)],false), ([(0,1),(6,7)],true)], 256760)
theorem r338_ok : Nat.card {f : D 10 // ∀ g ∈ r338.1, gEl 10 g • f = f} = r338.2 :=
  card_fixed_dual (sy := [none]) (piv := pivHigh) (by native_decide)

def r344 : Gens × ℕ := ([([(2,6),(3,7),(4,8),(5,9),(6,8),(7,9),(8,9)],true), ([(2,3),(6,7)],false)], 10303920)
theorem r344_ok : Nat.card {f : D 10 // ∀ g ∈ r344.1, gEl 10 g • f = f} = r344.2 :=
  card_fixed_dual (sy := [none]) (piv := pivHigh) (by native_decide)

def r382 : Gens × ℕ := ([([(2,4),(3,5)],false), ([(2,6),(3,7),(4,8),(5,9)],false), ([(2,7),(3,6),(4,8),(5,9)],false)], 13081776)
theorem r382_ok : Nat.card {f : D 10 // ∀ g ∈ r382.1, gEl 10 g • f = f} = r382.2 :=
  card_fixed_dual (sy := [some [(6,7)], some [(0,1)], some [(2,3),(4,5),(8,9)], some [(0,1)], none, some [(0,1)], some [(8,9),(4,5),(2,3)], some [(0,1)], some [(6,7)]]) (piv := pivHigh) (by native_decide)

def r398 : Gens × ℕ := ([([(2,6),(3,7),(4,8),(5,9)],false), ([(0,1)],false), ([(2,4),(3,5),(4,5)],false)], 88708)
theorem r398_ok : Nat.card {f : D 10 // ∀ g ∈ r398.1, gEl 10 g • f = f} = r398.2 :=
  card_fixed_dual (sy := [some [(2,5),(3,4),(4,5),(6,9),(7,8),(8,9)], none, some [(8,9),(7,8),(6,9),(4,5),(3,4),(2,5)]]) (piv := pivHigh) (by native_decide)

def r408 : Gens × ℕ := ([([(2,6),(3,7),(4,8),(5,9)],false), ([(2,4),(3,5),(4,5)],false), ([(2,7),(3,6),(4,8),(5,9)],false)], 3746844)
theorem r408_ok : Nat.card {f : D 10 // ∀ g ∈ r408.1, gEl 10 g • f = f} = r408.2 :=
  card_fixed_dual (sy := [some [(6,7)], some [(0,1)], some [(2,3),(4,5),(8,9)], some [(0,1)], none, some [(0,1)], some [(8,9),(4,5),(2,3)], some [(0,1)], some [(6,7)]]) (piv := pivHigh) (by native_decide)

def r423 : Gens × ℕ := ([([(8,9)],false), ([(0,2),(1,3),(2,3)],false), ([(0,1),(4,5)],false), ([(0,1),(4,6),(5,7)],false)], 188791008)
theorem r423_ok : Nat.card {f : D 10 // ∀ g ∈ r423.1, gEl 10 g • f = f} = r423.2 :=
  card_fixed_dual (sy := [some [(0,1),(2,3)], none, some [(2,3),(0,1)]]) (piv := pivHigh) (by native_decide)

def r425 : Gens × ℕ := ([([(0,1)],false), ([(2,6),(3,7),(4,8),(5,9),(6,8),(7,9),(8,9)],false), ([(2,8),(3,9),(4,6),(5,7),(6,9),(7,8),(8,9)],false)], 397972)
theorem r425_ok : Nat.card {f : D 10 // ∀ g ∈ r425.1, gEl 10 g • f = f} = r425.2 :=
  card_fixed_dual (sy := [some [(2,3),(4,5),(6,7),(8,9)], some [(6,8),(7,9)], none, some [(7,9),(6,8)], some [(8,9),(6,7),(4,5),(2,3)]]) (piv := pivHigh) (by native_decide)

def r435 : Gens × ℕ := ([([(2,4),(3,5),(4,5)],false), ([(2,6),(3,7),(4,8),(5,9),(6,7)],true)], 226972)
theorem r435_ok : Nat.card {f : D 10 // ∀ g ∈ r435.1, gEl 10 g • f = f} = r435.2 :=
  card_fixed_dual (sy := [some [(2,3),(4,5),(6,7),(8,9)], some [(0,1)], none, some [(0,1)], some [(8,9),(6,7),(4,5),(2,3)]]) (piv := pivHigh) (by native_decide)

def r447 : Gens × ℕ := ([([(2,6),(3,7),(4,8),(5,9),(6,8),(7,9)],false), ([(2,4),(3,5),(4,5)],true)], 7932)
theorem r447_ok : Nat.card {f : D 10 // ∀ g ∈ r447.1, gEl 10 g • f = f} = r447.2 :=
  card_fixed_dual (sy := [some [(2,3),(4,5),(6,7),(8,9)], some [(0,1)], none, some [(0,1)], some [(8,9),(6,7),(4,5),(2,3)]]) (piv := pivHigh) (by native_decide)

def r468 : Gens × ℕ := ([([(2,4),(3,5)],false), ([(2,6),(3,7),(4,8),(5,9)],false), ([(2,3)],true)], 2760)
theorem r468_ok : Nat.card {f : D 10 // ∀ g ∈ r468.1, gEl 10 g • f = f} = r468.2 :=
  card_fixed_dual (sy := [some [(2,3),(4,5),(6,7),(8,9)], some [(0,1)], none, some [(0,1)], some [(8,9),(6,7),(4,5),(2,3)]]) (piv := pivHigh) (by native_decide)

def r478 : Gens × ℕ := ([([],true), ([(2,4),(3,5),(4,5)],false), ([(2,6),(3,7),(4,8),(5,9),(6,7)],false)], 1440)
theorem r478_ok : Nat.card {f : D 10 // ∀ g ∈ r478.1, gEl 10 g • f = f} = r478.2 :=
  card_fixed_dual (sy := [some [(2,3),(4,5),(6,7),(8,9)], some [(0,1)], none, some [(0,1)], some [(8,9),(6,7),(4,5),(2,3)]]) (piv := pivHigh) (by native_decide)

end Dedekind.M10mod32
