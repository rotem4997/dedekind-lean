import Dedekind.Link

/-! Generated file. Certified fixed-point counts. -/

namespace Dedekind.M10mod16

def r3 : Gens × ℕ := ([([(2,3)],false), ([(2,4),(3,5)],false), ([(0,1)],false), ([(6,8),(7,9),(8,9)],false)], 188791008)
theorem r3_ok : Nat.card {f : D 10 // ∀ g ∈ r3.1, gEl 10 g • f = f} = r3.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r9 : Gens × ℕ := ([([(6,7)],false), ([(6,8),(7,9)],false), ([(4,5)],true), ([(0,1)],false), ([(2,3),(4,5)],false)], 5490288)
theorem r9_ok : Nat.card {f : D 10 // ∀ g ∈ r9.1, gEl 10 g • f = f} = r9.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r18 : Gens × ℕ := ([([(2,3)],false), ([(2,4),(3,5)],false), ([(6,8),(7,9)],true), ([(0,1),(6,8),(7,9),(8,9)],false)], 77840)
theorem r18_ok : Nat.card {f : D 10 // ∀ g ∈ r18.1, gEl 10 g • f = f} = r18.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r24 : Gens × ℕ := ([([(2,3)],false), ([(0,1)],false), ([(6,7)],false), ([(2,4),(3,5),(6,8),(7,9)],false)], 20776967112)
theorem r24_ok : Nat.card {f : D 10 // ∀ g ∈ r24.1, gEl 10 g • f = f} = r24.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r27 : Gens × ℕ := ([([(2,3)],false), ([],true), ([(6,7)],false), ([(2,4),(3,5),(6,8),(7,9)],false)], 5926252)
theorem r27_ok : Nat.card {f : D 10 // ∀ g ∈ r27.1, gEl 10 g • f = f} = r27.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r28 : Gens × ℕ := ([([(2,3)],false), ([],true), ([(6,8),(7,9)],false), ([(2,4),(3,5),(6,7)],false)], 905692)
theorem r28_ok : Nat.card {f : D 10 // ∀ g ∈ r28.1, gEl 10 g • f = f} = r28.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r32 : Gens × ℕ := ([([(2,3)],false), ([(0,1),(2,4),(3,5)],false), ([(6,8),(7,9)],false), ([(2,4),(3,5),(6,7)],false)], 388200004)
theorem r32_ok : Nat.card {f : D 10 // ∀ g ∈ r32.1, gEl 10 g • f = f} = r32.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r44 : Gens × ℕ := ([([(2,4),(3,5)],false), ([(2,6),(3,7),(4,8),(5,9)],false), ([(0,1),(2,7),(3,6),(4,8),(5,9)],false)], 702524)
theorem r44_ok : Nat.card {f : D 10 // ∀ g ∈ r44.1, gEl 10 g • f = f} = r44.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r47 : Gens × ℕ := ([([(2,4),(3,5)],false), ([(0,1)],false), ([(2,3),(6,7)],false), ([(2,3),(6,8),(7,9)],false)], 188791008)
theorem r47_ok : Nat.card {f : D 10 // ∀ g ∈ r47.1, gEl 10 g • f = f} = r47.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r48 : Gens × ℕ := ([([(2,4),(3,5)],false), ([],true), ([(6,8),(7,9)],false), ([(2,3),(6,7)],false)], 427740)
theorem r48_ok : Nat.card {f : D 10 // ∀ g ∈ r48.1, gEl 10 g • f = f} = r48.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r49 : Gens × ℕ := ([([(2,4),(3,5)],false), ([],true), ([(2,3),(6,7)],false), ([(2,3),(6,8),(7,9)],false)], 258456)
theorem r49_ok : Nat.card {f : D 10 // ∀ g ∈ r49.1, gEl 10 g • f = f} = r49.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r58 : Gens × ℕ := ([([(2,4),(3,5)],false), ([(2,6),(3,7),(4,8),(5,9),(6,7)],true)], 392836)
theorem r58_ok : Nat.card {f : D 10 // ∀ g ∈ r58.1, gEl 10 g • f = f} = r58.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r59 : Gens × ℕ := ([([(2,6),(3,7),(4,8),(5,9)],false), ([(0,1)],false), ([(2,4),(3,5),(4,5)],false)], 88708)
theorem r59_ok : Nat.card {f : D 10 // ∀ g ∈ r59.1, gEl 10 g • f = f} = r59.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r62 : Gens × ℕ := ([([(2,6),(3,7),(4,8),(5,9)],false), ([(0,1)],false), ([(2,8),(3,9),(4,6),(5,7),(6,9),(7,8),(8,9)],false), ([(2,3),(4,5)],false)], 485344)
theorem r62_ok : Nat.card {f : D 10 // ∀ g ∈ r62.1, gEl 10 g • f = f} = r62.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r65 : Gens × ℕ := ([([(2,6),(3,7),(4,8),(5,9)],false), ([],true), ([(2,7),(3,6),(4,8),(5,9)],false), ([(2,8),(3,9),(4,6),(5,7)],false), ([(2,3),(4,5)],false)], 22052)
theorem r65_ok : Nat.card {f : D 10 // ∀ g ∈ r65.1, gEl 10 g • f = f} = r65.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r69 : Gens × ℕ := ([([(2,6),(3,7),(4,8),(5,9)],false), ([(2,4),(3,5),(4,5)],false), ([(2,7),(3,6),(4,8),(5,9)],false)], 3746844)
theorem r69_ok : Nat.card {f : D 10 // ∀ g ∈ r69.1, gEl 10 g • f = f} = r69.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r72 : Gens × ℕ := ([([(2,6),(3,7),(4,8),(5,9)],false), ([(0,1),(2,3)],false), ([(2,8),(3,9),(4,6),(5,7)],false)], 3727852)
theorem r72_ok : Nat.card {f : D 10 // ∀ g ∈ r72.1, gEl 10 g • f = f} = r72.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r79 : Gens × ℕ := ([([(2,6),(3,7),(4,8),(5,9)],false), ([(2,4),(3,5)],true), ([(2,7),(3,6),(4,8),(5,9),(6,8),(7,9)],false)], 2516)
theorem r79_ok : Nat.card {f : D 10 // ∀ g ∈ r79.1, gEl 10 g • f = f} = r79.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r100 : Gens × ℕ := ([([(2,6),(3,7),(4,8),(5,9),(6,7)],false), ([(2,3)],true), ([(2,8),(3,9),(4,6),(5,7),(8,9)],false)], 12272)
theorem r100_ok : Nat.card {f : D 10 // ∀ g ∈ r100.1, gEl 10 g • f = f} = r100.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r109 : Gens × ℕ := ([([(2,6),(3,7),(4,8),(5,9),(6,8),(7,9)],false), ([(0,1),(2,4),(3,5)],false), ([(2,7),(3,6),(4,8),(5,9),(6,8),(7,9)],false)], 416508)
theorem r109_ok : Nat.card {f : D 10 // ∀ g ∈ r109.1, gEl 10 g • f = f} = r109.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r112 : Gens × ℕ := ([([(2,6),(3,7),(4,8),(5,9),(6,8),(7,9)],false), ([(2,4),(3,5),(4,5)],true)], 7932)
theorem r112_ok : Nat.card {f : D 10 // ∀ g ∈ r112.1, gEl 10 g • f = f} = r112.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r118 : Gens × ℕ := ([([(2,3)],false), ([(2,4),(3,5)],false), ([(0,1)],false), ([(6,7)],false), ([(6,8),(7,9)],false)], 188791008)
theorem r118_ok : Nat.card {f : D 10 // ∀ g ∈ r118.1, gEl 10 g • f = f} = r118.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r120 : Gens × ℕ := ([([(2,3)],false), ([(2,4),(3,5)],false), ([(0,1),(2,6),(3,7),(4,8),(5,9)],false)], 1144212)
theorem r120_ok : Nat.card {f : D 10 // ∀ g ∈ r120.1, gEl 10 g • f = f} = r120.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r122 : Gens × ℕ := ([([(2,3)],false), ([(2,6),(3,7),(4,8),(5,9)],false), ([(0,1)],false), ([(2,8),(3,9),(4,6),(5,7)],false)], 2391756)
theorem r122_ok : Nat.card {f : D 10 // ∀ g ∈ r122.1, gEl 10 g • f = f} = r122.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r127 : Gens × ℕ := ([([(2,3)],false), ([],true), ([(2,6),(3,7),(4,8),(5,9),(6,8),(7,9)],false)], 3924)
theorem r127_ok : Nat.card {f : D 10 // ∀ g ∈ r127.1, gEl 10 g • f = f} = r127.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r128 : Gens × ℕ := ([([(2,3)],false), ([(2,6),(3,7),(4,8),(5,9),(6,8),(7,9)],false), ([(0,1),(2,4),(3,5)],false)], 162932)
theorem r128_ok : Nat.card {f : D 10 // ∀ g ∈ r128.1, gEl 10 g • f = f} = r128.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r129 : Gens × ℕ := ([([(2,3)],false), ([(2,6),(3,7),(4,8),(5,9),(6,8),(7,9)],false), ([(2,4),(3,5)],true)], 3844)
theorem r129_ok : Nat.card {f : D 10 // ∀ g ∈ r129.1, gEl 10 g • f = f} = r129.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r137 : Gens × ℕ := ([([(2,4),(3,5)],false), ([(2,6),(3,7),(4,8),(5,9),(6,7)],false), ([(2,3)],true)], 1440)
theorem r137_ok : Nat.card {f : D 10 // ∀ g ∈ r137.1, gEl 10 g • f = f} = r137.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r140 : Gens × ℕ := ([([(2,6),(3,7),(4,8),(5,9)],false), ([(2,4),(3,5),(4,5)],false), ([(0,1),(2,3)],false)], 88708)
theorem r140_ok : Nat.card {f : D 10 // ∀ g ∈ r140.1, gEl 10 g • f = f} = r140.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r147 : Gens × ℕ := ([([(2,3)],false), ([(2,4),(3,5)],false), ([(2,6),(3,7),(4,8),(5,9)],false), ([],true)], 1440)
theorem r147_ok : Nat.card {f : D 10 // ∀ g ∈ r147.1, gEl 10 g • f = f} = r147.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

end Dedekind.M10mod16
