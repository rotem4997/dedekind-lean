import Dedekind.Link

/-! Generated file. Certified fixed-point counts. -/

namespace Dedekind.M10mod16

def r0 : Gens × ℕ := ([([(6,7)],false), ([(6,8),(7,9)],false), ([(4,5)],false), ([],true), ([(2,3)],false)], 133846164)
theorem r0_ok : Nat.card {f : D 10 // ∀ g ∈ r0.1, gEl 10 g • f = f} = r0.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r2 : Gens × ℕ := ([([(2,3)],false), ([(2,4),(3,5)],false), ([(0,1)],false), ([(6,8),(7,9)],false), ([(6,9),(7,8)],false)], 6593422392)
theorem r2_ok : Nat.card {f : D 10 // ∀ g ∈ r2.1, gEl 10 g • f = f} = r2.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r7 : Gens × ℕ := ([([(2,3)],false), ([(2,4),(3,5)],false), ([],true), ([(6,8),(7,9),(8,9)],false)], 258456)
theorem r7_ok : Nat.card {f : D 10 // ∀ g ∈ r7.1, gEl 10 g • f = f} = r7.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r12 : Gens × ℕ := ([([(2,3)],false), ([(2,4),(3,5)],false), ([(6,7)],false), ([(6,8),(7,9)],true)], 114091664)
theorem r12_ok : Nat.card {f : D 10 // ∀ g ∈ r12.1, gEl 10 g • f = f} = r12.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r14 : Gens × ℕ := ([([(2,3)],false), ([(2,4),(3,5)],false), ([(6,8),(7,9)],false), ([(6,7)],true)], 2968504)
theorem r14_ok : Nat.card {f : D 10 // ∀ g ∈ r14.1, gEl 10 g • f = f} = r14.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r23 : Gens × ℕ := ([([(2,3)],false), ([(2,6),(3,7),(4,8),(5,9)],false), ([(2,8),(3,9),(4,6),(5,7)],true)], 4892832)
theorem r23_ok : Nat.card {f : D 10 // ∀ g ∈ r23.1, gEl 10 g • f = f} = r23.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r25 : Gens × ℕ := ([([(2,3)],false), ([(0,1)],false), ([(6,8),(7,9)],false), ([(2,4),(3,5),(6,7)],false)], 1223585960)
theorem r25_ok : Nat.card {f : D 10 // ∀ g ∈ r25.1, gEl 10 g • f = f} = r25.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r33 : Gens × ℕ := ([([(2,3)],false), ([(0,1),(2,4),(3,5)],false), ([(2,4),(3,5),(6,7)],false), ([(2,4),(3,5),(6,8),(7,9)],false)], 188791008)
theorem r33_ok : Nat.card {f : D 10 // ∀ g ∈ r33.1, gEl 10 g • f = f} = r33.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r37 : Gens × ℕ := ([([(2,3)],false), ([(0,1),(2,6),(3,7),(4,8),(5,9)],false), ([(2,4),(3,5),(6,8),(7,9)],false)], 52639244)
theorem r37_ok : Nat.card {f : D 10 // ∀ g ∈ r37.1, gEl 10 g • f = f} = r37.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r39 : Gens × ℕ := ([([(2,3)],false), ([(0,1),(2,6),(3,7),(4,8),(5,9),(6,8),(7,9)],false)], 14901996)
theorem r39_ok : Nat.card {f : D 10 // ∀ g ∈ r39.1, gEl 10 g • f = f} = r39.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r45 : Gens × ℕ := ([([(2,4),(3,5)],false), ([(2,6),(3,7),(4,8),(5,9)],false), ([(2,7),(3,6),(4,8),(5,9)],true)], 27588)
theorem r45_ok : Nat.card {f : D 10 // ∀ g ∈ r45.1, gEl 10 g • f = f} = r45.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r51 : Gens × ℕ := ([([(2,4),(3,5)],false), ([(0,1),(2,3)],false), ([(6,8),(7,9)],false), ([(2,3),(6,7)],false)], 283393656)
theorem r51_ok : Nat.card {f : D 10 // ∀ g ∈ r51.1, gEl 10 g • f = f} = r51.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r54 : Gens × ℕ := ([([(2,4),(3,5)],false), ([(2,3)],true), ([(2,3),(6,7)],false), ([(2,3),(6,8),(7,9)],false)], 258456)
theorem r54_ok : Nat.card {f : D 10 // ∀ g ∈ r54.1, gEl 10 g • f = f} = r54.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r55 : Gens × ℕ := ([([(2,4),(3,5)],false), ([(0,1),(2,6),(3,7),(4,8),(5,9)],false), ([(2,3),(6,7)],false)], 2546708)
theorem r55_ok : Nat.card {f : D 10 // ∀ g ∈ r55.1, gEl 10 g • f = f} = r55.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r56 : Gens × ℕ := ([([(2,4),(3,5)],false), ([(2,6),(3,7),(4,8),(5,9)],true), ([(2,3),(6,7)],false)], 375152)
theorem r56_ok : Nat.card {f : D 10 // ∀ g ∈ r56.1, gEl 10 g • f = f} = r56.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r61 : Gens × ℕ := ([([(2,6),(3,7),(4,8),(5,9)],false), ([(0,1)],false), ([(2,8),(3,9),(4,6),(5,7),(8,9)],false)], 2391756)
theorem r61_ok : Nat.card {f : D 10 // ∀ g ∈ r61.1, gEl 10 g • f = f} = r61.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r63 : Gens × ℕ := ([([(2,6),(3,7),(4,8),(5,9)],false), ([(0,1)],false), ([(2,7),(3,6),(4,8),(5,9),(6,8),(7,9)],false)], 221068)
theorem r63_ok : Nat.card {f : D 10 // ∀ g ∈ r63.1, gEl 10 g • f = f} = r63.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r64 : Gens × ℕ := ([([(2,6),(3,7),(4,8),(5,9)],false), ([],true), ([(2,4),(3,5),(4,5)],false)], 1440)
theorem r64_ok : Nat.card {f : D 10 // ∀ g ∈ r64.1, gEl 10 g • f = f} = r64.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r70 : Gens × ℕ := ([([(2,6),(3,7),(4,8),(5,9)],false), ([(2,4),(3,5),(4,5)],false), ([(0,1),(2,7),(3,6),(4,8),(5,9)],false)], 88708)
theorem r70_ok : Nat.card {f : D 10 // ∀ g ∈ r70.1, gEl 10 g • f = f} = r70.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r78 : Gens × ℕ := ([([(2,6),(3,7),(4,8),(5,9)],false), ([(2,4),(3,5)],true), ([(2,7),(3,6),(4,8),(5,9)],false)], 25228)
theorem r78_ok : Nat.card {f : D 10 // ∀ g ∈ r78.1, gEl 10 g • f = f} = r78.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r80 : Gens × ℕ := ([([(2,6),(3,7),(4,8),(5,9)],false), ([(0,1),(2,4),(3,5),(4,5)],false), ([(2,7),(3,6),(4,8),(5,9)],false)], 437268)
theorem r80_ok : Nat.card {f : D 10 // ∀ g ∈ r80.1, gEl 10 g • f = f} = r80.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r83 : Gens × ℕ := ([([(2,6),(3,7),(4,8),(5,9)],false), ([(2,4),(3,5),(4,5)],true), ([(2,8),(3,9),(4,6),(5,7),(6,9),(7,8),(8,9)],false)], 4300)
theorem r83_ok : Nat.card {f : D 10 // ∀ g ∈ r83.1, gEl 10 g • f = f} = r83.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r86 : Gens × ℕ := ([([(0,1)],false), ([(2,6),(3,7),(4,8),(5,9),(6,8),(7,9)],false), ([(2,7),(3,6),(4,8),(5,9),(6,8),(7,9)],false)], 1087148)
theorem r86_ok : Nat.card {f : D 10 // ∀ g ∈ r86.1, gEl 10 g • f = f} = r86.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r87 : Gens × ℕ := ([([(0,1)],false), ([(2,6),(3,7),(4,8),(5,9),(6,8),(7,9),(8,9)],false), ([(2,8),(3,9),(4,6),(5,7),(6,9),(7,8),(8,9)],false)], 397972)
theorem r87_ok : Nat.card {f : D 10 // ∀ g ∈ r87.1, gEl 10 g • f = f} = r87.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r90 : Gens × ℕ := ([([],true), ([(2,6),(3,7),(4,8),(5,9),(6,8),(7,9)],false), ([(2,7),(3,6),(4,8),(5,9),(6,8),(7,9)],false)], 7216)
theorem r90_ok : Nat.card {f : D 10 // ∀ g ∈ r90.1, gEl 10 g • f = f} = r90.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r92 : Gens × ℕ := ([([(2,4),(3,5),(4,5)],false), ([(2,6),(3,7),(4,8),(5,9),(6,7)],false)], 3746844)
theorem r92_ok : Nat.card {f : D 10 // ∀ g ∈ r92.1, gEl 10 g • f = f} = r92.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r93 : Gens × ℕ := ([([(2,4),(3,5),(4,5)],false), ([(0,1),(2,3)],false), ([(2,3),(6,7)],false), ([(2,3),(6,8),(7,9)],false)], 188791008)
theorem r93_ok : Nat.card {f : D 10 // ∀ g ∈ r93.1, gEl 10 g • f = f} = r93.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r102 : Gens × ℕ := ([([(2,6),(3,7),(4,8),(5,9),(6,7)],false), ([(2,4),(3,5)],true)], 13968)
theorem r102_ok : Nat.card {f : D 10 // ∀ g ∈ r102.1, gEl 10 g • f = f} = r102.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r110 : Gens × ℕ := ([([(2,6),(3,7),(4,8),(5,9),(6,8),(7,9)],false), ([(2,4),(3,5)],true), ([(2,7),(3,6),(4,8),(5,9),(6,8),(7,9)],false)], 7056)
theorem r110_ok : Nat.card {f : D 10 // ∀ g ∈ r110.1, gEl 10 g • f = f} = r110.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r111 : Gens × ℕ := ([([(2,6),(3,7),(4,8),(5,9),(6,8),(7,9)],false), ([(0,1),(2,4),(3,5),(4,5)],false)], 255124)
theorem r111_ok : Nat.card {f : D 10 // ∀ g ∈ r111.1, gEl 10 g • f = f} = r111.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r141 : Gens × ℕ := ([([(2,6),(3,7),(4,8),(5,9)],false), ([(2,4),(3,5),(4,5)],false), ([(2,3)],true)], 1440)
theorem r141_ok : Nat.card {f : D 10 // ∀ g ∈ r141.1, gEl 10 g • f = f} = r141.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r142 : Gens × ℕ := ([([(0,1)],false), ([(2,4),(3,5),(4,5)],false), ([(2,6),(3,7),(4,8),(5,9),(6,7)],false)], 88708)
theorem r142_ok : Nat.card {f : D 10 // ∀ g ∈ r142.1, gEl 10 g • f = f} = r142.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

end Dedekind.M10mod16
