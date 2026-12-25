import Dedekind.Link

/-! Generated file. Certified fixed-point counts. -/

namespace Dedekind.M10mod16

def r4 : Gens × ℕ := ([([(6,7)],false), ([(6,8),(7,9)],false), ([(4,5)],false), ([(0,1)],true), ([(0,1),(2,3)],false)], 5490288)
theorem r4_ok : Nat.card {f : D 10 // ∀ g ∈ r4.1, gEl 10 g • f = f} = r4.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r5 : Gens × ℕ := ([([(6,7)],false), ([(6,8),(7,9)],false), ([],true), ([(2,3)],false), ([(4,5)],false)], 133846164)
theorem r5_ok : Nat.card {f : D 10 // ∀ g ∈ r5.1, gEl 10 g • f = f} = r5.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r6 : Gens × ℕ := ([([(2,3)],false), ([(2,4),(3,5)],false), ([],true), ([(6,8),(7,9)],false), ([(6,9),(7,8)],false)], 2629600)
theorem r6_ok : Nat.card {f : D 10 // ∀ g ∈ r6.1, gEl 10 g • f = f} = r6.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r8 : Gens × ℕ := ([([(6,7)],false), ([(6,8),(7,9)],false), ([],true), ([(0,1),(4,5)],false), ([(0,1),(2,3)],false)], 1883980)
theorem r8_ok : Nat.card {f : D 10 // ∀ g ∈ r8.1, gEl 10 g • f = f} = r8.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r15 : Gens × ℕ := ([([(2,3)],false), ([(2,4),(3,5)],false), ([(6,8),(7,9),(8,9)],false), ([(0,1),(6,7)],false)], 188791008)
theorem r15_ok : Nat.card {f : D 10 // ∀ g ∈ r15.1, gEl 10 g • f = f} = r15.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r19 : Gens × ℕ := ([([(2,3)],false), ([(2,4),(3,5),(6,8),(7,9)],false), ([(0,1)],false), ([(6,7)],false)], 20776967112)
theorem r19_ok : Nat.card {f : D 10 // ∀ g ∈ r19.1, gEl 10 g • f = f} = r19.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r20 : Gens × ℕ := ([([(2,3)],false), ([(2,4),(3,5),(6,8),(7,9)],false), ([],true), ([(6,7)],false)], 5926252)
theorem r20_ok : Nat.card {f : D 10 // ∀ g ∈ r20.1, gEl 10 g • f = f} = r20.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r21 : Gens × ℕ := ([([(2,3)],false), ([(2,6),(3,7),(4,8),(5,9)],false), ([(2,8),(3,9),(4,6),(5,7)],false)], 309578588)
theorem r21_ok : Nat.card {f : D 10 // ∀ g ∈ r21.1, gEl 10 g • f = f} = r21.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r29 : Gens × ℕ := ([([(2,3)],false), ([],true), ([(2,4),(3,5),(6,7)],false), ([(2,4),(3,5),(6,8),(7,9)],false)], 258456)
theorem r29_ok : Nat.card {f : D 10 // ∀ g ∈ r29.1, gEl 10 g • f = f} = r29.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r41 : Gens × ℕ := ([([(2,4),(3,5)],false), ([(2,6),(3,7),(4,8),(5,9)],false), ([(0,1)],false), ([(2,5),(3,4)],false)], 6581412)
theorem r41_ok : Nat.card {f : D 10 // ∀ g ∈ r41.1, gEl 10 g • f = f} = r41.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r52 : Gens × ℕ := ([([(2,4),(3,5)],false), ([(0,1),(2,3)],false), ([(2,3),(6,7)],false), ([(2,3),(6,8),(7,9)],false)], 188791008)
theorem r52_ok : Nat.card {f : D 10 // ∀ g ∈ r52.1, gEl 10 g • f = f} = r52.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r68 : Gens × ℕ := ([([(2,6),(3,7),(4,8),(5,9)],false), ([],true), ([(2,7),(3,6),(4,8),(5,9),(6,8),(7,9)],false)], 2516)
theorem r68_ok : Nat.card {f : D 10 // ∀ g ∈ r68.1, gEl 10 g • f = f} = r68.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r74 : Gens × ℕ := ([([(2,6),(3,7),(4,8),(5,9)],false), ([(2,3)],true), ([(2,8),(3,9),(4,6),(5,7)],false)], 23768)
theorem r74_ok : Nat.card {f : D 10 // ∀ g ∈ r74.1, gEl 10 g • f = f} = r74.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r75 : Gens × ℕ := ([([(2,6),(3,7),(4,8),(5,9)],false), ([(2,3)],true), ([(2,8),(3,9),(4,6),(5,7),(8,9)],false)], 12272)
theorem r75_ok : Nat.card {f : D 10 // ∀ g ∈ r75.1, gEl 10 g • f = f} = r75.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r85 : Gens × ℕ := ([([(0,1)],false), ([(2,6),(3,7),(4,8),(5,9),(6,7)],false), ([(2,8),(3,9),(4,6),(5,7),(8,9)],false)], 2391756)
theorem r85_ok : Nat.card {f : D 10 // ∀ g ∈ r85.1, gEl 10 g • f = f} = r85.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r94 : Gens × ℕ := ([([(2,4),(3,5),(4,5)],false), ([(2,3)],true), ([(2,3),(6,7)],false), ([(2,3),(6,8),(7,9)],false)], 258456)
theorem r94_ok : Nat.card {f : D 10 // ∀ g ∈ r94.1, gEl 10 g • f = f} = r94.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r95 : Gens × ℕ := ([([(2,4),(3,5),(4,5)],false), ([(0,1),(2,6),(3,7),(4,8),(5,9)],false), ([(2,3),(6,7)],false)], 1144212)
theorem r95_ok : Nat.card {f : D 10 // ∀ g ∈ r95.1, gEl 10 g • f = f} = r95.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r98 : Gens × ℕ := ([([(2,4),(3,5),(4,5)],false), ([(2,6),(3,7),(4,8),(5,9),(6,7)],true)], 226972)
theorem r98_ok : Nat.card {f : D 10 // ∀ g ∈ r98.1, gEl 10 g • f = f} = r98.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r103 : Gens × ℕ := ([([(2,6),(3,7),(4,8),(5,9),(6,7)],false), ([(0,1),(2,4),(3,5),(4,5)],false)], 283188)
theorem r103_ok : Nat.card {f : D 10 // ∀ g ∈ r103.1, gEl 10 g • f = f} = r103.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r105 : Gens × ℕ := ([([(0,1),(2,3)],false), ([(2,6),(3,7),(4,8),(5,9),(6,8),(7,9)],false)], 617780)
theorem r105_ok : Nat.card {f : D 10 // ∀ g ∈ r105.1, gEl 10 g • f = f} = r105.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r108 : Gens × ℕ := ([([(2,3)],true), ([(2,6),(3,7),(4,8),(5,9),(6,8),(7,9),(8,9)],false)], 3924)
theorem r108_ok : Nat.card {f : D 10 // ∀ g ∈ r108.1, gEl 10 g • f = f} = r108.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r113 : Gens × ℕ := ([([(0,1),(2,4),(3,5)],false), ([(2,6),(3,7),(4,8),(5,9),(6,8),(7,9),(8,9)],false)], 162932)
theorem r113_ok : Nat.card {f : D 10 // ∀ g ∈ r113.1, gEl 10 g • f = f} = r113.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r116 : Gens × ℕ := ([([(2,6),(3,7),(4,8),(5,9)],true), ([(2,6),(3,7),(4,8),(5,9),(6,8),(7,9),(8,9)],false), ([(2,8),(3,9),(4,6),(5,7),(6,9),(7,8),(8,9)],false)], 3844)
theorem r116_ok : Nat.card {f : D 10 // ∀ g ∈ r116.1, gEl 10 g • f = f} = r116.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r123 : Gens × ℕ := ([([(2,3)],false), ([(2,6),(3,7),(4,8),(5,9)],false), ([],true), ([(2,8),(3,9),(4,6),(5,7)],false)], 12272)
theorem r123_ok : Nat.card {f : D 10 // ∀ g ∈ r123.1, gEl 10 g • f = f} = r123.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r126 : Gens × ℕ := ([([(2,3)],false), ([(0,1)],false), ([(2,6),(3,7),(4,8),(5,9),(6,8),(7,9)],false)], 397972)
theorem r126_ok : Nat.card {f : D 10 // ∀ g ∈ r126.1, gEl 10 g • f = f} = r126.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r130 : Gens × ℕ := ([([(2,4),(3,5)],false), ([(2,6),(3,7),(4,8),(5,9)],false), ([(0,1)],false), ([(2,7),(3,6),(4,8),(5,9)],false)], 221068)
theorem r130_ok : Nat.card {f : D 10 // ∀ g ∈ r130.1, gEl 10 g • f = f} = r130.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r135 : Gens × ℕ := ([([(2,4),(3,5)],false), ([],true), ([(2,6),(3,7),(4,8),(5,9),(6,7)],false)], 1440)
theorem r135_ok : Nat.card {f : D 10 // ∀ g ∈ r135.1, gEl 10 g • f = f} = r135.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r136 : Gens × ℕ := ([([(2,4),(3,5)],false), ([(2,6),(3,7),(4,8),(5,9),(6,7)],false), ([(0,1),(2,3)],false)], 88708)
theorem r136_ok : Nat.card {f : D 10 // ∀ g ∈ r136.1, gEl 10 g • f = f} = r136.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r145 : Gens × ℕ := ([([(2,4),(3,5),(4,5)],false), ([(2,6),(3,7),(4,8),(5,9),(6,7)],false), ([(2,3)],true)], 1440)
theorem r145_ok : Nat.card {f : D 10 // ∀ g ∈ r145.1, gEl 10 g • f = f} = r145.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r146 : Gens × ℕ := ([([(2,3)],false), ([(2,4),(3,5)],false), ([(2,6),(3,7),(4,8),(5,9)],false), ([(0,1)],false)], 88708)
theorem r146_ok : Nat.card {f : D 10 // ∀ g ∈ r146.1, gEl 10 g • f = f} = r146.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

end Dedekind.M10mod16
