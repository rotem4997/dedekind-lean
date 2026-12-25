import Dedekind.Link

/-! Generated file. Certified fixed-point counts. -/

namespace Dedekind.M10mod16

def r10 : Gens × ℕ := ([([(2,3)],false), ([(2,4),(3,5)],false), ([(6,7)],false), ([(6,8),(7,9)],false)], 102021748324)
theorem r10_ok : Nat.card {f : D 10 // ∀ g ∈ r10.1, gEl 10 g • f = f} = r10.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r17 : Gens × ℕ := ([([(2,3)],false), ([(2,4),(3,5)],false), ([(0,1),(6,8),(7,9)],false), ([(6,8),(7,9),(8,9)],true)], 261572)
theorem r17_ok : Nat.card {f : D 10 // ∀ g ∈ r17.1, gEl 10 g • f = f} = r17.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r36 : Gens × ℕ := ([([(2,3)],false), ([(2,4),(3,5)],true), ([(2,4),(3,5),(6,7)],false), ([(2,4),(3,5),(6,8),(7,9)],false)], 258456)
theorem r36_ok : Nat.card {f : D 10 // ∀ g ∈ r36.1, gEl 10 g • f = f} = r36.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r40 : Gens × ℕ := ([([(2,3)],false), ([(2,6),(3,7),(4,8),(5,9),(6,8),(7,9)],true)], 5521752)
theorem r40_ok : Nat.card {f : D 10 // ∀ g ∈ r40.1, gEl 10 g • f = f} = r40.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r50 : Gens × ℕ := ([([(2,4),(3,5)],false), ([(2,6),(3,7),(4,8),(5,9),(6,7)],false)], 3746844)
theorem r50_ok : Nat.card {f : D 10 // ∀ g ∈ r50.1, gEl 10 g • f = f} = r50.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r53 : Gens × ℕ := ([([(2,4),(3,5)],false), ([(2,3)],true), ([(6,8),(7,9)],false), ([(2,3),(6,7)],false)], 448352)
theorem r53_ok : Nat.card {f : D 10 // ∀ g ∈ r53.1, gEl 10 g • f = f} = r53.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r60 : Gens × ℕ := ([([(2,6),(3,7),(4,8),(5,9)],false), ([(0,1)],false), ([(2,7),(3,6),(4,8),(5,9)],false), ([(2,8),(3,9),(4,6),(5,7)],false), ([(2,3),(4,5)],false)], 6018020)
theorem r60_ok : Nat.card {f : D 10 // ∀ g ∈ r60.1, gEl 10 g • f = f} = r60.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r67 : Gens × ℕ := ([([(2,6),(3,7),(4,8),(5,9)],false), ([],true), ([(2,8),(3,9),(4,6),(5,7),(6,9),(7,8),(8,9)],false), ([(2,3),(4,5)],false)], 4500)
theorem r67_ok : Nat.card {f : D 10 // ∀ g ∈ r67.1, gEl 10 g • f = f} = r67.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r76 : Gens × ℕ := ([([(2,6),(3,7),(4,8),(5,9)],false), ([(0,1),(2,4),(3,5)],false), ([(2,7),(3,6),(4,8),(5,9)],false)], 705228)
theorem r76_ok : Nat.card {f : D 10 // ∀ g ∈ r76.1, gEl 10 g • f = f} = r76.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r82 : Gens × ℕ := ([([(2,6),(3,7),(4,8),(5,9)],false), ([(2,4),(3,5),(4,5)],true), ([(2,7),(3,6),(4,8),(5,9)],false)], 27528)
theorem r82_ok : Nat.card {f : D 10 // ∀ g ∈ r82.1, gEl 10 g • f = f} = r82.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r89 : Gens × ℕ := ([([],true), ([(2,6),(3,7),(4,8),(5,9),(6,7)],false), ([(2,8),(3,9),(4,6),(5,7),(8,9)],false)], 12272)
theorem r89_ok : Nat.card {f : D 10 // ∀ g ∈ r89.1, gEl 10 g • f = f} = r89.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r97 : Gens × ℕ := ([([(2,4),(3,5),(4,5)],false), ([(0,1),(2,6),(3,7),(4,8),(5,9),(6,7)],false)], 1144212)
theorem r97_ok : Nat.card {f : D 10 // ∀ g ∈ r97.1, gEl 10 g • f = f} = r97.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r99 : Gens × ℕ := ([([(2,6),(3,7),(4,8),(5,9),(6,7)],false), ([(0,1),(2,3)],false), ([(2,8),(3,9),(4,6),(5,7),(8,9)],false)], 2391756)
theorem r99_ok : Nat.card {f : D 10 // ∀ g ∈ r99.1, gEl 10 g • f = f} = r99.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r107 : Gens × ℕ := ([([(2,3)],true), ([(2,6),(3,7),(4,8),(5,9),(6,8),(7,9)],false)], 8172)
theorem r107_ok : Nat.card {f : D 10 // ∀ g ∈ r107.1, gEl 10 g • f = f} = r107.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r115 : Gens × ℕ := ([([(0,1),(2,6),(3,7),(4,8),(5,9)],false), ([(2,6),(3,7),(4,8),(5,9),(6,8),(7,9),(8,9)],false), ([(2,8),(3,9),(4,6),(5,7),(6,9),(7,8),(8,9)],false)], 162932)
theorem r115_ok : Nat.card {f : D 10 // ∀ g ∈ r115.1, gEl 10 g • f = f} = r115.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r119 : Gens × ℕ := ([([(2,3)],false), ([(2,4),(3,5)],false), ([],true), ([(6,7)],false), ([(6,8),(7,9)],false)], 258456)
theorem r119_ok : Nat.card {f : D 10 // ∀ g ∈ r119.1, gEl 10 g • f = f} = r119.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r121 : Gens × ℕ := ([([(2,3)],false), ([(2,4),(3,5)],false), ([(2,6),(3,7),(4,8),(5,9)],true)], 226972)
theorem r121_ok : Nat.card {f : D 10 // ∀ g ∈ r121.1, gEl 10 g • f = f} = r121.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r124 : Gens × ℕ := ([([(2,3)],false), ([(2,6),(3,7),(4,8),(5,9)],false), ([(0,1),(2,4),(3,5)],false)], 283188)
theorem r124_ok : Nat.card {f : D 10 // ∀ g ∈ r124.1, gEl 10 g • f = f} = r124.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r125 : Gens × ℕ := ([([(2,3)],false), ([(2,6),(3,7),(4,8),(5,9)],false), ([(2,4),(3,5)],true)], 13968)
theorem r125_ok : Nat.card {f : D 10 // ∀ g ∈ r125.1, gEl 10 g • f = f} = r125.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r131 : Gens × ℕ := ([([(2,4),(3,5)],false), ([(2,6),(3,7),(4,8),(5,9)],false), ([],true), ([(2,7),(3,6),(4,8),(5,9)],false)], 2516)
theorem r131_ok : Nat.card {f : D 10 // ∀ g ∈ r131.1, gEl 10 g • f = f} = r131.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r132 : Gens × ℕ := ([([(2,4),(3,5)],false), ([(2,6),(3,7),(4,8),(5,9)],false), ([(0,1),(2,3)],false)], 133980)
theorem r132_ok : Nat.card {f : D 10 // ∀ g ∈ r132.1, gEl 10 g • f = f} = r132.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r138 : Gens × ℕ := ([([(2,6),(3,7),(4,8),(5,9)],false), ([(0,1)],false), ([(2,4),(3,5),(4,5)],false), ([(2,7),(3,6),(4,8),(5,9)],false)], 88708)
theorem r138_ok : Nat.card {f : D 10 // ∀ g ∈ r138.1, gEl 10 g • f = f} = r138.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r139 : Gens × ℕ := ([([(2,6),(3,7),(4,8),(5,9)],false), ([],true), ([(2,4),(3,5),(4,5)],false), ([(2,7),(3,6),(4,8),(5,9)],false)], 1440)
theorem r139_ok : Nat.card {f : D 10 // ∀ g ∈ r139.1, gEl 10 g • f = f} = r139.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

end Dedekind.M10mod16
