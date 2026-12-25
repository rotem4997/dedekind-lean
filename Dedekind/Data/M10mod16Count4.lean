import Dedekind.Link

/-! Generated file. Certified fixed-point counts. -/

namespace Dedekind.M10mod16

def r11 : Gens × ℕ := ([([(2,3)],false), ([(2,4),(3,5)],false), ([(6,7)],false), ([(0,1),(6,8),(7,9)],false)], 4475379180)
theorem r11_ok : Nat.card {f : D 10 // ∀ g ∈ r11.1, gEl 10 g • f = f} = r11.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r13 : Gens × ℕ := ([([(2,3)],false), ([(2,4),(3,5)],false), ([(6,8),(7,9)],false), ([(0,1),(6,7)],false)], 660676360)
theorem r13_ok : Nat.card {f : D 10 // ∀ g ∈ r13.1, gEl 10 g • f = f} = r13.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r16 : Gens × ℕ := ([([(2,3)],false), ([(2,4),(3,5)],false), ([(6,8),(7,9),(8,9)],false), ([(6,7)],true)], 258456)
theorem r16_ok : Nat.card {f : D 10 // ∀ g ∈ r16.1, gEl 10 g • f = f} = r16.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r22 : Gens × ℕ := ([([(2,3)],false), ([(2,6),(3,7),(4,8),(5,9)],false), ([(0,1),(2,8),(3,9),(4,6),(5,7)],false)], 52639244)
theorem r22_ok : Nat.card {f : D 10 // ∀ g ∈ r22.1, gEl 10 g • f = f} = r22.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r26 : Gens × ℕ := ([([(2,3)],false), ([(0,1)],false), ([(2,4),(3,5),(6,7)],false), ([(2,4),(3,5),(6,8),(7,9)],false)], 188791008)
theorem r26_ok : Nat.card {f : D 10 // ∀ g ∈ r26.1, gEl 10 g • f = f} = r26.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r30 : Gens × ℕ := ([([(2,3)],false), ([(2,6),(3,7),(4,8),(5,9),(6,8),(7,9)],false)], 28023444)
theorem r30_ok : Nat.card {f : D 10 // ∀ g ∈ r30.1, gEl 10 g • f = f} = r30.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r31 : Gens × ℕ := ([([(0,1)],false), ([(0,2),(1,3),(8,9)],false), ([(4,5)],false), ([(0,2),(1,3),(4,6),(5,7)],false)], 1103883160)
theorem r31_ok : Nat.card {f : D 10 // ∀ g ∈ r31.1, gEl 10 g • f = f} = r31.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r34 : Gens × ℕ := ([([(2,3)],false), ([(2,4),(3,5)],true), ([(6,7)],false), ([(2,4),(3,5),(6,8),(7,9)],false)], 6354972)
theorem r34_ok : Nat.card {f : D 10 // ∀ g ∈ r34.1, gEl 10 g • f = f} = r34.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r35 : Gens × ℕ := ([([(2,3)],false), ([(2,4),(3,5)],true), ([(6,8),(7,9)],false), ([(2,4),(3,5),(6,7)],false)], 854612)
theorem r35_ok : Nat.card {f : D 10 // ∀ g ∈ r35.1, gEl 10 g • f = f} = r35.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r38 : Gens × ℕ := ([([(2,3)],false), ([(2,6),(3,7),(4,8),(5,9)],true), ([(2,4),(3,5),(6,8),(7,9)],false)], 4892832)
theorem r38_ok : Nat.card {f : D 10 // ∀ g ∈ r38.1, gEl 10 g • f = f} = r38.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r42 : Gens × ℕ := ([([(2,4),(3,5)],false), ([(2,6),(3,7),(4,8),(5,9)],false), ([],true), ([(2,5),(3,4)],false)], 23336)
theorem r42_ok : Nat.card {f : D 10 // ∀ g ∈ r42.1, gEl 10 g • f = f} = r42.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r43 : Gens × ℕ := ([([(2,4),(3,5)],false), ([(2,6),(3,7),(4,8),(5,9)],false), ([(2,7),(3,6),(4,8),(5,9)],false)], 13081776)
theorem r43_ok : Nat.card {f : D 10 // ∀ g ∈ r43.1, gEl 10 g • f = f} = r43.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r46 : Gens × ℕ := ([([(2,4),(3,5)],false), ([(0,1)],false), ([(6,8),(7,9)],false), ([(2,3),(6,7)],false)], 399885936)
theorem r46_ok : Nat.card {f : D 10 // ∀ g ∈ r46.1, gEl 10 g • f = f} = r46.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r57 : Gens × ℕ := ([([(2,4),(3,5)],false), ([(0,1),(2,6),(3,7),(4,8),(5,9),(6,7)],false)], 1626596)
theorem r57_ok : Nat.card {f : D 10 // ∀ g ∈ r57.1, gEl 10 g • f = f} = r57.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r66 : Gens × ℕ := ([([(2,6),(3,7),(4,8),(5,9)],false), ([],true), ([(2,8),(3,9),(4,6),(5,7),(8,9)],false)], 12272)
theorem r66_ok : Nat.card {f : D 10 // ∀ g ∈ r66.1, gEl 10 g • f = f} = r66.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r71 : Gens × ℕ := ([([(2,6),(3,7),(4,8),(5,9)],false), ([(2,4),(3,5),(4,5)],false), ([(2,7),(3,6),(4,8),(5,9)],true)], 1440)
theorem r71_ok : Nat.card {f : D 10 // ∀ g ∈ r71.1, gEl 10 g • f = f} = r71.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r73 : Gens × ℕ := ([([(2,6),(3,7),(4,8),(5,9)],false), ([(0,1),(2,3)],false), ([(2,8),(3,9),(4,6),(5,7),(8,9)],false)], 2391756)
theorem r73_ok : Nat.card {f : D 10 // ∀ g ∈ r73.1, gEl 10 g • f = f} = r73.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r77 : Gens × ℕ := ([([(2,6),(3,7),(4,8),(5,9)],false), ([(0,1),(2,4),(3,5)],false), ([(2,7),(3,6),(4,8),(5,9),(6,8),(7,9)],false)], 221068)
theorem r77_ok : Nat.card {f : D 10 // ∀ g ∈ r77.1, gEl 10 g • f = f} = r77.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r81 : Gens × ℕ := ([([(2,6),(3,7),(4,8),(5,9)],false), ([(0,1),(2,4),(3,5),(4,5)],false), ([(2,8),(3,9),(4,6),(5,7),(6,9),(7,8),(8,9)],false)], 176052)
theorem r81_ok : Nat.card {f : D 10 // ∀ g ∈ r81.1, gEl 10 g • f = f} = r81.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r84 : Gens × ℕ := ([([(0,1)],false), ([(2,4),(3,5),(4,5)],false), ([(2,3),(6,7)],false), ([(2,3),(6,8),(7,9)],false)], 188791008)
theorem r84_ok : Nat.card {f : D 10 // ∀ g ∈ r84.1, gEl 10 g • f = f} = r84.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r88 : Gens × ℕ := ([([],true), ([(2,4),(3,5),(4,5)],false), ([(2,3),(6,7)],false), ([(2,3),(6,8),(7,9)],false)], 258456)
theorem r88_ok : Nat.card {f : D 10 // ∀ g ∈ r88.1, gEl 10 g • f = f} = r88.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r91 : Gens × ℕ := ([([],true), ([(2,6),(3,7),(4,8),(5,9),(6,8),(7,9),(8,9)],false), ([(2,8),(3,9),(4,6),(5,7),(6,9),(7,8),(8,9)],false)], 3924)
theorem r91_ok : Nat.card {f : D 10 // ∀ g ∈ r91.1, gEl 10 g • f = f} = r91.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r96 : Gens × ℕ := ([([(2,4),(3,5),(4,5)],false), ([(2,6),(3,7),(4,8),(5,9)],true), ([(2,3),(6,7)],false)], 226972)
theorem r96_ok : Nat.card {f : D 10 // ∀ g ∈ r96.1, gEl 10 g • f = f} = r96.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r101 : Gens × ℕ := ([([(2,6),(3,7),(4,8),(5,9),(6,7)],false), ([(0,1),(2,4),(3,5)],false)], 283188)
theorem r101_ok : Nat.card {f : D 10 // ∀ g ∈ r101.1, gEl 10 g • f = f} = r101.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r104 : Gens × ℕ := ([([(2,6),(3,7),(4,8),(5,9),(6,7)],false), ([(2,4),(3,5),(4,5)],true)], 13968)
theorem r104_ok : Nat.card {f : D 10 // ∀ g ∈ r104.1, gEl 10 g • f = f} = r104.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r106 : Gens × ℕ := ([([(0,1),(2,3)],false), ([(2,6),(3,7),(4,8),(5,9),(6,8),(7,9),(8,9)],false)], 397972)
theorem r106_ok : Nat.card {f : D 10 // ∀ g ∈ r106.1, gEl 10 g • f = f} = r106.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r114 : Gens × ℕ := ([([(2,4),(3,5)],true), ([(2,6),(3,7),(4,8),(5,9),(6,8),(7,9),(8,9)],false)], 3844)
theorem r114_ok : Nat.card {f : D 10 // ∀ g ∈ r114.1, gEl 10 g • f = f} = r114.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r117 : Gens × ℕ := ([([(2,3)],false), ([(2,4),(3,5)],false), ([(2,6),(3,7),(4,8),(5,9)],false)], 3746844)
theorem r117_ok : Nat.card {f : D 10 // ∀ g ∈ r117.1, gEl 10 g • f = f} = r117.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r133 : Gens × ℕ := ([([(2,4),(3,5)],false), ([(2,6),(3,7),(4,8),(5,9)],false), ([(2,3)],true)], 2760)
theorem r133_ok : Nat.card {f : D 10 // ∀ g ∈ r133.1, gEl 10 g • f = f} = r133.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r134 : Gens × ℕ := ([([(2,4),(3,5)],false), ([(0,1)],false), ([(2,6),(3,7),(4,8),(5,9),(6,7)],false)], 88708)
theorem r134_ok : Nat.card {f : D 10 // ∀ g ∈ r134.1, gEl 10 g • f = f} = r134.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r143 : Gens × ℕ := ([([],true), ([(2,4),(3,5),(4,5)],false), ([(2,6),(3,7),(4,8),(5,9),(6,7)],false)], 1440)
theorem r143_ok : Nat.card {f : D 10 // ∀ g ∈ r143.1, gEl 10 g • f = f} = r143.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r144 : Gens × ℕ := ([([(2,4),(3,5),(4,5)],false), ([(2,6),(3,7),(4,8),(5,9),(6,7)],false), ([(0,1),(2,3)],false)], 88708)
theorem r144_ok : Nat.card {f : D 10 // ∀ g ∈ r144.1, gEl 10 g • f = f} = r144.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

end Dedekind.M10mod16
