import Dedekind.Split

/-! Generated file. Certified fixed-point counts modulo `2^30`. -/

namespace Dedekind.M10mod64

def s20 : Gens × ℕ := ([([(0,1)],false), ([(8,9)],false), ([(4,6),(5,7)],false), ([(4,7),(5,6)],true)], 700473556)
theorem s20_ok : Nat.card {f : D 10 // ∀ g ∈ s20.1, gEl 10 g • f = f} ≡ s20.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s51 : Gens × ℕ := ([([(0,1)],false), ([(8,9)],true), ([(4,6),(5,7)],false), ([(2,3),(4,7),(5,6),(8,9)],false)], 1004515416)
theorem s51_ok : Nat.card {f : D 10 // ∀ g ∈ s51.1, gEl 10 g • f = f} ≡ s51.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s58 : Gens × ℕ := ([([(0,1)],false), ([(0,2),(1,3),(8,9)],true), ([(4,5),(8,9)],false)], 894406308)
theorem s58_ok : Nat.card {f : D 10 // ∀ g ∈ s58.1, gEl 10 g • f = f} ≡ s58.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s65 : Gens × ℕ := ([([(0,1)],false), ([(0,2),(1,3),(4,6),(5,7),(6,7),(8,9)],false)], 899594936)
theorem s65_ok : Nat.card {f : D 10 // ∀ g ∈ s65.1, gEl 10 g • f = f} ≡ s65.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s78 : Gens × ℕ := ([([(0,1)],false), ([(2,3),(8,9)],false), ([(4,6),(5,7),(6,7),(8,9)],true)], 356027648)
theorem s78_ok : Nat.card {f : D 10 // ∀ g ∈ s78.1, gEl 10 g • f = f} ≡ s78.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s83 : Gens × ℕ := ([([(0,1)],false), ([(4,5),(8,9)],false), ([(4,6),(5,7)],true)], 681797472)
theorem s83_ok : Nat.card {f : D 10 // ∀ g ∈ s83.1, gEl 10 g • f = f} ≡ s83.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s87 : Gens × ℕ := ([([(0,1)],false), ([(4,5)],true), ([(4,6),(5,7),(8,9)],false)], 980239272)
theorem s87_ok : Nat.card {f : D 10 // ∀ g ∈ s87.1, gEl 10 g • f = f} ≡ s87.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s98 : Gens × ℕ := ([([(0,1)],false), ([(4,5),(8,9)],true), ([(2,3),(4,6),(5,7)],true)], 126667888)
theorem s98_ok : Nat.card {f : D 10 // ∀ g ∈ s98.1, gEl 10 g • f = f} ≡ s98.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s100 : Gens × ℕ := ([([(0,2),(1,3)],false), ([(0,4),(1,5),(2,6),(3,7)],false), ([(8,9)],false)], 878894804)
theorem s100_ok : Nat.card {f : D 10 // ∀ g ∈ s100.1, gEl 10 g • f = f} ≡ s100.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s101 : Gens × ℕ := ([([(0,2),(1,3)],false), ([(0,4),(1,5),(2,6),(3,7)],false), ([],true)], 227548352)
theorem s101_ok : Nat.card {f : D 10 // ∀ g ∈ s101.1, gEl 10 g • f = f} ≡ s101.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s102 : Gens × ℕ := ([([(0,2),(1,3)],false), ([(0,4),(1,5),(2,6),(3,7)],false), ([(0,7),(1,6),(2,5),(3,4)],false)], 316610324)
theorem s102_ok : Nat.card {f : D 10 // ∀ g ∈ s102.1, gEl 10 g • f = f} ≡ s102.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s116 : Gens × ℕ := ([([(0,2),(1,3)],false), ([(0,1),(8,9)],false), ([(0,1)],true)], 326223296)
theorem s116_ok : Nat.card {f : D 10 // ∀ g ∈ s116.1, gEl 10 g • f = f} ≡ s116.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s148 : Gens × ℕ := ([([(0,2),(1,3)],false), ([(4,5),(8,9)],false), ([(0,1),(4,5),(6,7)],true)], 1024957336)
theorem s148_ok : Nat.card {f : D 10 // ∀ g ∈ s148.1, gEl 10 g • f = f} ≡ s148.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s154 : Gens × ℕ := ([([(0,2),(1,3)],false), ([(0,1),(4,6),(5,7),(6,7)],true)], 578266988)
theorem s154_ok : Nat.card {f : D 10 // ∀ g ∈ s154.1, gEl 10 g • f = f} ≡ s154.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s166 : Gens × ℕ := ([([(0,2),(1,3)],false), ([(0,3),(1,2)],true), ([(4,5),(8,9)],false), ([(4,5),(6,7)],true)], 768631756)
theorem s166_ok : Nat.card {f : D 10 // ∀ g ∈ s166.1, gEl 10 g • f = f} ≡ s166.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s185 : Gens × ℕ := ([([(0,2),(1,3)],false), ([(4,6),(5,7),(6,7),(8,9)],false), ([(0,3),(1,2),(4,5)],false)], 658869292)
theorem s185_ok : Nat.card {f : D 10 // ∀ g ∈ s185.1, gEl 10 g • f = f} ≡ s185.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s214 : Gens × ℕ := ([([(0,4),(1,5),(2,6),(3,7)],false), ([(0,1),(2,3)],false), ([(0,6),(1,7),(2,5),(3,4),(4,5),(6,7),(8,9)],false)], 252931872)
theorem s214_ok : Nat.card {f : D 10 // ∀ g ∈ s214.1, gEl 10 g • f = f} ≡ s214.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s219 : Gens × ℕ := ([([(0,4),(1,5),(2,6),(3,7)],false), ([(0,6),(1,7),(2,4),(3,5),(4,7),(5,6),(6,7)],true)], 5099488)
theorem s219_ok : Nat.card {f : D 10 // ∀ g ∈ s219.1, gEl 10 g • f = f} ≡ s219.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s280 : Gens × ℕ := ([([(0,1),(8,9)],false), ([(0,1)],true), ([(0,2),(1,3),(4,5)],false)], 908526416)
theorem s280_ok : Nat.card {f : D 10 // ∀ g ∈ s280.1, gEl 10 g • f = f} ≡ s280.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s299 : Gens × ℕ := ([([(0,1),(8,9)],false), ([(0,2),(1,3),(4,5)],false), ([(0,2),(1,3),(2,3),(6,7)],false)], 742659340)
theorem s299_ok : Nat.card {f : D 10 // ∀ g ∈ s299.1, gEl 10 g • f = f} ≡ s299.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s345 : Gens × ℕ := ([([(0,1)],true), ([(4,6),(5,7),(8,9)],false), ([(0,1),(4,6),(5,7),(6,7)],false)], 294645368)
theorem s345_ok : Nat.card {f : D 10 // ∀ g ∈ s345.1, gEl 10 g • f = f} ≡ s345.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s352 : Gens × ℕ := ([([(0,1)],true), ([(0,1),(4,6),(5,7),(8,9)],false), ([(2,3),(4,6),(5,7),(6,7)],false)], 96074536)
theorem s352_ok : Nat.card {f : D 10 // ∀ g ∈ s352.1, gEl 10 g • f = f} ≡ s352.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s358 : Gens × ℕ := ([([(0,2),(1,3),(8,9)],false), ([(0,1),(4,5)],true), ([(0,2),(1,3),(4,5),(6,7)],false)], 608933652)
theorem s358_ok : Nat.card {f : D 10 // ∀ g ∈ s358.1, gEl 10 g • f = f} ≡ s358.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s359 : Gens × ℕ := ([([(0,2),(1,3),(8,9)],false), ([(0,1),(4,5)],true), ([(0,2),(1,3),(6,7)],true)], 194254660)
theorem s359_ok : Nat.card {f : D 10 // ∀ g ∈ s359.1, gEl 10 g • f = f} ≡ s359.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s388 : Gens × ℕ := ([([(0,4),(1,5),(2,6),(3,7)],true), ([(0,1),(4,5)],false), ([(0,4),(1,5),(2,6),(3,7),(4,5),(6,7),(8,9)],false)], 47857616)
theorem s388_ok : Nat.card {f : D 10 // ∀ g ∈ s388.1, gEl 10 g • f = f} ≡ s388.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s391 : Gens × ℕ := ([([(0,4),(1,5),(2,6),(3,7)],true), ([(0,4),(1,5),(2,6),(3,7),(4,5),(6,7)],false), ([(0,6),(1,7),(2,5),(3,4),(4,5),(6,7)],false)], 504248)
theorem s391_ok : Nat.card {f : D 10 // ∀ g ∈ s391.1, gEl 10 g • f = f} ≡ s391.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s392 : Gens × ℕ := ([([(0,4),(1,5),(2,6),(3,7),(4,6),(5,7),(6,7)],false), ([(0,4),(1,5),(2,6),(3,7),(4,7),(5,6),(6,7)],false)], 237275240)
theorem s392_ok : Nat.card {f : D 10 // ∀ g ∈ s392.1, gEl 10 g • f = f} ≡ s392.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s399 : Gens × ℕ := ([([(0,2),(1,3),(2,3),(8,9)],false), ([(0,1),(4,5)],true), ([(0,2),(1,3),(4,5),(6,7)],false)], 90539892)
theorem s399_ok : Nat.card {f : D 10 // ∀ g ∈ s399.1, gEl 10 g • f = f} ≡ s399.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s428 : Gens × ℕ := ([([(0,2),(1,3),(2,3),(4,5)],false), ([(0,1),(4,6),(5,7)],true)], 583984660)
theorem s428_ok : Nat.card {f : D 10 // ∀ g ∈ s428.1, gEl 10 g • f = f} ≡ s428.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s442 : Gens × ℕ := ([([(0,1),(2,3)],false), ([(0,2),(1,3),(2,3),(4,6),(5,7),(6,7)],false), ([(0,1),(4,6),(5,7),(8,9)],true)], 64070336)
theorem s442_ok : Nat.card {f : D 10 // ∀ g ∈ s442.1, gEl 10 g • f = f} ≡ s442.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

end Dedekind.M10mod64
