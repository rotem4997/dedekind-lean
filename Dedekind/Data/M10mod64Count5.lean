import Dedekind.Split

/-! Generated file. Certified fixed-point counts modulo `2^30`. -/

namespace Dedekind.M10mod64

def s29 : Gens × ℕ := ([([(0,1)],false), ([],true), ([(0,2),(1,3),(8,9)],false)], 610645912)
theorem s29_ok : Nat.card {f : D 10 // ∀ g ∈ s29.1, gEl 10 g • f = f} ≡ s29.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s33 : Gens × ℕ := ([([(0,1)],false), ([],true), ([(2,3),(8,9)],false), ([(4,6),(5,7),(8,9)],false)], 324284880)
theorem s33_ok : Nat.card {f : D 10 // ∀ g ∈ s33.1, gEl 10 g • f = f} ≡ s33.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s39 : Gens × ℕ := ([([(0,1)],false), ([(0,2),(1,3),(8,9)],false), ([(0,2),(1,3),(4,6),(5,7)],false)], 787498384)
theorem s39_ok : Nat.card {f : D 10 // ∀ g ∈ s39.1, gEl 10 g • f = f} ≡ s39.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s47 : Gens × ℕ := ([([(0,1)],false), ([(8,9)],true), ([(0,2),(1,3),(4,5),(8,9)],false)], 76021940)
theorem s47_ok : Nat.card {f : D 10 // ∀ g ∈ s47.1, gEl 10 g • f = f} ≡ s47.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s91 : Gens × ℕ := ([([(0,1)],false), ([(4,6),(5,7),(8,9)],false), ([(2,3),(4,6),(5,7),(6,7)],false)], 529761656)
theorem s91_ok : Nat.card {f : D 10 // ∀ g ∈ s91.1, gEl 10 g • f = f} ≡ s91.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s92 : Gens × ℕ := ([([(0,1)],false), ([(4,6),(5,7),(8,9)],false), ([(2,3),(4,6),(5,7),(6,7)],true)], 806294000)
theorem s92_ok : Nat.card {f : D 10 // ∀ g ∈ s92.1, gEl 10 g • f = f} ≡ s92.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s95 : Gens × ℕ := ([([(0,1)],false), ([(4,6),(5,7),(6,7),(8,9)],false), ([(2,3),(4,6),(5,7)],true)], 505708196)
theorem s95_ok : Nat.card {f : D 10 // ∀ g ∈ s95.1, gEl 10 g • f = f} ≡ s95.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s156 : Gens × ℕ := ([([(0,2),(1,3)],false), ([(4,6),(5,7)],false), ([(0,3),(1,2),(8,9)],false), ([(4,7),(5,6),(8,9)],false)], 1009049272)
theorem s156_ok : Nat.card {f : D 10 // ∀ g ∈ s156.1, gEl 10 g • f = f} ≡ s156.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s178 : Gens × ℕ := ([([(0,2),(1,3)],false), ([(4,6),(5,7),(8,9)],false), ([(0,3),(1,2),(4,5)],false)], 659506896)
theorem s178_ok : Nat.card {f : D 10 // ∀ g ∈ s178.1, gEl 10 g • f = f} ≡ s178.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s181 : Gens × ℕ := ([([(0,2),(1,3)],false), ([(4,6),(5,7)],true), ([(4,6),(5,7),(6,7),(8,9)],false)], 196660136)
theorem s181_ok : Nat.card {f : D 10 // ∀ g ∈ s181.1, gEl 10 g • f = f} ≡ s181.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s195 : Gens × ℕ := ([([(0,4),(1,5),(2,6),(3,7)],false), ([(8,9)],false), ([(0,7),(1,6),(2,5),(3,4),(4,6),(5,7)],false)], 984476432)
theorem s195_ok : Nat.card {f : D 10 // ∀ g ∈ s195.1, gEl 10 g • f = f} ≡ s195.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s196 : Gens × ℕ := ([([(0,4),(1,5),(2,6),(3,7)],false), ([(8,9)],false), ([(0,6),(1,7),(2,5),(3,4),(4,5),(6,7)],false)], 590228964)
theorem s196_ok : Nat.card {f : D 10 // ∀ g ∈ s196.1, gEl 10 g • f = f} ≡ s196.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s197 : Gens × ℕ := ([([(0,4),(1,5),(2,6),(3,7)],false), ([],true), ([(0,4),(1,5),(2,7),(3,6),(4,5)],false)], 175115056)
theorem s197_ok : Nat.card {f : D 10 // ∀ g ∈ s197.1, gEl 10 g • f = f} ≡ s197.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s209 : Gens × ℕ := ([([(0,4),(1,5),(2,6),(3,7)],false), ([(0,5),(1,4),(2,6),(3,7)],false), ([(0,1),(2,3)],true)], 991119304)
theorem s209_ok : Nat.card {f : D 10 // ∀ g ∈ s209.1, gEl 10 g • f = f} ≡ s209.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s234 : Gens × ℕ := ([([],true), ([(0,1),(8,9)],false), ([(0,1),(4,6),(5,7),(6,7)],false)], 685063276)
theorem s234_ok : Nat.card {f : D 10 // ∀ g ∈ s234.1, gEl 10 g • f = f} ≡ s234.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s245 : Gens × ℕ := ([([],true), ([(0,4),(1,5),(2,6),(3,7),(4,5),(6,7)],false), ([(0,6),(1,7),(2,5),(3,4),(4,5),(6,7)],false)], 527384)
theorem s245_ok : Nat.card {f : D 10 // ∀ g ∈ s245.1, gEl 10 g • f = f} ≡ s245.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s254 : Gens × ℕ := ([([(0,2),(1,3),(2,3)],false), ([(8,9)],true), ([(4,6),(5,7),(8,9)],false)], 140139360)
theorem s254_ok : Nat.card {f : D 10 // ∀ g ∈ s254.1, gEl 10 g • f = f} ≡ s254.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s289 : Gens × ℕ := ([([(0,1),(8,9)],false), ([(0,2),(1,3)],true), ([(0,2),(1,3),(2,3),(4,5)],false)], 87468260)
theorem s289_ok : Nat.card {f : D 10 // ∀ g ∈ s289.1, gEl 10 g • f = f} ≡ s289.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s291 : Gens × ℕ := ([([(0,1),(8,9)],false), ([(0,2),(1,3),(2,3)],true), ([(0,2),(1,3),(4,5)],false)], 415588080)
theorem s291_ok : Nat.card {f : D 10 // ∀ g ∈ s291.1, gEl 10 g • f = f} ≡ s291.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s304 : Gens × ℕ := ([([(0,1),(8,9)],false), ([(0,2),(1,3),(2,3),(4,5)],false), ([(4,5),(6,7)],false)], 213346960)
theorem s304_ok : Nat.card {f : D 10 // ∀ g ∈ s304.1, gEl 10 g • f = f} ≡ s304.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s327 : Gens × ℕ := ([([(0,1),(8,9)],false), ([(0,1),(2,3)],true), ([(0,1),(4,6),(5,7),(6,7)],true)], 223894312)
theorem s327_ok : Nat.card {f : D 10 // ∀ g ∈ s327.1, gEl 10 g • f = f} ≡ s327.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s344 : Gens × ℕ := ([([(0,1)],true), ([(0,1),(4,6),(5,7)],false), ([(2,3),(4,5),(8,9)],false)], 455382928)
theorem s344_ok : Nat.card {f : D 10 // ∀ g ∈ s344.1, gEl 10 g • f = f} ≡ s344.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s357 : Gens × ℕ := ([([(0,2),(1,3),(8,9)],false), ([(0,1),(4,6),(5,7),(6,7)],false)], 510457860)
theorem s357_ok : Nat.card {f : D 10 // ∀ g ∈ s357.1, gEl 10 g • f = f} ≡ s357.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s384 : Gens × ℕ := ([([(0,4),(1,5),(2,6),(3,7)],true), ([(0,6),(1,7),(2,4),(3,5),(4,7),(5,6),(6,7)],false)], 271504)
theorem s384_ok : Nat.card {f : D 10 // ∀ g ∈ s384.1, gEl 10 g • f = f} ≡ s384.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s414 : Gens × ℕ := ([([(0,4),(1,5),(2,6),(3,7),(4,5)],true), ([(2,3),(8,9)],true)], 47101432)
theorem s414_ok : Nat.card {f : D 10 // ∀ g ∈ s414.1, gEl 10 g • f = f} ≡ s414.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s423 : Gens × ℕ := ([([(0,2),(1,3),(4,6),(5,7)],false), ([(0,2),(1,3),(2,3),(4,5)],false)], 1017322560)
theorem s423_ok : Nat.card {f : D 10 // ∀ g ∈ s423.1, gEl 10 g • f = f} ≡ s423.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s436 : Gens × ℕ := ([([(0,1),(2,3)],false), ([(0,1),(4,6),(5,7),(8,9)],false), ([(0,2),(1,3),(4,5),(8,9)],true)], 622610436)
theorem s436_ok : Nat.card {f : D 10 // ∀ g ∈ s436.1, gEl 10 g • f = f} ≡ s436.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s453 : Gens × ℕ := ([([(0,1),(4,6),(5,7)],false), ([(0,2),(1,3),(4,5),(8,9)],false), ([(0,1),(2,3),(8,9)],true)], 13366192)
theorem s453_ok : Nat.card {f : D 10 // ∀ g ∈ s453.1, gEl 10 g • f = f} ≡ s453.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s454 : Gens × ℕ := ([([(0,1),(2,3),(8,9)],false), ([(0,1),(4,6),(5,7)],true), ([(0,2),(1,3),(4,5)],true)], 4864816)
theorem s454_ok : Nat.card {f : D 10 // ∀ g ∈ s454.1, gEl 10 g • f = f} ≡ s454.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

end Dedekind.M10mod64
