import Dedekind.Split

/-! Generated file. Certified fixed-point counts modulo `2^30`. -/

namespace Dedekind.M10mod64

def s34 : Gens × ℕ := ([([(0,1)],false), ([],true), ([(4,6),(5,7),(6,7)],false)], 320543120)
theorem s34_ok : Nat.card {f : D 10 // ∀ g ∈ s34.1, gEl 10 g • f = f} ≡ s34.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s35 : Gens × ℕ := ([([(0,1)],false), ([],true), ([(4,6),(5,7),(6,7),(8,9)],false)], 254960200)
theorem s35_ok : Nat.card {f : D 10 // ∀ g ∈ s35.1, gEl 10 g • f = f} ≡ s35.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s56 : Gens × ℕ := ([([(0,1)],false), ([(8,9)],true), ([(2,3),(4,5)],false), ([(4,5),(6,7),(8,9)],false)], 639361820)
theorem s56_ok : Nat.card {f : D 10 // ∀ g ∈ s56.1, gEl 10 g • f = f} ≡ s56.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s59 : Gens × ℕ := ([([(0,1)],false), ([(0,2),(1,3),(8,9)],true), ([(4,6),(5,7),(8,9)],false)], 874418776)
theorem s59_ok : Nat.card {f : D 10 // ∀ g ∈ s59.1, gEl 10 g • f = f} ≡ s59.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s68 : Gens × ℕ := ([([(0,1)],false), ([(4,5),(6,7),(8,9)],false), ([(4,7),(5,6),(8,9)],false), ([(2,3),(4,5),(6,7)],false), ([(2,3),(4,7),(5,6)],false)], 614523784)
theorem s68_ok : Nat.card {f : D 10 // ∀ g ∈ s68.1, gEl 10 g • f = f} ≡ s68.2 [MOD modV] :=
  card_fixed_split (sy := [none, some [(8,9)], some [(5,7)], some [(5,7),(8,9)], some [(2,8),(3,9)]]) (by native_decide)

def s141 : Gens × ℕ := ([([(0,2),(1,3)],false), ([(4,6),(5,7)],false), ([(0,1),(4,7),(5,6)],true)], 46544620)
theorem s141_ok : Nat.card {f : D 10 // ∀ g ∈ s141.1, gEl 10 g • f = f} ≡ s141.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s142 : Gens × ℕ := ([([(0,2),(1,3)],false), ([(0,1),(4,6),(5,7)],false), ([(4,7),(5,6),(8,9)],false)], 772622836)
theorem s142_ok : Nat.card {f : D 10 // ∀ g ∈ s142.1, gEl 10 g • f = f} ≡ s142.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s167 : Gens × ℕ := ([([(0,2),(1,3)],false), ([(0,3),(1,2)],true), ([(4,6),(5,7),(6,7)],true)], 163539112)
theorem s167_ok : Nat.card {f : D 10 // ∀ g ∈ s167.1, gEl 10 g • f = f} ≡ s167.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s183 : Gens × ℕ := ([([(0,2),(1,3)],false), ([(4,6),(5,7)],true), ([(0,3),(1,2),(4,6),(5,7),(6,7)],false)], 170048368)
theorem s183_ok : Nat.card {f : D 10 // ∀ g ∈ s183.1, gEl 10 g • f = f} ≡ s183.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s203 : Gens × ℕ := ([([(0,4),(1,5),(2,6),(3,7)],false), ([(0,2),(1,3),(8,9)],false), ([(0,7),(1,6),(2,5),(3,4)],false)], 150666028)
theorem s203_ok : Nat.card {f : D 10 // ∀ g ∈ s203.1, gEl 10 g • f = f} ≡ s203.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s204 : Gens × ℕ := ([([(0,4),(1,5),(2,6),(3,7)],false), ([(0,2),(1,3),(8,9)],false), ([(0,7),(1,6),(2,5),(3,4),(4,6),(5,7)],false)], 737269140)
theorem s204_ok : Nat.card {f : D 10 // ∀ g ∈ s204.1, gEl 10 g • f = f} ≡ s204.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s212 : Gens × ℕ := ([([(0,4),(1,5),(2,6),(3,7)],false), ([(0,1),(2,3)],false), ([(0,5),(1,4),(2,6),(3,7)],true)], 246065204)
theorem s212_ok : Nat.card {f : D 10 // ∀ g ∈ s212.1, gEl 10 g • f = f} ≡ s212.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s217 : Gens × ℕ := ([([(0,4),(1,5),(2,6),(3,7)],false), ([(0,5),(1,4),(2,6),(3,7)],true), ([(0,6),(1,7),(2,4),(3,5)],true)], 1331096)
theorem s217_ok : Nat.card {f : D 10 // ∀ g ∈ s217.1, gEl 10 g • f = f} ≡ s217.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s271 : Gens × ℕ := ([([(0,2),(1,3),(2,3)],false), ([(0,1),(4,6),(5,7),(6,7),(8,9)],false)], 945555412)
theorem s271_ok : Nat.card {f : D 10 // ∀ g ∈ s271.1, gEl 10 g • f = f} ≡ s271.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s282 : Gens × ℕ := ([([(0,1),(8,9)],false), ([(0,1)],true), ([(0,1),(4,6),(5,7),(6,7)],false)], 669981512)
theorem s282_ok : Nat.card {f : D 10 // ∀ g ∈ s282.1, gEl 10 g • f = f} ≡ s282.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s286 : Gens × ℕ := ([([(0,1),(8,9)],false), ([(0,2),(1,3)],true), ([(0,1),(4,5)],false)], 1062705588)
theorem s286_ok : Nat.card {f : D 10 // ∀ g ∈ s286.1, gEl 10 g • f = f} ≡ s286.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s301 : Gens × ℕ := ([([(0,1),(8,9)],false), ([(0,1),(2,3)],false), ([(4,5)],true), ([(0,1),(4,5),(6,7)],false)], 958522052)
theorem s301_ok : Nat.card {f : D 10 // ∀ g ∈ s301.1, gEl 10 g • f = f} ≡ s301.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s320 : Gens × ℕ := ([([(0,1),(8,9)],false), ([(4,5)],true), ([(0,1),(4,6),(5,7),(6,7)],false)], 700111656)
theorem s320_ok : Nat.card {f : D 10 // ∀ g ∈ s320.1, gEl 10 g • f = f} ≡ s320.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s326 : Gens × ℕ := ([([(0,1),(8,9)],false), ([(0,1),(2,3)],true), ([(4,6),(5,7),(6,7)],true)], 151068452)
theorem s326_ok : Nat.card {f : D 10 // ∀ g ∈ s326.1, gEl 10 g • f = f} ≡ s326.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s338 : Gens × ℕ := ([([(0,1)],true), ([(0,2),(1,3),(8,9)],false), ([(0,2),(1,3),(4,6),(5,7)],false)], 546609448)
theorem s338_ok : Nat.card {f : D 10 // ∀ g ∈ s338.1, gEl 10 g • f = f} ≡ s338.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s350 : Gens × ℕ := ([([(0,1)],true), ([(0,1),(4,6),(5,7),(6,7)],false), ([(2,3),(4,5),(8,9)],false)], 122482336)
theorem s350_ok : Nat.card {f : D 10 // ∀ g ∈ s350.1, gEl 10 g • f = f} ≡ s350.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s365 : Gens × ℕ := ([([(0,2),(1,3),(8,9)],false), ([(0,3),(1,2),(4,6),(5,7)],false), ([(0,2),(1,3),(4,6),(5,7),(6,7)],true)], 59583088)
theorem s365_ok : Nat.card {f : D 10 // ∀ g ∈ s365.1, gEl 10 g • f = f} ≡ s365.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s372 : Gens × ℕ := ([([(0,2),(1,3)],true), ([(0,2),(1,3),(4,6),(5,7),(8,9)],false), ([(0,3),(1,2),(4,6),(5,7),(6,7)],false)], 18499216)
theorem s372_ok : Nat.card {f : D 10 // ∀ g ∈ s372.1, gEl 10 g • f = f} ≡ s372.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s403 : Gens × ℕ := ([([(0,2),(1,3),(2,3),(8,9)],false), ([(4,6),(5,7),(6,7),(8,9)],false)], 79238104)
theorem s403_ok : Nat.card {f : D 10 // ∀ g ∈ s403.1, gEl 10 g • f = f} ≡ s403.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s407 : Gens × ℕ := ([([(0,2),(1,3),(2,3)],true), ([(0,2),(1,3),(4,6),(5,7),(6,7)],false)], 176635256)
theorem s407_ok : Nat.card {f : D 10 // ∀ g ∈ s407.1, gEl 10 g • f = f} ≡ s407.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s434 : Gens × ℕ := ([([(0,1),(2,3)],false), ([(0,1),(4,6),(5,7),(8,9)],false), ([(0,2),(1,3),(4,5),(8,9)],false)], 527554632)
theorem s434_ok : Nat.card {f : D 10 // ∀ g ∈ s434.1, gEl 10 g • f = f} ≡ s434.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

end Dedekind.M10mod64
