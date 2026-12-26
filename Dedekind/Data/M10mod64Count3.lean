import Dedekind.Split

/-! Generated file. Certified fixed-point counts modulo `2^30`. -/

namespace Dedekind.M10mod64

def s7 : Gens × ℕ := ([([(0,1)],false), ([(0,4),(1,5),(2,6),(3,7)],false), ([],true)], 1061827704)
theorem s7_ok : Nat.card {f : D 10 // ∀ g ∈ s7.1, gEl 10 g • f = f} ≡ s7.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s43 : Gens × ℕ := ([([(0,1)],false), ([(0,2),(1,3)],true), ([(0,2),(1,3),(4,6),(5,7)],false)], 813010192)
theorem s43_ok : Nat.card {f : D 10 // ∀ g ∈ s43.1, gEl 10 g • f = f} ≡ s43.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s72 : Gens × ℕ := ([([(0,1)],false), ([(4,6),(5,7)],false), ([(4,5),(8,9)],true)], 527543532)
theorem s72_ok : Nat.card {f : D 10 // ∀ g ∈ s72.1, gEl 10 g • f = f} ≡ s72.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s133 : Gens × ℕ := ([([(0,2),(1,3)],false), ([(0,1),(8,9)],true), ([(4,5),(8,9)],false)], 1062337868)
theorem s133_ok : Nat.card {f : D 10 // ∀ g ∈ s133.1, gEl 10 g • f = f} ≡ s133.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s145 : Gens × ℕ := ([([(6,7),(8,9)],false), ([(4,5),(8,9)],false), ([(4,5),(6,7)],false), ([(0,1),(2,3)],false), ([(0,2),(1,3)],false), ([(0,3),(1,2)],false)], 168055628)
theorem s145_ok : Nat.card {f : D 10 // ∀ g ∈ s145.1, gEl 10 g • f = f} ≡ s145.2 [MOD modV] :=
  card_fixed_split (sy := [none, some [(8,9)], some [(2,3)], some [(1,2)], some [(1,3)]]) (by native_decide)

def s165 : Gens × ℕ := ([([(0,2),(1,3)],false), ([(0,3),(1,2)],true), ([(4,5),(8,9)],false), ([(4,5),(6,7)],false)], 337969740)
theorem s165_ok : Nat.card {f : D 10 // ∀ g ∈ s165.1, gEl 10 g • f = f} ≡ s165.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s169 : Gens × ℕ := ([([(0,2),(1,3)],false), ([(4,6),(5,7),(6,7)],false), ([(4,5)],true)], 60426528)
theorem s169_ok : Nat.card {f : D 10 // ∀ g ∈ s169.1, gEl 10 g • f = f} ≡ s169.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s191 : Gens × ℕ := ([([(0,2),(1,3)],false), ([(4,5),(8,9)],true), ([(0,3),(1,2),(4,6),(5,7),(8,9)],false)], 133144820)
theorem s191_ok : Nat.card {f : D 10 // ∀ g ∈ s191.1, gEl 10 g • f = f} ≡ s191.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s241 : Gens × ℕ := ([([],true), ([(0,2),(1,3),(2,3),(8,9)],false), ([(0,2),(1,3),(4,6),(5,7)],false)], 82369896)
theorem s241_ok : Nat.card {f : D 10 // ∀ g ∈ s241.1, gEl 10 g • f = f} ≡ s241.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s242 : Gens × ℕ := ([([],true), ([(0,1),(4,5),(8,9)],false), ([(0,2),(1,3),(4,5),(6,7)],false)], 156533560)
theorem s242_ok : Nat.card {f : D 10 // ∀ g ∈ s242.1, gEl 10 g • f = f} ≡ s242.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s247 : Gens × ℕ := ([([(0,2),(1,3),(2,3)],false), ([(0,1),(8,9)],false), ([(0,1)],true)], 320543120)
theorem s247_ok : Nat.card {f : D 10 // ∀ g ∈ s247.1, gEl 10 g • f = f} ≡ s247.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s251 : Gens × ℕ := ([([(0,2),(1,3),(2,3)],false), ([(0,1),(8,9)],false), ([(0,1),(4,5)],true)], 590161712)
theorem s251_ok : Nat.card {f : D 10 // ∀ g ∈ s251.1, gEl 10 g • f = f} ≡ s251.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s256 : Gens × ℕ := ([([(0,2),(1,3),(2,3)],false), ([(8,9)],true), ([(0,1),(4,6),(5,7),(8,9)],false)], 140139360)
theorem s256_ok : Nat.card {f : D 10 // ∀ g ∈ s256.1, gEl 10 g • f = f} ≡ s256.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s269 : Gens × ℕ := ([([(0,2),(1,3),(2,3)],false), ([(4,6),(5,7),(6,7),(8,9)],false)], 945555412)
theorem s269_ok : Nat.card {f : D 10 // ∀ g ∈ s269.1, gEl 10 g • f = f} ≡ s269.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s272 : Gens × ℕ := ([([(0,2),(1,3),(2,3)],false), ([(0,1),(4,6),(5,7),(6,7)],true)], 1028909436)
theorem s272_ok : Nat.card {f : D 10 // ∀ g ∈ s272.1, gEl 10 g • f = f} ≡ s272.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s329 : Gens × ℕ := ([([(0,1),(8,9)],false), ([(0,1),(4,6),(5,7),(6,7)],false), ([(2,3),(4,5)],true)], 462269176)
theorem s329_ok : Nat.card {f : D 10 // ∀ g ∈ s329.1, gEl 10 g • f = f} ≡ s329.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s330 : Gens × ℕ := ([([(0,1),(8,9)],false), ([(0,1),(4,5)],true), ([(2,3),(4,6),(5,7)],false)], 237442384)
theorem s330_ok : Nat.card {f : D 10 // ∀ g ∈ s330.1, gEl 10 g • f = f} ≡ s330.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s348 : Gens × ℕ := ([([(0,1)],true), ([(4,6),(5,7),(8,9)],false), ([(0,1),(2,3),(4,6),(5,7),(6,7)],false)], 194741672)
theorem s348_ok : Nat.card {f : D 10 // ∀ g ∈ s348.1, gEl 10 g • f = f} ≡ s348.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s361 : Gens × ℕ := ([([(0,2),(1,3),(8,9)],false), ([(0,2),(1,3),(2,3),(4,6),(5,7),(6,7)],false)], 1047162100)
theorem s361_ok : Nat.card {f : D 10 // ∀ g ∈ s361.1, gEl 10 g • f = f} ≡ s361.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s362 : Gens × ℕ := ([([(0,2),(1,3),(8,9)],false), ([(0,2),(1,3),(2,3),(4,6),(5,7),(6,7)],true)], 12415076)
theorem s362_ok : Nat.card {f : D 10 // ∀ g ∈ s362.1, gEl 10 g • f = f} ≡ s362.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s363 : Gens × ℕ := ([([(0,2),(1,3),(8,9)],false), ([(0,2),(1,3),(4,6),(5,7),(6,7)],false), ([(0,3),(1,2),(4,5)],false)], 354485916)
theorem s363_ok : Nat.card {f : D 10 // ∀ g ∈ s363.1, gEl 10 g • f = f} ≡ s363.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s429 : Gens × ℕ := ([([(0,2),(1,3),(2,3),(4,5)],false), ([(0,2),(1,3),(4,6),(5,7),(8,9)],false)], 138597992)
theorem s429_ok : Nat.card {f : D 10 // ∀ g ∈ s429.1, gEl 10 g • f = f} ≡ s429.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s440 : Gens × ℕ := ([([(0,2),(1,3),(4,6),(5,7),(8,9)],false), ([(0,2),(1,3),(2,3),(4,5)],true)], 146932764)
theorem s440_ok : Nat.card {f : D 10 // ∀ g ∈ s440.1, gEl 10 g • f = f} ≡ s440.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s441 : Gens × ℕ := ([([(0,2),(1,3),(4,6),(5,7)],true), ([(0,2),(1,3),(2,3),(4,5),(8,9)],false)], 109424736)
theorem s441_ok : Nat.card {f : D 10 // ∀ g ∈ s441.1, gEl 10 g • f = f} ≡ s441.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s450 : Gens × ℕ := ([([(0,4),(1,5),(2,6),(3,7),(4,6),(5,7),(6,7)],true), ([(0,6),(1,7),(2,4),(3,5),(4,5),(6,7),(8,9)],false)], 313144)
theorem s450_ok : Nat.card {f : D 10 // ∀ g ∈ s450.1, gEl 10 g • f = f} ≡ s450.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

end Dedekind.M10mod64
