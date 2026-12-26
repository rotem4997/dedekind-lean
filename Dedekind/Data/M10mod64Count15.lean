import Dedekind.Split

/-! Generated file. Certified fixed-point counts modulo `2^30`. -/

namespace Dedekind.M10mod64

def s12 : Gens × ℕ := ([([(0,1)],false), ([(8,9)],false), ([],true), ([(4,6),(5,7)],false)], 203864428)
theorem s12_ok : Nat.card {f : D 10 // ∀ g ∈ s12.1, gEl 10 g • f = f} ≡ s12.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s23 : Gens × ℕ := ([([(0,1)],false), ([(8,9)],false), ([(2,3)],true), ([(4,6),(5,7)],true)], 780724296)
theorem s23_ok : Nat.card {f : D 10 // ∀ g ∈ s23.1, gEl 10 g • f = f} ≡ s23.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s54 : Gens × ℕ := ([([(0,1)],false), ([(8,9)],true), ([(4,6),(5,7),(6,7),(8,9)],false)], 580997392)
theorem s54_ok : Nat.card {f : D 10 // ∀ g ∈ s54.1, gEl 10 g • f = f} ≡ s54.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s77 : Gens × ℕ := ([([(0,1)],false), ([(2,3),(8,9)],false), ([(4,5),(8,9)],true), ([(4,5),(6,7)],false)], 129872288)
theorem s77_ok : Nat.card {f : D 10 // ∀ g ∈ s77.1, gEl 10 g • f = f} ≡ s77.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s88 : Gens × ℕ := ([([(0,1)],false), ([(4,5)],true), ([(4,6),(5,7),(6,7),(8,9)],false)], 16285516)
theorem s88_ok : Nat.card {f : D 10 // ∀ g ∈ s88.1, gEl 10 g • f = f} ≡ s88.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s119 : Gens × ℕ := ([([(0,2),(1,3)],false), ([(0,1),(8,9)],false), ([(0,1),(4,6),(5,7)],false)], 735221928)
theorem s119_ok : Nat.card {f : D 10 // ∀ g ∈ s119.1, gEl 10 g • f = f} ≡ s119.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s131 : Gens × ℕ := ([([(0,2),(1,3)],false), ([(8,9)],true), ([(4,5),(8,9)],false), ([(0,3),(1,2),(6,7)],false)], 126832520)
theorem s131_ok : Nat.card {f : D 10 // ∀ g ∈ s131.1, gEl 10 g • f = f} ≡ s131.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s143 : Gens × ℕ := ([([(0,2),(1,3)],false), ([(0,1),(4,6),(5,7)],false), ([(4,7),(5,6)],true)], 110751424)
theorem s143_ok : Nat.card {f : D 10 // ∀ g ∈ s143.1, gEl 10 g • f = f} ≡ s143.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s144 : Gens × ℕ := ([([(0,2),(1,3)],false), ([(0,3),(1,2)],false), ([(4,6),(5,7),(6,7)],false)], 153612924)
theorem s144_ok : Nat.card {f : D 10 // ∀ g ∈ s144.1, gEl 10 g • f = f} ≡ s144.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s164 : Gens × ℕ := ([([(0,2),(1,3)],false), ([(0,3),(1,2)],true), ([(4,6),(5,7),(6,7)],false)], 959496776)
theorem s164_ok : Nat.card {f : D 10 // ∀ g ∈ s164.1, gEl 10 g • f = f} ≡ s164.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s171 : Gens × ℕ := ([([(0,2),(1,3)],false), ([(4,6),(5,7),(6,7)],false), ([(0,3),(1,2),(4,5),(8,9)],false)], 178072144)
theorem s171_ok : Nat.card {f : D 10 // ∀ g ∈ s171.1, gEl 10 g • f = f} ≡ s171.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s180 : Gens × ℕ := ([([(0,2),(1,3)],false), ([(4,6),(5,7),(8,9)],false), ([(0,3),(1,2),(4,6),(5,7),(6,7)],true)], 948723764)
theorem s180_ok : Nat.card {f : D 10 // ∀ g ∈ s180.1, gEl 10 g • f = f} ≡ s180.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s182 : Gens × ℕ := ([([(0,2),(1,3)],false), ([(4,6),(5,7)],true), ([(0,3),(1,2),(4,5)],false)], 388881728)
theorem s182_ok : Nat.card {f : D 10 // ∀ g ∈ s182.1, gEl 10 g • f = f} ≡ s182.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s210 : Gens × ℕ := ([([(0,4),(1,5),(2,6),(3,7)],false), ([(0,6),(1,7),(2,4),(3,5),(4,7),(5,6),(6,7)],false)], 87371808)
theorem s210_ok : Nat.card {f : D 10 // ∀ g ∈ s210.1, gEl 10 g • f = f} ≡ s210.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s211 : Gens × ℕ := ([([(0,4),(1,5),(2,6),(3,7)],false), ([(0,1),(2,3)],false), ([(0,5),(1,4),(2,6),(3,7),(8,9)],false)], 698081920)
theorem s211_ok : Nat.card {f : D 10 // ∀ g ∈ s211.1, gEl 10 g • f = f} ≡ s211.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s226 : Gens × ℕ := ([([(8,9)],false), ([(0,1),(4,6),(5,7)],false), ([(0,2),(1,3),(4,5)],false)], 200374268)
theorem s226_ok : Nat.card {f : D 10 // ∀ g ∈ s226.1, gEl 10 g • f = f} ≡ s226.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s238 : Gens × ℕ := ([([],true), ([(0,2),(1,3),(8,9)],false), ([(0,2),(1,3),(2,3),(4,6),(5,7)],false)], 178550632)
theorem s238_ok : Nat.card {f : D 10 // ∀ g ∈ s238.1, gEl 10 g • f = f} ≡ s238.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s278 : Gens × ℕ := ([([(0,1),(8,9)],false), ([(0,1)],true), ([(0,1),(2,3)],false), ([(0,1),(4,5)],false)], 740857460)
theorem s278_ok : Nat.card {f : D 10 // ∀ g ∈ s278.1, gEl 10 g • f = f} ≡ s278.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s285 : Gens × ℕ := ([([(0,1),(8,9)],false), ([(0,1)],true), ([(2,3),(4,6),(5,7),(6,7)],false)], 209891984)
theorem s285_ok : Nat.card {f : D 10 // ∀ g ∈ s285.1, gEl 10 g • f = f} ≡ s285.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s298 : Gens × ℕ := ([([(0,1),(8,9)],false), ([(0,2),(1,3),(4,5)],false), ([(0,2),(1,3),(6,7)],false)], 286302492)
theorem s298_ok : Nat.card {f : D 10 // ∀ g ∈ s298.1, gEl 10 g • f = f} ≡ s298.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s316 : Gens × ℕ := ([([(0,1),(8,9)],false), ([(0,1),(4,6),(5,7)],false), ([(4,5)],true)], 907713756)
theorem s316_ok : Nat.card {f : D 10 // ∀ g ∈ s316.1, gEl 10 g • f = f} ≡ s316.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s322 : Gens × ℕ := ([([(0,1),(8,9)],false), ([(4,5)],true), ([(0,1),(2,3),(4,6),(5,7),(6,7)],false)], 139283636)
theorem s322_ok : Nat.card {f : D 10 // ∀ g ∈ s322.1, gEl 10 g • f = f} ≡ s322.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s334 : Gens × ℕ := ([([(0,1),(8,9)],false), ([(4,6),(5,7),(6,7)],true), ([(0,1),(2,3),(4,5)],false)], 651246540)
theorem s334_ok : Nat.card {f : D 10 // ∀ g ∈ s334.1, gEl 10 g • f = f} ≡ s334.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s340 : Gens × ℕ := ([([(0,1)],true), ([(0,2),(1,3),(2,3),(8,9)],false), ([(4,6),(5,7),(8,9)],false)], 47392008)
theorem s340_ok : Nat.card {f : D 10 // ∀ g ∈ s340.1, gEl 10 g • f = f} ≡ s340.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s342 : Gens × ℕ := ([([(0,1)],true), ([(0,2),(1,3),(2,3),(4,6),(5,7),(6,7)],false)], 92930628)
theorem s342_ok : Nat.card {f : D 10 // ∀ g ∈ s342.1, gEl 10 g • f = f} ≡ s342.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s349 : Gens × ℕ := ([([(0,1)],true), ([(0,1),(2,3),(8,9)],false), ([(4,6),(5,7),(6,7),(8,9)],false)], 54347316)
theorem s349_ok : Nat.card {f : D 10 // ∀ g ∈ s349.1, gEl 10 g • f = f} ≡ s349.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s356 : Gens × ℕ := ([([(0,2),(1,3),(8,9)],false), ([(0,1),(4,6),(5,7)],false), ([(0,2),(1,3),(4,7),(5,6)],false)], 614306344)
theorem s356_ok : Nat.card {f : D 10 // ∀ g ∈ s356.1, gEl 10 g • f = f} ≡ s356.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s370 : Gens × ℕ := ([([(0,2),(1,3)],true), ([(0,2),(1,3),(2,3),(4,6),(5,7),(6,7),(8,9)],false)], 47266872)
theorem s370_ok : Nat.card {f : D 10 // ∀ g ∈ s370.1, gEl 10 g • f = f} ≡ s370.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s448 : Gens × ℕ := ([([(0,4),(1,5),(2,6),(3,7),(4,6),(5,7),(6,7)],true), ([(0,2),(1,3),(4,5)],false)], 60486488)
theorem s448_ok : Nat.card {f : D 10 // ∀ g ∈ s448.1, gEl 10 g • f = f} ≡ s448.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

end Dedekind.M10mod64
