import Dedekind.Split

/-! Generated file. Certified fixed-point counts modulo `2^30`. -/

namespace Dedekind.M10mod64

def s76 : Gens × ℕ := ([([(0,1)],false), ([(2,3),(8,9)],false), ([(4,6),(5,7),(6,7),(8,9)],false)], 91969056)
theorem s76_ok : Nat.card {f : D 10 // ∀ g ∈ s76.1, gEl 10 g • f = f} ≡ s76.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s80 : Gens × ℕ := ([([(0,1)],false), ([(4,6),(5,7),(6,7)],false), ([(4,5)],true)], 320543120)
theorem s80_ok : Nat.card {f : D 10 // ∀ g ∈ s80.1, gEl 10 g • f = f} ≡ s80.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s93 : Gens × ℕ := ([([(0,1)],false), ([(4,6),(5,7)],true), ([(4,6),(5,7),(6,7),(8,9)],false)], 855841440)
theorem s93_ok : Nat.card {f : D 10 // ∀ g ∈ s93.1, gEl 10 g • f = f} ≡ s93.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s108 : Gens × ℕ := ([([(0,2),(1,3)],false), ([],true), ([(0,3),(1,2)],false), ([(4,6),(5,7)],false)], 331202272)
theorem s108_ok : Nat.card {f : D 10 // ∀ g ∈ s108.1, gEl 10 g • f = f} ≡ s108.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s123 : Gens × ℕ := ([([(0,2),(1,3)],false), ([(0,1)],true), ([(0,1),(4,6),(5,7)],false)], 281063816)
theorem s123_ok : Nat.card {f : D 10 // ∀ g ∈ s123.1, gEl 10 g • f = f} ≡ s123.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s127 : Gens × ℕ := ([([(0,2),(1,3)],false), ([(8,9)],true), ([(0,3),(1,2)],false), ([(4,6),(5,7),(8,9)],false)], 266703240)
theorem s127_ok : Nat.card {f : D 10 // ∀ g ∈ s127.1, gEl 10 g • f = f} ≡ s127.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s193 : Gens × ℕ := ([([(0,4),(1,5),(2,6),(3,7)],false), ([(8,9)],false), ([(0,4),(1,5),(2,7),(3,6),(4,5)],false)], 76745192)
theorem s193_ok : Nat.card {f : D 10 // ∀ g ∈ s193.1, gEl 10 g • f = f} ≡ s193.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s206 : Gens × ℕ := ([([(0,4),(1,5),(2,6),(3,7)],false), ([(0,2),(1,3)],true), ([(0,7),(1,6),(2,5),(3,4),(4,6),(5,7)],false)], 4021620)
theorem s206_ok : Nat.card {f : D 10 // ∀ g ∈ s206.1, gEl 10 g • f = f} ≡ s206.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s207 : Gens × ℕ := ([([(0,4),(1,5),(2,6),(3,7)],false), ([(0,5),(1,4),(2,6),(3,7)],false), ([(0,1),(2,3)],false)], 764173768)
theorem s207_ok : Nat.card {f : D 10 // ∀ g ∈ s207.1, gEl 10 g • f = f} ≡ s207.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s225 : Gens × ℕ := ([([(8,9)],false), ([(0,1),(2,3)],false), ([(0,2),(1,3),(2,3),(4,6),(5,7),(6,7)],false)], 152173760)
theorem s225_ok : Nat.card {f : D 10 // ∀ g ∈ s225.1, gEl 10 g • f = f} ≡ s225.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s227 : Gens × ℕ := ([([(8,9)],false), ([(0,4),(1,5),(2,6),(3,7),(4,5),(6,7)],false), ([(0,6),(1,7),(2,5),(3,4),(4,5),(6,7)],false)], 630781520)
theorem s227_ok : Nat.card {f : D 10 // ∀ g ∈ s227.1, gEl 10 g • f = f} ≡ s227.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s228 : Gens × ℕ := ([([(8,9)],false), ([(0,1),(4,6),(5,7)],true), ([(0,2),(1,3),(4,5)],true)], 94093776)
theorem s228_ok : Nat.card {f : D 10 // ∀ g ∈ s228.1, gEl 10 g • f = f} ≡ s228.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s231 : Gens × ℕ := ([([],true), ([(0,1),(8,9)],false), ([(0,1),(2,3)],false), ([(0,1),(4,5)],false)], 763188808)
theorem s231_ok : Nat.card {f : D 10 // ∀ g ∈ s231.1, gEl 10 g • f = f} ≡ s231.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s290 : Gens × ℕ := ([([(0,1),(8,9)],false), ([(0,2),(1,3),(2,3)],true), ([(0,1),(4,5)],false)], 243867632)
theorem s290_ok : Nat.card {f : D 10 // ∀ g ∈ s290.1, gEl 10 g • f = f} ≡ s290.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s292 : Gens × ℕ := ([([(0,1),(8,9)],false), ([(0,2),(1,3),(2,3)],true), ([(4,5)],true)], 205819808)
theorem s292_ok : Nat.card {f : D 10 // ∀ g ∈ s292.1, gEl 10 g • f = f} ≡ s292.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s295 : Gens × ℕ := ([([(0,1),(8,9)],false), ([(0,1),(4,5)],false), ([(0,2),(1,3),(6,7)],false)], 982588476)
theorem s295_ok : Nat.card {f : D 10 // ∀ g ∈ s295.1, gEl 10 g • f = f} ≡ s295.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s305 : Gens × ℕ := ([([(0,1),(8,9)],false), ([(0,2),(1,3),(2,3),(4,5)],false), ([(4,5),(6,7)],true)], 858590932)
theorem s305_ok : Nat.card {f : D 10 // ∀ g ∈ s305.1, gEl 10 g • f = f} ≡ s305.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s309 : Gens × ℕ := ([([(0,1),(8,9)],false), ([(0,1),(4,5)],true), ([(0,2),(1,3),(6,7)],true)], 28562508)
theorem s309_ok : Nat.card {f : D 10 // ∀ g ∈ s309.1, gEl 10 g • f = f} ≡ s309.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s324 : Gens × ℕ := ([([(0,1),(8,9)],false), ([(4,6),(5,7)],true), ([(0,1),(2,3),(4,5)],false)], 944011660)
theorem s324_ok : Nat.card {f : D 10 // ∀ g ∈ s324.1, gEl 10 g • f = f} ≡ s324.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s325 : Gens × ℕ := ([([(0,1),(8,9)],false), ([(4,6),(5,7)],true), ([(0,1),(2,3),(4,6),(5,7),(6,7)],false)], 158875068)
theorem s325_ok : Nat.card {f : D 10 // ∀ g ∈ s325.1, gEl 10 g • f = f} ≡ s325.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s347 : Gens × ℕ := ([([(0,1)],true), ([(4,6),(5,7),(8,9)],false), ([(2,3),(4,6),(5,7),(6,7)],false)], 1015533272)
theorem s347_ok : Nat.card {f : D 10 // ∀ g ∈ s347.1, gEl 10 g • f = f} ≡ s347.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s351 : Gens × ℕ := ([([(0,1)],true), ([(0,1),(4,5),(8,9)],false), ([(2,3),(4,6),(5,7),(6,7)],false)], 128885268)
theorem s351_ok : Nat.card {f : D 10 // ∀ g ∈ s351.1, gEl 10 g • f = f} ≡ s351.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s382 : Gens × ℕ := ([([(0,4),(1,5),(2,6),(3,7),(8,9)],false), ([(0,6),(1,7),(2,4),(3,5),(4,7),(5,6),(6,7)],true)], 696792)
theorem s382_ok : Nat.card {f : D 10 // ∀ g ∈ s382.1, gEl 10 g • f = f} ≡ s382.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s386 : Gens × ℕ := ([([(0,4),(1,5),(2,6),(3,7)],true), ([(0,1),(2,3)],false), ([(0,2),(1,3),(2,3),(4,6),(5,7),(6,7)],false)], 75865476)
theorem s386_ok : Nat.card {f : D 10 // ∀ g ∈ s386.1, gEl 10 g • f = f} ≡ s386.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s408 : Gens × ℕ := ([([(0,2),(1,3),(2,3)],true), ([(4,6),(5,7),(6,7)],true)], 97158644)
theorem s408_ok : Nat.card {f : D 10 // ∀ g ∈ s408.1, gEl 10 g • f = f} ≡ s408.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s419 : Gens × ℕ := ([([(0,1),(2,3)],false), ([(0,1),(4,6),(5,7)],false), ([(0,2),(1,3),(4,5),(8,9)],false)], 1065412860)
theorem s419_ok : Nat.card {f : D 10 // ∀ g ∈ s419.1, gEl 10 g • f = f} ≡ s419.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s421 : Gens × ℕ := ([([(0,1),(4,6),(5,7)],false), ([(0,2),(1,3),(2,3),(4,5),(8,9)],false)], 888730912)
theorem s421_ok : Nat.card {f : D 10 // ∀ g ∈ s421.1, gEl 10 g • f = f} ≡ s421.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s439 : Gens × ℕ := ([([(0,1),(2,3)],false), ([(0,1),(4,6),(5,7)],true), ([(0,2),(1,3),(4,5),(8,9)],true)], 47346344)
theorem s439_ok : Nat.card {f : D 10 // ∀ g ∈ s439.1, gEl 10 g • f = f} ≡ s439.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s446 : Gens × ℕ := ([([(2,3),(4,6),(5,7),(8,9)],false), ([(0,1),(4,7),(5,6),(8,9)],false), ([(0,2),(1,3),(4,5),(8,9)],false), ([(0,3),(1,2),(6,7),(8,9)],false), ([(0,4),(1,5),(2,6),(3,7),(4,6),(5,7),(6,7),(8,9)],false), ([(0,5),(1,4),(2,7),(3,6),(4,6),(5,7),(6,7),(8,9)],false), ([(0,6),(1,7),(2,5),(3,4),(4,7),(5,6),(6,7),(8,9)],false), ([(0,7),(1,6),(2,4),(3,5),(4,7),(5,6),(6,7),(8,9)],false)], 20591504)
theorem s446_ok : Nat.card {f : D 10 // ∀ g ∈ s446.1, gEl 10 g • f = f} ≡ s446.2 [MOD modV] :=
  card_fixed_split (sy := [none, some [(8,9)], some [(4,5),(6,7)], some [(4,5),(6,7),(8,9)]]) (by native_decide)

end Dedekind.M10mod64
