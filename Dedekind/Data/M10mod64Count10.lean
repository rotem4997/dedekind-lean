import Dedekind.Split

/-! Generated file. Certified fixed-point counts modulo `2^30`. -/

namespace Dedekind.M10mod64

def s45 : Gens × ℕ := ([([(0,1)],false), ([(0,4),(1,5),(2,6),(3,7),(8,9)],false), ([(2,3),(6,7)],false)], 416394360)
theorem s45_ok : Nat.card {f : D 10 // ∀ g ∈ s45.1, gEl 10 g • f = f} ≡ s45.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s49 : Gens × ℕ := ([([(0,1)],false), ([(8,9)],true), ([(4,6),(5,7)],false), ([(4,7),(5,6)],false)], 587929308)
theorem s49_ok : Nat.card {f : D 10 // ∀ g ∈ s49.1, gEl 10 g • f = f} ≡ s49.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s64 : Gens × ℕ := ([([(0,1)],false), ([(0,2),(1,3),(4,5),(8,9)],false), ([(4,5),(6,7)],true)], 708719228)
theorem s64_ok : Nat.card {f : D 10 // ∀ g ∈ s64.1, gEl 10 g • f = f} ≡ s64.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s66 : Gens × ℕ := ([([(0,1)],false), ([(0,2),(1,3),(4,6),(5,7),(6,7)],true)], 606395948)
theorem s66_ok : Nat.card {f : D 10 // ∀ g ∈ s66.1, gEl 10 g • f = f} ≡ s66.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s104 : Gens × ℕ := ([([(0,2),(1,3)],false), ([(0,4),(1,5),(2,6),(3,7)],false), ([(0,7),(1,6),(2,5),(3,4)],true)], 176326724)
theorem s104_ok : Nat.card {f : D 10 // ∀ g ∈ s104.1, gEl 10 g • f = f} ≡ s104.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s109 : Gens × ℕ := ([([(0,2),(1,3)],false), ([],true), ([(0,1),(4,6),(5,7)],false)], 406324248)
theorem s109_ok : Nat.card {f : D 10 // ∀ g ∈ s109.1, gEl 10 g • f = f} ≡ s109.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s124 : Gens × ℕ := ([([(0,2),(1,3)],false), ([(0,4),(1,5),(2,6),(3,7),(8,9)],false), ([(0,3),(1,2),(4,7),(5,6)],false)], 981130732)
theorem s124_ok : Nat.card {f : D 10 // ∀ g ∈ s124.1, gEl 10 g • f = f} ≡ s124.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s134 : Gens × ℕ := ([([(0,2),(1,3)],false), ([(0,1),(8,9)],true), ([(4,6),(5,7),(8,9)],false)], 842167880)
theorem s134_ok : Nat.card {f : D 10 // ∀ g ∈ s134.1, gEl 10 g • f = f} ≡ s134.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s137 : Gens × ℕ := ([([(0,2),(1,3)],false), ([(4,6),(5,7)],false), ([(0,1),(4,7),(5,6)],false)], 626963120)
theorem s137_ok : Nat.card {f : D 10 // ∀ g ∈ s137.1, gEl 10 g • f = f} ≡ s137.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s151 : Gens × ℕ := ([([(0,2),(1,3)],false), ([(0,3),(1,2)],false), ([(4,6),(5,7),(6,7),(8,9)],false)], 609296768)
theorem s151_ok : Nat.card {f : D 10 // ∀ g ∈ s151.1, gEl 10 g • f = f} ≡ s151.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s160 : Gens × ℕ := ([([(0,2),(1,3)],false), ([(0,3),(1,2),(8,9)],false), ([(4,6),(5,7),(6,7)],false)], 178072144)
theorem s160_ok : Nat.card {f : D 10 // ∀ g ∈ s160.1, gEl 10 g • f = f} ≡ s160.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s170 : Gens × ℕ := ([([(0,2),(1,3)],false), ([(4,6),(5,7),(6,7)],false), ([(0,3),(1,2),(4,5)],false)], 153612924)
theorem s170_ok : Nat.card {f : D 10 // ∀ g ∈ s170.1, gEl 10 g • f = f} ≡ s170.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s172 : Gens × ℕ := ([([(0,2),(1,3)],false), ([(4,6),(5,7),(6,7)],false), ([(0,3),(1,2),(4,5)],true)], 959496776)
theorem s172_ok : Nat.card {f : D 10 // ∀ g ∈ s172.1, gEl 10 g • f = f} ≡ s172.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s199 : Gens × ℕ := ([([(0,4),(1,5),(2,6),(3,7)],false), ([],true), ([(0,7),(1,6),(2,5),(3,4),(4,6),(5,7)],false)], 3781240)
theorem s199_ok : Nat.card {f : D 10 // ∀ g ∈ s199.1, gEl 10 g • f = f} ≡ s199.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s202 : Gens × ℕ := ([([(0,4),(1,5),(2,6),(3,7)],false), ([(0,1)],true), ([(0,4),(1,5),(2,7),(3,6),(4,5)],false)], 163956432)
theorem s202_ok : Nat.card {f : D 10 // ∀ g ∈ s202.1, gEl 10 g • f = f} ≡ s202.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s213 : Gens × ℕ := ([([(0,4),(1,5),(2,6),(3,7)],false), ([(0,1),(2,3)],false), ([(0,6),(1,7),(2,5),(3,4),(4,5),(6,7)],false)], 569586156)
theorem s213_ok : Nat.card {f : D 10 // ∀ g ∈ s213.1, gEl 10 g • f = f} ≡ s213.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s222 : Gens × ℕ := ([([(0,4),(1,5),(2,6),(3,7)],false), ([(0,1),(2,3)],true), ([(0,6),(1,7),(2,5),(3,4),(4,5),(6,7)],false)], 1498292)
theorem s222_ok : Nat.card {f : D 10 // ∀ g ∈ s222.1, gEl 10 g • f = f} ≡ s222.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s246 : Gens × ℕ := ([([],true), ([(0,1),(4,6),(5,7),(8,9)],false), ([(0,2),(1,3),(4,5),(8,9)],false)], 4356528)
theorem s246_ok : Nat.card {f : D 10 // ∀ g ∈ s246.1, gEl 10 g • f = f} ≡ s246.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s249 : Gens × ℕ := ([([(0,2),(1,3),(2,3)],false), ([(0,1),(8,9)],false), ([(0,1),(4,6),(5,7)],false)], 539019160)
theorem s249_ok : Nat.card {f : D 10 // ∀ g ∈ s249.1, gEl 10 g • f = f} ≡ s249.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s257 : Gens × ℕ := ([([(0,2),(1,3),(2,3)],false), ([(0,1),(8,9)],true), ([(4,5),(8,9)],false)], 154576988)
theorem s257_ok : Nat.card {f : D 10 // ∀ g ∈ s257.1, gEl 10 g • f = f} ≡ s257.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s258 : Gens × ℕ := ([([(0,2),(1,3),(2,3)],false), ([(0,1),(8,9)],true), ([(4,6),(5,7),(8,9)],false)], 140139360)
theorem s258_ok : Nat.card {f : D 10 // ∀ g ∈ s258.1, gEl 10 g • f = f} ≡ s258.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s270 : Gens × ℕ := ([([(0,2),(1,3),(2,3)],false), ([(4,6),(5,7),(6,7)],true)], 1028909436)
theorem s270_ok : Nat.card {f : D 10 // ∀ g ∈ s270.1, gEl 10 g • f = f} ≡ s270.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s279 : Gens × ℕ := ([([(0,1),(8,9)],false), ([(0,1)],true), ([(0,1),(2,3)],false), ([(0,1),(4,6),(5,7)],false)], 489238520)
theorem s279_ok : Nat.card {f : D 10 // ∀ g ∈ s279.1, gEl 10 g • f = f} ≡ s279.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s307 : Gens × ℕ := ([([(0,1),(8,9)],false), ([(0,1),(2,3)],false), ([(0,1),(4,5)],true), ([(4,5),(6,7)],false)], 92523448)
theorem s307_ok : Nat.card {f : D 10 // ∀ g ∈ s307.1, gEl 10 g • f = f} ≡ s307.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s313 : Gens × ℕ := ([([(0,1),(8,9)],false), ([(0,2),(1,3),(2,3),(4,6),(5,7),(6,7)],false)], 389929300)
theorem s313_ok : Nat.card {f : D 10 // ∀ g ∈ s313.1, gEl 10 g • f = f} ≡ s313.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s354 : Gens × ℕ := ([([(0,4),(1,5),(2,6),(3,7),(4,6),(5,7)],false), ([(0,3),(1,2),(8,9)],false)], 144921996)
theorem s354_ok : Nat.card {f : D 10 // ∀ g ∈ s354.1, gEl 10 g • f = f} ≡ s354.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s405 : Gens × ℕ := ([([(0,2),(1,3),(2,3)],true), ([(0,1),(4,6),(5,7),(6,7)],false)], 562016068)
theorem s405_ok : Nat.card {f : D 10 // ∀ g ∈ s405.1, gEl 10 g • f = f} ≡ s405.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s406 : Gens × ℕ := ([([(0,2),(1,3),(2,3)],true), ([(0,1),(4,5),(8,9)],false), ([(0,2),(1,3),(4,5),(6,7)],false)], 163914916)
theorem s406_ok : Nat.card {f : D 10 // ∀ g ∈ s406.1, gEl 10 g • f = f} ≡ s406.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s415 : Gens × ℕ := ([([(0,1),(2,3)],false), ([(0,4),(1,5),(2,6),(3,7),(4,6),(5,7),(6,7),(8,9)],false)], 184252264)
theorem s415_ok : Nat.card {f : D 10 // ∀ g ∈ s415.1, gEl 10 g • f = f} ≡ s415.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s452 : Gens × ℕ := ([([(0,1),(4,6),(5,7)],false), ([(0,2),(1,3),(4,5)],false), ([(0,1),(2,3)],true)], 72866396)
theorem s452_ok : Nat.card {f : D 10 // ∀ g ∈ s452.1, gEl 10 g • f = f} ≡ s452.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

end Dedekind.M10mod64
