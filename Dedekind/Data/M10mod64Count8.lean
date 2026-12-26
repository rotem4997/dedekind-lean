import Dedekind.Split

/-! Generated file. Certified fixed-point counts modulo `2^30`. -/

namespace Dedekind.M10mod64

def s25 : Gens × ℕ := ([([(0,1)],false), ([(8,9)],false), ([(4,6),(5,7),(6,7)],true)], 270092264)
theorem s25_ok : Nat.card {f : D 10 // ∀ g ∈ s25.1, gEl 10 g • f = f} ≡ s25.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s44 : Gens × ℕ := ([([(0,1)],false), ([(0,4),(1,5),(2,6),(3,7),(8,9)],false), ([(0,4),(1,5),(2,6),(3,7)],true)], 548725216)
theorem s44_ok : Nat.card {f : D 10 // ∀ g ∈ s44.1, gEl 10 g • f = f} ≡ s44.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s96 : Gens × ℕ := ([([(0,1)],false), ([(4,6),(5,7),(6,7)],true), ([(2,3),(4,6),(5,7),(8,9)],false)], 337823192)
theorem s96_ok : Nat.card {f : D 10 // ∀ g ∈ s96.1, gEl 10 g • f = f} ≡ s96.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s99 : Gens × ℕ := ([([(0,1)],false), ([(4,6),(5,7),(8,9)],true), ([(2,3),(4,5),(8,9)],false)], 211894452)
theorem s99_ok : Nat.card {f : D 10 // ∀ g ∈ s99.1, gEl 10 g • f = f} ≡ s99.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s111 : Gens × ℕ := ([([(0,2),(1,3)],false), ([],true), ([(0,3),(1,2),(8,9)],false), ([(4,5),(8,9)],false)], 306989108)
theorem s111_ok : Nat.card {f : D 10 // ∀ g ∈ s111.1, gEl 10 g • f = f} ≡ s111.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s120 : Gens × ℕ := ([([(0,2),(1,3)],false), ([(0,1),(8,9)],false), ([(4,5)],true)], 20358356)
theorem s120_ok : Nat.card {f : D 10 // ∀ g ∈ s120.1, gEl 10 g • f = f} ≡ s120.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s125 : Gens × ℕ := ([([(0,2),(1,3)],false), ([(0,4),(1,5),(2,6),(3,7)],true), ([(0,3),(1,2),(4,7),(5,6)],false)], 784627800)
theorem s125_ok : Nat.card {f : D 10 // ∀ g ∈ s125.1, gEl 10 g • f = f} ≡ s125.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s138 : Gens × ℕ := ([([(0,2),(1,3)],false), ([(0,3),(1,2)],false), ([(4,6),(5,7)],false), ([(4,7),(5,6),(8,9)],false)], 449843652)
theorem s138_ok : Nat.card {f : D 10 // ∀ g ∈ s138.1, gEl 10 g • f = f} ≡ s138.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s173 : Gens × ℕ := ([([(0,2),(1,3)],false), ([(4,5),(8,9)],false), ([(0,3),(1,2),(4,6),(5,7)],false)], 1062461808)
theorem s173_ok : Nat.card {f : D 10 // ∀ g ∈ s173.1, gEl 10 g • f = f} ≡ s173.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s174 : Gens × ℕ := ([([(0,2),(1,3)],false), ([(4,5),(8,9)],false), ([(0,3),(1,2),(4,6),(5,7),(6,7)],false)], 476958940)
theorem s174_ok : Nat.card {f : D 10 // ∀ g ∈ s174.1, gEl 10 g • f = f} ≡ s174.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s215 : Gens × ℕ := ([([(0,4),(1,5),(2,6),(3,7)],false), ([(0,1),(2,3)],false), ([(0,6),(1,7),(2,5),(3,4),(4,5),(6,7)],true)], 201687824)
theorem s215_ok : Nat.card {f : D 10 // ∀ g ∈ s215.1, gEl 10 g • f = f} ≡ s215.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s259 : Gens × ℕ := ([([(0,2),(1,3),(2,3)],false), ([(0,1),(8,9)],true), ([(4,6),(5,7)],true)], 140139360)
theorem s259_ok : Nat.card {f : D 10 // ∀ g ∈ s259.1, gEl 10 g • f = f} ≡ s259.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s288 : Gens × ℕ := ([([(0,1),(8,9)],false), ([(0,2),(1,3)],true), ([(0,2),(1,3),(4,6),(5,7)],false)], 682228608)
theorem s288_ok : Nat.card {f : D 10 // ∀ g ∈ s288.1, gEl 10 g • f = f} ≡ s288.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s296 : Gens × ℕ := ([([(0,1),(8,9)],false), ([(0,1),(4,5)],false), ([(0,2),(1,3),(2,3),(6,7)],false)], 220578308)
theorem s296_ok : Nat.card {f : D 10 // ∀ g ∈ s296.1, gEl 10 g • f = f} ≡ s296.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s302 : Gens × ℕ := ([([(0,1),(8,9)],false), ([(4,5)],true), ([(0,2),(1,3),(4,5),(6,7)],false)], 846108320)
theorem s302_ok : Nat.card {f : D 10 // ∀ g ∈ s302.1, gEl 10 g • f = f} ≡ s302.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s310 : Gens × ℕ := ([([(0,1),(8,9)],false), ([(0,2),(1,3),(4,5)],true), ([(4,5),(6,7)],false)], 195463408)
theorem s310_ok : Nat.card {f : D 10 // ∀ g ∈ s310.1, gEl 10 g • f = f} ≡ s310.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s318 : Gens × ℕ := ([([(0,1),(8,9)],false), ([(0,1),(4,6),(5,7)],false), ([(0,1),(2,3),(4,5)],false)], 715122320)
theorem s318_ok : Nat.card {f : D 10 // ∀ g ∈ s318.1, gEl 10 g • f = f} ≡ s318.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s321 : Gens × ℕ := ([([(0,1),(8,9)],false), ([(4,5)],true), ([(0,1),(2,3),(4,6),(5,7)],false)], 790384908)
theorem s321_ok : Nat.card {f : D 10 // ∀ g ∈ s321.1, gEl 10 g • f = f} ≡ s321.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s328 : Gens × ℕ := ([([(0,1),(8,9)],false), ([(0,1),(4,6),(5,7),(6,7)],false), ([(2,3),(4,6),(5,7)],false)], 670257452)
theorem s328_ok : Nat.card {f : D 10 // ∀ g ∈ s328.1, gEl 10 g • f = f} ≡ s328.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s336 : Gens × ℕ := ([([(0,1),(8,9)],false), ([(0,1),(4,6),(5,7),(6,7)],true), ([(2,3),(4,6),(5,7)],false)], 426432676)
theorem s336_ok : Nat.card {f : D 10 // ∀ g ∈ s336.1, gEl 10 g • f = f} ≡ s336.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s337 : Gens × ℕ := ([([(0,1),(8,9)],false), ([(0,1),(4,6),(5,7),(6,7)],true), ([(0,1),(2,3),(4,6),(5,7)],false)], 841842252)
theorem s337_ok : Nat.card {f : D 10 // ∀ g ∈ s337.1, gEl 10 g • f = f} ≡ s337.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s339 : Gens × ℕ := ([([(0,1)],true), ([(0,2),(1,3),(8,9)],false), ([(0,2),(1,3),(2,3),(4,5)],false)], 354130260)
theorem s339_ok : Nat.card {f : D 10 // ∀ g ∈ s339.1, gEl 10 g • f = f} ≡ s339.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s341 : Gens × ℕ := ([([(0,1)],true), ([(0,1),(4,5),(8,9)],false), ([(0,2),(1,3),(4,5),(6,7)],false)], 150927416)
theorem s341_ok : Nat.card {f : D 10 // ∀ g ∈ s341.1, gEl 10 g • f = f} ≡ s341.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s379 : Gens × ℕ := ([([(0,4),(1,5),(2,6),(3,7),(8,9)],false), ([(0,1),(4,5)],false), ([(0,4),(1,5),(2,6),(3,7),(4,5),(6,7)],false)], 775662512)
theorem s379_ok : Nat.card {f : D 10 // ∀ g ∈ s379.1, gEl 10 g • f = f} ≡ s379.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s393 : Gens × ℕ := ([([(0,4),(1,5),(2,6),(3,7),(4,6),(5,7),(6,7)],false), ([(0,4),(1,5),(2,6),(3,7),(4,7),(5,6),(6,7),(8,9)],false)], 10946320)
theorem s393_ok : Nat.card {f : D 10 // ∀ g ∈ s393.1, gEl 10 g • f = f} ≡ s393.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s396 : Gens × ℕ := ([([(0,4),(1,5),(2,6),(3,7),(4,6),(5,7),(6,7)],false), ([(0,2),(1,3),(4,5),(8,9)],false)], 13339632)
theorem s396_ok : Nat.card {f : D 10 // ∀ g ∈ s396.1, gEl 10 g • f = f} ≡ s396.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s398 : Gens × ℕ := ([([(0,2),(1,3),(2,3),(8,9)],false), ([(0,1),(4,6),(5,7),(6,7)],false)], 287730656)
theorem s398_ok : Nat.card {f : D 10 // ∀ g ∈ s398.1, gEl 10 g • f = f} ≡ s398.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s435 : Gens × ℕ := ([([(0,1),(4,6),(5,7),(8,9)],false), ([(0,2),(1,3),(4,6),(5,7),(6,7)],true)], 637772284)
theorem s435_ok : Nat.card {f : D 10 // ∀ g ∈ s435.1, gEl 10 g • f = f} ≡ s435.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s443 : Gens × ℕ := ([([(0,2),(1,3),(2,3),(4,5),(8,9)],false), ([(0,1),(4,6),(5,7),(8,9)],true)], 107940736)
theorem s443_ok : Nat.card {f : D 10 // ∀ g ∈ s443.1, gEl 10 g • f = f} ≡ s443.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

end Dedekind.M10mod64
