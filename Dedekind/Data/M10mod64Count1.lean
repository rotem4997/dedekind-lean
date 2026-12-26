import Dedekind.Split

/-! Generated file. Certified fixed-point counts modulo `2^30`. -/

namespace Dedekind.M10mod64

def s31 : Gens × ℕ := ([([(0,1)],false), ([],true), ([(4,6),(5,7)],false), ([(4,7),(5,6),(8,9)],false)], 758953036)
theorem s31_ok : Nat.card {f : D 10 // ∀ g ∈ s31.1, gEl 10 g • f = f} ≡ s31.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s73 : Gens × ℕ := ([([(0,1)],false), ([(4,6),(5,7)],false), ([(4,7),(5,6)],false), ([(2,3),(6,7),(8,9)],false), ([(2,3),(4,5),(8,9)],false)], 138452352)
theorem s73_ok : Nat.card {f : D 10 // ∀ g ∈ s73.1, gEl 10 g • f = f} ≡ s73.2 [MOD modV] :=
  card_fixed_split (sy := [none, some [(8,9)], some [(6,7)], some [(2,3)], some [(2,8),(3,9)]]) (by native_decide)

def s94 : Gens × ℕ := ([([(0,1)],false), ([(4,6),(5,7)],true), ([(2,3),(4,6),(5,7),(6,7),(8,9)],false)], 77907616)
theorem s94_ok : Nat.card {f : D 10 // ∀ g ∈ s94.1, gEl 10 g • f = f} ≡ s94.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s103 : Gens × ℕ := ([([(0,2),(1,3)],false), ([(0,4),(1,5),(2,6),(3,7)],false), ([(0,7),(1,6),(2,5),(3,4),(8,9)],false)], 281452276)
theorem s103_ok : Nat.card {f : D 10 // ∀ g ∈ s103.1, gEl 10 g • f = f} ≡ s103.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s135 : Gens × ℕ := ([([(0,2),(1,3)],false), ([(0,1),(8,9)],true), ([(4,6),(5,7)],true)], 639770912)
theorem s135_ok : Nat.card {f : D 10 // ∀ g ∈ s135.1, gEl 10 g • f = f} ≡ s135.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s163 : Gens × ℕ := ([([(0,2),(1,3)],false), ([(0,3),(1,2),(8,9)],false), ([(4,5),(8,9)],true), ([(4,5),(6,7)],false)], 290448232)
theorem s163_ok : Nat.card {f : D 10 // ∀ g ∈ s163.1, gEl 10 g • f = f} ≡ s163.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s175 : Gens × ℕ := ([([(0,2),(1,3)],false), ([(4,5)],true), ([(0,3),(1,2),(4,6),(5,7)],false)], 945795964)
theorem s175_ok : Nat.card {f : D 10 // ∀ g ∈ s175.1, gEl 10 g • f = f} ≡ s175.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s189 : Gens × ℕ := ([([(0,2),(1,3)],false), ([(4,6),(5,7),(6,7)],true), ([(0,3),(1,2),(4,6),(5,7)],false)], 1026499844)
theorem s189_ok : Nat.card {f : D 10 // ∀ g ∈ s189.1, gEl 10 g • f = f} ≡ s189.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s200 : Gens × ℕ := ([([(0,4),(1,5),(2,6),(3,7)],false), ([],true), ([(0,6),(1,7),(2,5),(3,4),(4,5),(6,7)],false)], 1371704)
theorem s200_ok : Nat.card {f : D 10 // ∀ g ∈ s200.1, gEl 10 g • f = f} ≡ s200.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s218 : Gens × ℕ := ([([(0,4),(1,5),(2,6),(3,7)],false), ([(0,6),(1,7),(2,4),(3,5),(4,7),(5,6),(6,7),(8,9)],false)], 144385708)
theorem s218_ok : Nat.card {f : D 10 // ∀ g ∈ s218.1, gEl 10 g • f = f} ≡ s218.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s235 : Gens × ℕ := ([([],true), ([(0,1),(8,9)],false), ([(2,3),(4,5)],false), ([(0,1),(4,5),(6,7)],false)], 874579000)
theorem s235_ok : Nat.card {f : D 10 // ∀ g ∈ s235.1, gEl 10 g • f = f} ≡ s235.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s255 : Gens × ℕ := ([([(0,2),(1,3),(2,3)],false), ([(8,9)],true), ([(0,1),(4,5),(8,9)],false)], 154576988)
theorem s255_ok : Nat.card {f : D 10 // ∀ g ∈ s255.1, gEl 10 g • f = f} ≡ s255.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s275 : Gens × ℕ := ([([(0,4),(1,5),(2,6),(3,7),(4,5)],false), ([(2,3)],true)], 168678968)
theorem s275_ok : Nat.card {f : D 10 // ∀ g ∈ s275.1, gEl 10 g • f = f} ≡ s275.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s283 : Gens × ℕ := ([([(0,1),(8,9)],false), ([(0,1)],true), ([(2,3),(4,5)],false), ([(4,5),(6,7)],false)], 640058900)
theorem s283_ok : Nat.card {f : D 10 // ∀ g ∈ s283.1, gEl 10 g • f = f} ≡ s283.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s312 : Gens × ℕ := ([([(0,1),(8,9)],false), ([(0,1),(2,3)],false), ([(4,6),(5,7),(6,7)],true)], 813086860)
theorem s312_ok : Nat.card {f : D 10 // ∀ g ∈ s312.1, gEl 10 g • f = f} ≡ s312.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s315 : Gens × ℕ := ([([(0,1),(8,9)],false), ([(0,1),(4,6),(5,7)],false), ([(2,3)],true), ([(4,7),(5,6)],true)], 486676848)
theorem s315_ok : Nat.card {f : D 10 // ∀ g ∈ s315.1, gEl 10 g • f = f} ≡ s315.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s355 : Gens × ℕ := ([([(0,4),(1,5),(2,6),(3,7),(4,6),(5,7)],false), ([(0,3),(1,2)],true)], 1627440)
theorem s355_ok : Nat.card {f : D 10 // ∀ g ∈ s355.1, gEl 10 g • f = f} ≡ s355.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s377 : Gens × ℕ := ([([(0,4),(1,5),(2,6),(3,7),(8,9)],false), ([(0,1),(2,3)],false), ([(0,5),(1,4),(2,6),(3,7)],true)], 74145264)
theorem s377_ok : Nat.card {f : D 10 // ∀ g ∈ s377.1, gEl 10 g • f = f} ≡ s377.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s409 : Gens × ℕ := ([([(0,2),(1,3),(2,3)],true), ([(0,2),(1,3),(4,6),(5,7),(6,7),(8,9)],false)], 73659516)
theorem s409_ok : Nat.card {f : D 10 // ∀ g ∈ s409.1, gEl 10 g • f = f} ≡ s409.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s411 : Gens × ℕ := ([([(0,4),(1,5),(2,6),(3,7),(4,5),(8,9)],false), ([(0,4),(1,5),(2,6),(3,7),(6,7)],true)], 77505444)
theorem s411_ok : Nat.card {f : D 10 // ∀ g ∈ s411.1, gEl 10 g • f = f} ≡ s411.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s444 : Gens × ℕ := ([([(0,2),(1,3),(2,3),(4,5)],true), ([(0,1),(4,6),(5,7),(8,9)],true)], 72204892)
theorem s444_ok : Nat.card {f : D 10 // ∀ g ∈ s444.1, gEl 10 g • f = f} ≡ s444.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s451 : Gens × ℕ := ([([(0,1),(4,6),(5,7)],false), ([(0,2),(1,3),(4,5)],false), ([(0,1),(2,3),(8,9)],false)], 457129544)
theorem s451_ok : Nat.card {f : D 10 // ∀ g ∈ s451.1, gEl 10 g • f = f} ≡ s451.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

end Dedekind.M10mod64
