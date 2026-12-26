import Dedekind.Split

/-! Generated file. Certified fixed-point counts modulo `2^30`. -/

namespace Dedekind.M10mod64

def s41 : Gens × ℕ := ([([(0,1)],false), ([(0,2),(1,3),(8,9)],false), ([(0,2),(1,3),(4,5)],true)], 867422356)
theorem s41_ok : Nat.card {f : D 10 // ∀ g ∈ s41.1, gEl 10 g • f = f} ≡ s41.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s48 : Gens × ℕ := ([([(0,1)],false), ([(8,9)],true), ([(4,6),(5,7)],false), ([(2,3),(8,9)],false)], 130240760)
theorem s48_ok : Nat.card {f : D 10 // ∀ g ∈ s48.1, gEl 10 g • f = f} ≡ s48.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s57 : Gens × ℕ := ([([(0,1)],false), ([(8,9)],true), ([(2,3),(4,6),(5,7),(6,7),(8,9)],false)], 117921888)
theorem s57_ok : Nat.card {f : D 10 // ∀ g ∈ s57.1, gEl 10 g • f = f} ≡ s57.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s63 : Gens × ℕ := ([([(0,1)],false), ([(0,2),(1,3),(4,6),(5,7),(6,7)],false)], 611100152)
theorem s63_ok : Nat.card {f : D 10 // ∀ g ∈ s63.1, gEl 10 g • f = f} ≡ s63.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s71 : Gens × ℕ := ([([(0,1)],false), ([(4,6),(5,7)],false), ([(4,5)],true)], 766933096)
theorem s71_ok : Nat.card {f : D 10 // ∀ g ∈ s71.1, gEl 10 g • f = f} ≡ s71.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s81 : Gens × ℕ := ([([(0,1)],false), ([(4,6),(5,7),(6,7)],false), ([(4,5),(8,9)],true)], 590161712)
theorem s81_ok : Nat.card {f : D 10 // ∀ g ∈ s81.1, gEl 10 g • f = f} ≡ s81.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s112 : Gens × ℕ := ([([(0,2),(1,3)],false), ([],true), ([(4,6),(5,7),(6,7)],false)], 60426528)
theorem s112_ok : Nat.card {f : D 10 // ∀ g ∈ s112.1, gEl 10 g • f = f} ≡ s112.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s114 : Gens × ℕ := ([([(0,2),(1,3)],false), ([],true), ([(4,5),(8,9)],false), ([(0,3),(1,2),(4,5),(6,7)],false)], 706804868)
theorem s114_ok : Nat.card {f : D 10 // ∀ g ∈ s114.1, gEl 10 g • f = f} ≡ s114.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s122 : Gens × ℕ := ([([(0,2),(1,3)],false), ([(0,1)],true), ([(4,6),(5,7)],false)], 908008852)
theorem s122_ok : Nat.card {f : D 10 // ∀ g ∈ s122.1, gEl 10 g • f = f} ≡ s122.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s129 : Gens × ℕ := ([([(0,2),(1,3)],false), ([(8,9)],true), ([(0,1),(4,6),(5,7),(8,9)],false)], 891751648)
theorem s129_ok : Nat.card {f : D 10 // ∀ g ∈ s129.1, gEl 10 g • f = f} ≡ s129.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s130 : Gens × ℕ := ([([(0,2),(1,3)],false), ([(8,9)],true), ([(0,3),(1,2),(8,9)],false), ([(4,5),(8,9)],false)], 793136492)
theorem s130_ok : Nat.card {f : D 10 // ∀ g ∈ s130.1, gEl 10 g • f = f} ≡ s130.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s146 : Gens × ℕ := ([([(0,2),(1,3)],false), ([(4,5),(8,9)],false), ([(0,1),(4,5),(6,7)],false)], 550391720)
theorem s146_ok : Nat.card {f : D 10 // ∀ g ∈ s146.1, gEl 10 g • f = f} ≡ s146.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s147 : Gens × ℕ := ([([(0,2),(1,3)],false), ([(0,3),(1,2)],false), ([(4,5),(8,9)],false), ([(4,5),(6,7)],true)], 1053325488)
theorem s147_ok : Nat.card {f : D 10 // ∀ g ∈ s147.1, gEl 10 g • f = f} ≡ s147.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s149 : Gens × ℕ := ([([(0,2),(1,3)],false), ([(0,1),(4,6),(5,7),(6,7)],false)], 629119900)
theorem s149_ok : Nat.card {f : D 10 // ∀ g ∈ s149.1, gEl 10 g • f = f} ≡ s149.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s184 : Gens × ℕ := ([([(4,6),(5,7)],true), ([(4,7),(5,6)],true), ([(0,1),(2,3),(6,7),(8,9)],true), ([(0,1),(2,3),(4,5),(8,9)],true), ([(0,3),(1,2),(6,7),(8,9)],true), ([(0,3),(1,2),(4,5),(8,9)],true)], 63568704)
theorem s184_ok : Nat.card {f : D 10 // ∀ g ∈ s184.1, gEl 10 g • f = f} ≡ s184.2 [MOD modV] :=
  card_fixed_split (sy := [none, some [(8,9)], some [(6,7)], some [(1,3)], some [(6,7),(8,9)]]) (by native_decide)

def s224 : Gens × ℕ := ([([(8,9)],false), ([(0,4),(1,5),(2,6),(3,7),(4,6),(5,7),(6,7)],false)], 215410244)
theorem s224_ok : Nat.card {f : D 10 // ∀ g ∈ s224.1, gEl 10 g • f = f} ≡ s224.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s240 : Gens × ℕ := ([([],true), ([(0,4),(1,5),(2,6),(3,7),(4,6),(5,7),(6,7)],false)], 283312)
theorem s240_ok : Nat.card {f : D 10 // ∀ g ∈ s240.1, gEl 10 g • f = f} ≡ s240.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s262 : Gens × ℕ := ([([(0,2),(1,3),(2,3)],false), ([(4,6),(5,7),(6,7)],false)], 16275044)
theorem s262_ok : Nat.card {f : D 10 // ∀ g ∈ s262.1, gEl 10 g • f = f} ≡ s262.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s266 : Gens × ℕ := ([([(0,2),(1,3),(2,3)],false), ([(4,5),(8,9)],false), ([(0,1),(4,5),(6,7)],true)], 941404712)
theorem s266_ok : Nat.card {f : D 10 // ∀ g ∈ s266.1, gEl 10 g • f = f} ≡ s266.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s277 : Gens × ℕ := ([([(0,4),(1,5),(2,6),(3,7),(4,5)],false), ([(0,1),(2,3)],true)], 162556464)
theorem s277_ok : Nat.card {f : D 10 // ∀ g ∈ s277.1, gEl 10 g • f = f} ≡ s277.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s287 : Gens × ℕ := ([([(0,1),(8,9)],false), ([(0,2),(1,3)],true), ([(0,2),(1,3),(4,5)],false)], 718384032)
theorem s287_ok : Nat.card {f : D 10 // ∀ g ∈ s287.1, gEl 10 g • f = f} ≡ s287.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s297 : Gens × ℕ := ([([(0,1),(8,9)],false), ([(0,1),(2,3)],false), ([(0,1),(4,5)],false), ([(0,1),(6,7)],true)], 619758176)
theorem s297_ok : Nat.card {f : D 10 // ∀ g ∈ s297.1, gEl 10 g • f = f} ≡ s297.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s360 : Gens × ℕ := ([([(0,2),(1,3),(8,9)],false), ([(0,2),(1,3),(4,5)],true), ([(0,1),(4,5),(6,7)],false)], 518503872)
theorem s360_ok : Nat.card {f : D 10 // ∀ g ∈ s360.1, gEl 10 g • f = f} ≡ s360.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s364 : Gens × ℕ := ([([(0,2),(1,3),(8,9)],false), ([(0,2),(1,3),(4,6),(5,7)],true), ([(0,3),(1,2),(4,6),(5,7),(6,7)],false)], 17671784)
theorem s364_ok : Nat.card {f : D 10 // ∀ g ∈ s364.1, gEl 10 g • f = f} ≡ s364.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s375 : Gens × ℕ := ([([(0,4),(1,5),(2,6),(3,7),(8,9)],false), ([(0,6),(1,7),(2,4),(3,5),(4,7),(5,6),(6,7)],false)], 31926844)
theorem s375_ok : Nat.card {f : D 10 // ∀ g ∈ s375.1, gEl 10 g • f = f} ≡ s375.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s380 : Gens × ℕ := ([([(0,4),(1,5),(2,6),(3,7),(8,9)],false), ([(0,1),(4,5)],false), ([(0,4),(1,5),(2,6),(3,7),(4,5),(6,7)],true)], 154551176)
theorem s380_ok : Nat.card {f : D 10 // ∀ g ∈ s380.1, gEl 10 g • f = f} ≡ s380.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s410 : Gens × ℕ := ([([(0,4),(1,5),(2,6),(3,7),(4,5),(8,9)],false), ([(0,1),(2,3)],false)], 418739032)
theorem s410_ok : Nat.card {f : D 10 // ∀ g ∈ s410.1, gEl 10 g • f = f} ≡ s410.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s412 : Gens × ℕ := ([([(0,4),(1,5),(2,6),(3,7),(4,5),(8,9)],false), ([(2,3),(8,9)],true)], 74926452)
theorem s412_ok : Nat.card {f : D 10 // ∀ g ∈ s412.1, gEl 10 g • f = f} ≡ s412.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s422 : Gens × ℕ := ([([(0,1),(4,6),(5,7)],false), ([(0,2),(1,3),(2,3),(4,5)],true)], 872341952)
theorem s422_ok : Nat.card {f : D 10 // ∀ g ∈ s422.1, gEl 10 g • f = f} ≡ s422.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s432 : Gens × ℕ := ([([(0,2),(1,3),(2,3),(4,6),(5,7)],false), ([(0,2),(1,3),(4,5)],true)], 184237256)
theorem s432_ok : Nat.card {f : D 10 // ∀ g ∈ s432.1, gEl 10 g • f = f} ≡ s432.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

end Dedekind.M10mod64
