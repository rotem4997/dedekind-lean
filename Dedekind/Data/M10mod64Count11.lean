import Dedekind.Split

/-! Generated file. Certified fixed-point counts modulo `2^30`. -/

namespace Dedekind.M10mod64

def s40 : Gens × ℕ := ([([(0,1)],false), ([(0,2),(1,3),(8,9)],false), ([(4,5)],true)], 630236216)
theorem s40_ok : Nat.card {f : D 10 // ∀ g ∈ s40.1, gEl 10 g • f = f} ≡ s40.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s84 : Gens × ℕ := ([([(0,1)],false), ([(4,5),(8,9)],false), ([(4,6),(5,7),(6,7)],true)], 796368272)
theorem s84_ok : Nat.card {f : D 10 // ∀ g ∈ s84.1, gEl 10 g • f = f} ≡ s84.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s89 : Gens × ℕ := ([([(0,1)],false), ([(4,6),(5,7),(8,9)],false), ([(2,3),(8,9)],true), ([(4,7),(5,6)],true)], 718482968)
theorem s89_ok : Nat.card {f : D 10 // ∀ g ∈ s89.1, gEl 10 g • f = f} ≡ s89.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s105 : Gens × ℕ := ([([(0,2),(1,3)],false), ([(8,9)],false), ([(4,6),(5,7)],false), ([(0,3),(1,2),(4,7),(5,6)],false)], 183455128)
theorem s105_ok : Nat.card {f : D 10 // ∀ g ∈ s105.1, gEl 10 g • f = f} ≡ s105.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s107 : Gens × ℕ := ([([(0,2),(1,3)],false), ([],true), ([(0,1),(8,9)],false)], 131778968)
theorem s107_ok : Nat.card {f : D 10 // ∀ g ∈ s107.1, gEl 10 g • f = f} ≡ s107.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s110 : Gens × ℕ := ([([(0,2),(1,3)],false), ([],true), ([(4,6),(5,7)],false), ([(0,3),(1,2),(4,7),(5,6)],false)], 807846112)
theorem s110_ok : Nat.card {f : D 10 // ∀ g ∈ s110.1, gEl 10 g • f = f} ≡ s110.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s113 : Gens × ℕ := ([([(0,2),(1,3)],false), ([],true), ([(4,5),(8,9)],false), ([(4,5),(6,7)],false)], 756632700)
theorem s113_ok : Nat.card {f : D 10 // ∀ g ∈ s113.1, gEl 10 g • f = f} ≡ s113.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s115 : Gens × ℕ := ([([(0,2),(1,3)],false), ([],true), ([(0,3),(1,2),(4,6),(5,7),(6,7)],false)], 156533304)
theorem s115_ok : Nat.card {f : D 10 // ∀ g ∈ s115.1, gEl 10 g • f = f} ≡ s115.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s117 : Gens × ℕ := ([([(0,2),(1,3)],false), ([(0,1),(8,9)],false), ([(4,6),(5,7)],false)], 354834972)
theorem s117_ok : Nat.card {f : D 10 // ∀ g ∈ s117.1, gEl 10 g • f = f} ≡ s117.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s121 : Gens × ℕ := ([([(0,2),(1,3)],false), ([(0,1),(8,9)],false), ([(0,1),(4,5)],true)], 610570536)
theorem s121_ok : Nat.card {f : D 10 // ∀ g ∈ s121.1, gEl 10 g • f = f} ≡ s121.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s139 : Gens × ℕ := ([([(0,2),(1,3)],false), ([(0,3),(1,2)],false), ([(4,6),(5,7)],false), ([(4,7),(5,6)],true)], 123161672)
theorem s139_ok : Nat.card {f : D 10 // ∀ g ∈ s139.1, gEl 10 g • f = f} ≡ s139.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s168 : Gens × ℕ := ([([(0,2),(1,3)],false), ([(4,6),(5,7),(6,7)],false), ([(4,5),(8,9)],false)], 539019160)
theorem s168_ok : Nat.card {f : D 10 // ∀ g ∈ s168.1, gEl 10 g • f = f} ≡ s168.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s194 : Gens × ℕ := ([([(0,4),(1,5),(2,6),(3,7)],false), ([(8,9)],false), ([(0,6),(1,7),(2,4),(3,5)],false), ([(0,7),(1,6),(2,5),(3,4)],false)], 489392460)
theorem s194_ok : Nat.card {f : D 10 // ∀ g ∈ s194.1, gEl 10 g • f = f} ≡ s194.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s205 : Gens × ℕ := ([([(0,4),(1,5),(2,6),(3,7)],false), ([(0,2),(1,3)],true), ([(0,7),(1,6),(2,5),(3,4)],false)], 14488056)
theorem s205_ok : Nat.card {f : D 10 // ∀ g ∈ s205.1, gEl 10 g • f = f} ≡ s205.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s260 : Gens × ℕ := ([([(0,2),(1,3),(2,3)],false), ([(0,1),(4,6),(5,7)],false), ([(4,7),(5,6),(8,9)],false)], 178072144)
theorem s260_ok : Nat.card {f : D 10 // ∀ g ∈ s260.1, gEl 10 g • f = f} ≡ s260.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s267 : Gens × ℕ := ([([(0,2),(1,3),(2,3)],false), ([(0,1),(4,6),(5,7),(6,7)],false)], 16275044)
theorem s267_ok : Nat.card {f : D 10 // ∀ g ∈ s267.1, gEl 10 g • f = f} ≡ s267.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s308 : Gens × ℕ := ([([(0,1),(8,9)],false), ([(0,1),(4,5)],true), ([(0,2),(1,3),(4,5),(6,7)],false)], 744001904)
theorem s308_ok : Nat.card {f : D 10 // ∀ g ∈ s308.1, gEl 10 g • f = f} ≡ s308.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s314 : Gens × ℕ := ([([(0,1),(8,9)],false), ([(0,2),(1,3),(2,3),(4,5)],true), ([(4,5),(6,7)],false)], 305805904)
theorem s314_ok : Nat.card {f : D 10 // ∀ g ∈ s314.1, gEl 10 g • f = f} ≡ s314.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s335 : Gens × ℕ := ([([(0,1),(8,9)],false), ([(4,6),(5,7),(6,7)],true), ([(0,1),(2,3),(4,6),(5,7)],false)], 863668584)
theorem s335_ok : Nat.card {f : D 10 // ∀ g ∈ s335.1, gEl 10 g • f = f} ≡ s335.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s343 : Gens × ℕ := ([([(0,1)],true), ([(0,1),(4,6),(5,7)],false), ([(0,1),(4,5),(8,9)],false)], 331088920)
theorem s343_ok : Nat.card {f : D 10 // ∀ g ∈ s343.1, gEl 10 g • f = f} ≡ s343.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s346 : Gens × ℕ := ([([(0,1)],true), ([(4,6),(5,7),(8,9)],false), ([(0,1),(2,3),(4,5)],false)], 457468352)
theorem s346_ok : Nat.card {f : D 10 // ∀ g ∈ s346.1, gEl 10 g • f = f} ≡ s346.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s353 : Gens × ℕ := ([([(0,1)],true), ([(0,1),(4,6),(5,7),(8,9)],false), ([(2,3),(4,5),(8,9)],false)], 168444344)
theorem s353_ok : Nat.card {f : D 10 // ∀ g ∈ s353.1, gEl 10 g • f = f} ≡ s353.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s371 : Gens × ℕ := ([([(0,2),(1,3)],true), ([(0,2),(1,3),(4,6),(5,7),(6,7)],false), ([(0,3),(1,2),(4,5)],false)], 176983744)
theorem s371_ok : Nat.card {f : D 10 // ∀ g ∈ s371.1, gEl 10 g • f = f} ≡ s371.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s376 : Gens × ℕ := ([([(0,4),(1,5),(2,6),(3,7),(8,9)],false), ([(0,1),(2,3)],false), ([(0,1),(4,5)],false)], 200457552)
theorem s376_ok : Nat.card {f : D 10 // ∀ g ∈ s376.1, gEl 10 g • f = f} ≡ s376.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s400 : Gens × ℕ := ([([(0,2),(1,3),(2,3),(8,9)],false), ([(0,1),(4,5)],true), ([(0,2),(1,3),(6,7)],true)], 54496192)
theorem s400_ok : Nat.card {f : D 10 // ∀ g ∈ s400.1, gEl 10 g • f = f} ≡ s400.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s420 : Gens × ℕ := ([([(0,1),(2,3)],false), ([(0,1),(4,6),(5,7)],false), ([(0,2),(1,3),(4,5)],true)], 298764584)
theorem s420_ok : Nat.card {f : D 10 // ∀ g ∈ s420.1, gEl 10 g • f = f} ≡ s420.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s430 : Gens × ℕ := ([([(0,2),(1,3),(2,3),(4,5)],false), ([(0,2),(1,3),(4,6),(5,7)],true)], 552407376)
theorem s430_ok : Nat.card {f : D 10 // ∀ g ∈ s430.1, gEl 10 g • f = f} ≡ s430.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s433 : Gens × ℕ := ([([(0,2),(1,3),(2,3),(4,6),(5,7)],false), ([(0,2),(1,3),(4,5),(8,9)],true)], 120117016)
theorem s433_ok : Nat.card {f : D 10 // ∀ g ∈ s433.1, gEl 10 g • f = f} ≡ s433.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s445 : Gens × ℕ := ([([(0,4),(1,5),(2,6),(3,7),(4,6),(5,7),(6,7),(8,9)],false), ([(0,2),(1,3),(4,5)],false)], 168748304)
theorem s445_ok : Nat.card {f : D 10 // ∀ g ∈ s445.1, gEl 10 g • f = f} ≡ s445.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

end Dedekind.M10mod64
