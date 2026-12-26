import Dedekind.Split

/-! Generated file. Certified fixed-point counts modulo `2^30`. -/

namespace Dedekind.M10mod64

def s5 : Gens × ℕ := ([([(0,1)],false), ([(0,2),(1,3)],false), ([(4,6),(5,7)],true)], 460497216)
theorem s5_ok : Nat.card {f : D 10 // ∀ g ∈ s5.1, gEl 10 g • f = f} ≡ s5.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s42 : Gens × ℕ := ([([(0,1)],false), ([(0,2),(1,3)],true), ([(4,6),(5,7)],false)], 722175424)
theorem s42_ok : Nat.card {f : D 10 // ∀ g ∈ s42.1, gEl 10 g • f = f} ≡ s42.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s46 : Gens × ℕ := ([([(0,1)],false), ([(0,4),(1,5),(2,6),(3,7)],true), ([(2,3),(6,7)],false)], 150949592)
theorem s46_ok : Nat.card {f : D 10 // ∀ g ∈ s46.1, gEl 10 g • f = f} ≡ s46.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s50 : Gens × ℕ := ([([(0,1)],false), ([(8,9)],true), ([(4,6),(5,7)],false), ([(4,7),(5,6),(8,9)],false)], 964633100)
theorem s50_ok : Nat.card {f : D 10 // ∀ g ∈ s50.1, gEl 10 g • f = f} ≡ s50.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s52 : Gens × ℕ := ([([(0,1)],false), ([(8,9)],true), ([(2,3),(8,9)],false), ([(4,5),(8,9)],false)], 655385148)
theorem s52_ok : Nat.card {f : D 10 // ∀ g ∈ s52.1, gEl 10 g • f = f} ≡ s52.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s55 : Gens × ℕ := ([([(0,1)],false), ([(8,9)],true), ([(2,3),(4,5)],false), ([(4,5),(6,7)],false)], 978533860)
theorem s55_ok : Nat.card {f : D 10 // ∀ g ∈ s55.1, gEl 10 g • f = f} ≡ s55.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s82 : Gens × ℕ := ([([(0,1)],false), ([(4,6),(5,7),(6,7)],false), ([(2,3),(4,5),(8,9)],false)], 539019160)
theorem s82_ok : Nat.card {f : D 10 // ∀ g ∈ s82.1, gEl 10 g • f = f} ≡ s82.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s90 : Gens × ℕ := ([([(0,1)],false), ([(4,6),(5,7),(8,9)],false), ([(4,6),(5,7),(6,7)],true)], 528906648)
theorem s90_ok : Nat.card {f : D 10 // ∀ g ∈ s90.1, gEl 10 g • f = f} ≡ s90.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s132 : Gens × ℕ := ([([(0,2),(1,3)],false), ([(8,9)],true), ([(0,3),(1,2),(4,5)],false), ([(4,5),(6,7),(8,9)],false)], 559875600)
theorem s132_ok : Nat.card {f : D 10 // ∀ g ∈ s132.1, gEl 10 g • f = f} ≡ s132.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s152 : Gens × ℕ := ([([(0,2),(1,3)],false), ([(0,3),(1,2)],false), ([(4,6),(5,7),(6,7)],true)], 83693960)
theorem s152_ok : Nat.card {f : D 10 // ∀ g ∈ s152.1, gEl 10 g • f = f} ≡ s152.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s153 : Gens × ℕ := ([([(0,2),(1,3)],false), ([(0,1),(4,6),(5,7),(6,7),(8,9)],false)], 98233060)
theorem s153_ok : Nat.card {f : D 10 // ∀ g ∈ s153.1, gEl 10 g • f = f} ≡ s153.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s155 : Gens × ℕ := ([([(0,2),(1,3)],false), ([(0,4),(1,5),(2,6),(3,7),(4,7),(5,6)],false)], 278714668)
theorem s155_ok : Nat.card {f : D 10 // ∀ g ∈ s155.1, gEl 10 g • f = f} ≡ s155.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s177 : Gens × ℕ := ([([(0,2),(1,3)],false), ([(4,6),(5,7),(8,9)],false), ([(4,6),(5,7),(6,7)],true)], 212788148)
theorem s177_ok : Nat.card {f : D 10 // ∀ g ∈ s177.1, gEl 10 g • f = f} ≡ s177.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s186 : Gens × ℕ := ([([(0,2),(1,3)],false), ([(4,6),(5,7),(6,7),(8,9)],false), ([(0,3),(1,2),(4,6),(5,7)],false)], 156264352)
theorem s186_ok : Nat.card {f : D 10 // ∀ g ∈ s186.1, gEl 10 g • f = f} ≡ s186.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s190 : Gens × ℕ := ([([(0,2),(1,3)],false), ([(4,6),(5,7),(6,7)],true), ([(0,3),(1,2),(4,6),(5,7),(8,9)],false)], 126891772)
theorem s190_ok : Nat.card {f : D 10 // ∀ g ∈ s190.1, gEl 10 g • f = f} ≡ s190.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s198 : Gens × ℕ := ([([(0,4),(1,5),(2,6),(3,7)],false), ([],true), ([(0,6),(1,7),(2,4),(3,5)],false), ([(0,7),(1,6),(2,5),(3,4)],false)], 11359696)
theorem s198_ok : Nat.card {f : D 10 // ∀ g ∈ s198.1, gEl 10 g • f = f} ≡ s198.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s201 : Gens × ℕ := ([([(0,4),(1,5),(2,6),(3,7)],false), ([(0,1),(8,9)],false), ([(0,4),(1,5),(2,7),(3,6),(4,5)],false)], 1033764052)
theorem s201_ok : Nat.card {f : D 10 // ∀ g ∈ s201.1, gEl 10 g • f = f} ≡ s201.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s216 : Gens × ℕ := ([([(0,4),(1,5),(2,6),(3,7)],false), ([(0,5),(1,4),(2,6),(3,7),(8,9)],false), ([(0,6),(1,7),(2,4),(3,5),(8,9)],false)], 436628620)
theorem s216_ok : Nat.card {f : D 10 // ∀ g ∈ s216.1, gEl 10 g • f = f} ≡ s216.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s220 : Gens × ℕ := ([([(0,4),(1,5),(2,6),(3,7)],false), ([(0,1),(2,3),(8,9)],false), ([(0,6),(1,7),(2,5),(3,4),(4,5),(6,7)],false)], 130584576)
theorem s220_ok : Nat.card {f : D 10 // ∀ g ∈ s220.1, gEl 10 g • f = f} ≡ s220.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s221 : Gens × ℕ := ([([(0,4),(1,5),(2,6),(3,7)],false), ([(0,1),(2,3),(8,9)],false), ([(0,7),(1,6),(2,4),(3,5)],false)], 220985048)
theorem s221_ok : Nat.card {f : D 10 // ∀ g ∈ s221.1, gEl 10 g • f = f} ≡ s221.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s239 : Gens × ℕ := ([([],true), ([(0,2),(1,3),(8,9)],false), ([(0,3),(1,2),(4,5)],false), ([(0,2),(1,3),(4,5),(6,7)],false)], 208077480)
theorem s239_ok : Nat.card {f : D 10 // ∀ g ∈ s239.1, gEl 10 g • f = f} ≡ s239.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s243 : Gens × ℕ := ([([],true), ([(0,1),(2,3)],false), ([(0,2),(1,3),(2,3),(4,6),(5,7),(6,7)],false)], 94404136)
theorem s243_ok : Nat.card {f : D 10 // ∀ g ∈ s243.1, gEl 10 g • f = f} ≡ s243.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s300 : Gens × ℕ := ([([(0,1),(8,9)],false), ([(0,2),(1,3),(4,5)],false), ([(0,2),(1,3),(6,7)],true)], 122016172)
theorem s300_ok : Nat.card {f : D 10 // ∀ g ∈ s300.1, gEl 10 g • f = f} ≡ s300.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s311 : Gens × ℕ := ([([(0,1),(8,9)],false), ([(0,2),(1,3),(4,5)],true), ([(0,1),(4,5),(6,7)],false)], 174736328)
theorem s311_ok : Nat.card {f : D 10 // ∀ g ∈ s311.1, gEl 10 g • f = f} ≡ s311.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s394 : Gens × ℕ := ([([(0,4),(1,5),(2,6),(3,7),(4,6),(5,7),(6,7)],false), ([(0,4),(1,5),(2,6),(3,7),(4,7),(5,6),(6,7)],true)], 299556)
theorem s394_ok : Nat.card {f : D 10 // ∀ g ∈ s394.1, gEl 10 g • f = f} ≡ s394.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s401 : Gens × ℕ := ([([(0,2),(1,3),(2,3),(8,9)],false), ([(0,2),(1,3),(4,6),(5,7),(6,7)],false)], 820762372)
theorem s401_ok : Nat.card {f : D 10 // ∀ g ∈ s401.1, gEl 10 g • f = f} ≡ s401.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s425 : Gens × ℕ := ([([(0,2),(1,3),(4,6),(5,7)],false), ([(0,2),(1,3),(2,3),(4,5)],true)], 7374480)
theorem s425_ok : Nat.card {f : D 10 // ∀ g ∈ s425.1, gEl 10 g • f = f} ≡ s425.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s431 : Gens × ℕ := ([([(0,2),(1,3),(2,3),(4,6),(5,7)],false), ([(0,2),(1,3),(4,5),(8,9)],false)], 672541616)
theorem s431_ok : Nat.card {f : D 10 // ∀ g ∈ s431.1, gEl 10 g • f = f} ≡ s431.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s438 : Gens × ℕ := ([([(0,1),(4,6),(5,7)],true), ([(0,2),(1,3),(4,6),(5,7),(6,7),(8,9)],false)], 76046600)
theorem s438_ok : Nat.card {f : D 10 // ∀ g ∈ s438.1, gEl 10 g • f = f} ≡ s438.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s449 : Gens × ℕ := ([([(0,4),(1,5),(2,6),(3,7),(4,6),(5,7),(6,7)],true), ([(0,6),(1,7),(2,4),(3,5),(4,5),(6,7)],false)], 653724)
theorem s449_ok : Nat.card {f : D 10 // ∀ g ∈ s449.1, gEl 10 g • f = f} ≡ s449.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

end Dedekind.M10mod64
