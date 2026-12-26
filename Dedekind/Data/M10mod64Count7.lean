import Dedekind.Split

/-! Generated file. Certified fixed-point counts modulo `2^30`. -/

namespace Dedekind.M10mod64

def s9 : Gens × ℕ := ([([(0,1)],false), ([(0,4),(1,5),(2,6),(3,7)],false), ([(0,4),(1,5),(2,7),(3,6),(8,9)],false)], 951630832)
theorem s9_ok : Nat.card {f : D 10 // ∀ g ∈ s9.1, gEl 10 g • f = f} ≡ s9.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s27 : Gens × ℕ := ([([(0,1)],false), ([(8,9)],false), ([(2,3),(4,5)],false), ([(4,5),(6,7)],true)], 566752960)
theorem s27_ok : Nat.card {f : D 10 // ∀ g ∈ s27.1, gEl 10 g • f = f} ≡ s27.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s30 : Gens × ℕ := ([([(0,1)],false), ([],true), ([(4,6),(5,7)],false), ([(4,7),(5,6)],false)], 206220744)
theorem s30_ok : Nat.card {f : D 10 // ∀ g ∈ s30.1, gEl 10 g • f = f} ≡ s30.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s62 : Gens × ℕ := ([([(0,1)],false), ([(4,5),(8,9)],false), ([(0,2),(1,3),(4,5),(6,7)],true)], 672077880)
theorem s62_ok : Nat.card {f : D 10 // ∀ g ∈ s62.1, gEl 10 g • f = f} ≡ s62.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s69 : Gens × ℕ := ([([(0,1)],false), ([(4,6),(5,7)],false), ([(2,3),(8,9)],false), ([(4,7),(5,6),(8,9)],true)], 283793288)
theorem s69_ok : Nat.card {f : D 10 // ∀ g ∈ s69.1, gEl 10 g • f = f} ≡ s69.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s128 : Gens × ℕ := ([([(0,2),(1,3)],false), ([(8,9)],true), ([(0,1),(4,5),(8,9)],false)], 1066029968)
theorem s128_ok : Nat.card {f : D 10 // ∀ g ∈ s128.1, gEl 10 g • f = f} ≡ s128.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s159 : Gens × ℕ := ([([(0,2),(1,3)],false), ([(0,4),(1,5),(2,6),(3,7),(4,7),(5,6)],true)], 876284600)
theorem s159_ok : Nat.card {f : D 10 // ∀ g ∈ s159.1, gEl 10 g • f = f} ≡ s159.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s161 : Gens × ℕ := ([([(0,2),(1,3)],false), ([(0,3),(1,2),(8,9)],false), ([(4,5),(8,9)],false), ([(4,5),(6,7)],false)], 437400260)
theorem s161_ok : Nat.card {f : D 10 // ∀ g ∈ s161.1, gEl 10 g • f = f} ≡ s161.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s162 : Gens × ℕ := ([([(0,2),(1,3)],false), ([(0,3),(1,2),(8,9)],false), ([(4,6),(5,7),(6,7),(8,9)],false)], 779679220)
theorem s162_ok : Nat.card {f : D 10 // ∀ g ∈ s162.1, gEl 10 g • f = f} ≡ s162.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s223 : Gens × ℕ := ([([(0,4),(1,5),(2,6),(3,7)],false), ([(0,1),(2,3)],true), ([(0,7),(1,6),(2,4),(3,5)],false)], 4468936)
theorem s223_ok : Nat.card {f : D 10 // ∀ g ∈ s223.1, gEl 10 g • f = f} ≡ s223.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s229 : Gens × ℕ := ([([],true), ([(0,2),(1,3),(2,3)],false), ([(0,1),(8,9)],false)], 320543120)
theorem s229_ok : Nat.card {f : D 10 // ∀ g ∈ s229.1, gEl 10 g • f = f} ≡ s229.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s232 : Gens × ℕ := ([([],true), ([(0,1),(8,9)],false), ([(0,2),(1,3),(4,5)],false)], 101400924)
theorem s232_ok : Nat.card {f : D 10 // ∀ g ∈ s232.1, gEl 10 g • f = f} ≡ s232.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s233 : Gens × ℕ := ([([],true), ([(0,1),(8,9)],false), ([(0,2),(1,3),(2,3),(4,5)],false)], 876100728)
theorem s233_ok : Nat.card {f : D 10 // ∀ g ∈ s233.1, gEl 10 g • f = f} ≡ s233.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s237 : Gens × ℕ := ([([],true), ([(0,2),(1,3),(8,9)],false), ([(0,2),(1,3),(2,3),(4,5)],false)], 394836020)
theorem s237_ok : Nat.card {f : D 10 // ∀ g ∈ s237.1, gEl 10 g • f = f} ≡ s237.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s244 : Gens × ℕ := ([([],true), ([(0,1),(4,6),(5,7)],false), ([(0,2),(1,3),(4,5)],false)], 70054160)
theorem s244_ok : Nat.card {f : D 10 // ∀ g ∈ s244.1, gEl 10 g • f = f} ≡ s244.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s250 : Gens × ℕ := ([([(0,2),(1,3),(2,3)],false), ([(0,1),(8,9)],false), ([(4,5)],true)], 590161712)
theorem s250_ok : Nat.card {f : D 10 // ∀ g ∈ s250.1, gEl 10 g • f = f} ≡ s250.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s252 : Gens × ℕ := ([([(0,2),(1,3),(2,3)],false), ([(0,1)],true), ([(0,1),(4,6),(5,7)],false)], 60426528)
theorem s252_ok : Nat.card {f : D 10 // ∀ g ∈ s252.1, gEl 10 g • f = f} ≡ s252.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s293 : Gens × ℕ := ([([(0,1),(8,9)],false), ([(0,2),(1,3),(2,3)],true), ([(4,6),(5,7)],true)], 1026832496)
theorem s293_ok : Nat.card {f : D 10 // ∀ g ∈ s293.1, gEl 10 g • f = f} ≡ s293.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s323 : Gens × ℕ := ([([(0,1),(8,9)],false), ([(4,6),(5,7)],true), ([(0,1),(4,6),(5,7),(6,7)],false)], 656786012)
theorem s323_ok : Nat.card {f : D 10 // ∀ g ∈ s323.1, gEl 10 g • f = f} ≡ s323.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s331 : Gens × ℕ := ([([(0,1),(8,9)],false), ([(0,1),(4,5)],true), ([(2,3),(4,6),(5,7),(6,7)],false)], 197033480)
theorem s331_ok : Nat.card {f : D 10 // ∀ g ∈ s331.1, gEl 10 g • f = f} ≡ s331.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s333 : Gens × ℕ := ([([(0,1),(8,9)],false), ([(0,1),(4,6),(5,7)],true), ([(2,3),(4,5)],true)], 156832344)
theorem s333_ok : Nat.card {f : D 10 // ∀ g ∈ s333.1, gEl 10 g • f = f} ≡ s333.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s367 : Gens × ℕ := ([([(0,2),(1,3)],true), ([(0,1),(4,6),(5,7),(6,7)],false)], 573154088)
theorem s367_ok : Nat.card {f : D 10 // ∀ g ∈ s367.1, gEl 10 g • f = f} ≡ s367.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s369 : Gens × ℕ := ([([(0,2),(1,3)],true), ([(0,2),(1,3),(2,3),(4,6),(5,7),(6,7)],false)], 99225472)
theorem s369_ok : Nat.card {f : D 10 // ∀ g ∈ s369.1, gEl 10 g • f = f} ≡ s369.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s395 : Gens × ℕ := ([([(0,4),(1,5),(2,6),(3,7),(4,6),(5,7),(6,7)],false), ([(0,2),(1,3),(4,5)],false)], 331996024)
theorem s395_ok : Nat.card {f : D 10 // ∀ g ∈ s395.1, gEl 10 g • f = f} ≡ s395.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s397 : Gens × ℕ := ([([(0,4),(1,5),(2,6),(3,7),(4,6),(5,7),(6,7)],false), ([(0,2),(1,3),(4,5)],true)], 299508)
theorem s397_ok : Nat.card {f : D 10 // ∀ g ∈ s397.1, gEl 10 g • f = f} ≡ s397.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s404 : Gens × ℕ := ([([(0,2),(1,3),(2,3),(8,9)],false), ([(0,2),(1,3),(4,6),(5,7),(6,7)],true)], 162873568)
theorem s404_ok : Nat.card {f : D 10 // ∀ g ∈ s404.1, gEl 10 g • f = f} ≡ s404.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s413 : Gens × ℕ := ([([(0,4),(1,5),(2,6),(3,7),(4,5)],true), ([(0,1),(2,3)],false)], 171903508)
theorem s413_ok : Nat.card {f : D 10 // ∀ g ∈ s413.1, gEl 10 g • f = f} ≡ s413.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s418 : Gens × ℕ := ([([(0,1),(4,6),(5,7)],false), ([(0,2),(1,3),(2,3),(4,5)],false)], 1027423176)
theorem s418_ok : Nat.card {f : D 10 // ∀ g ∈ s418.1, gEl 10 g • f = f} ≡ s418.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s455 : Gens × ℕ := ([([(4,5),(6,7)],true), ([(0,1),(2,3)],true), ([(2,3),(4,6),(5,7),(8,9)],true), ([(0,1),(4,7),(5,6),(8,9)],true), ([(0,2),(1,3),(6,7),(8,9)],true), ([(0,3),(1,2),(4,5),(8,9)],true)], 4586016)
theorem s455_ok : Nat.card {f : D 10 // ∀ g ∈ s455.1, gEl 10 g • f = f} ≡ s455.2 [MOD modV] :=
  card_fixed_split (sy := [none, some [(8,9)], some [(4,5),(6,7),(8,9)], some [(0,4),(1,5),(2,6),(3,7)], some [(0,4),(1,5),(2,6),(3,7),(4,5),(6,7)], some [(0,4),(1,5),(2,7),(3,6),(4,7),(5,6),(6,7)], some [(0,4),(1,5),(2,7),(3,6),(4,6),(5,7),(6,7)], none, some [(8,9)], some [(4,5),(6,7),(8,9)], some [(0,4),(1,5),(2,6),(3,7)], some [(0,4),(1,5),(2,6),(3,7),(4,5),(6,7)], some [(0,4),(1,5),(2,7),(3,6),(4,7),(5,6),(6,7)], some [(0,4),(1,5),(2,7),(3,6),(4,6),(5,7),(6,7)]]) (by native_decide)

end Dedekind.M10mod64
