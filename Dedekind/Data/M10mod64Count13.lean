import Dedekind.Split

/-! Generated file. Certified fixed-point counts modulo `2^30`. -/

namespace Dedekind.M10mod64

def s22 : Gens × ℕ := ([([(0,1)],false), ([(8,9)],false), ([(2,3)],true), ([(4,5)],true)], 190772616)
theorem s22_ok : Nat.card {f : D 10 // ∀ g ∈ s22.1, gEl 10 g • f = f} ≡ s22.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s36 : Gens × ℕ := ([([(0,1)],false), ([(0,2),(1,3),(8,9)],false), ([(0,2),(1,3)],true)], 617824064)
theorem s36_ok : Nat.card {f : D 10 // ∀ g ∈ s36.1, gEl 10 g • f = f} ≡ s36.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s53 : Gens × ℕ := ([([(0,1)],false), ([(8,9)],true), ([(4,6),(5,7),(6,7)],false)], 590161712)
theorem s53_ok : Nat.card {f : D 10 // ∀ g ∈ s53.1, gEl 10 g • f = f} ≡ s53.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s60 : Gens × ℕ := ([([(0,1)],false), ([(0,2),(1,3),(8,9)],true), ([(4,6),(5,7)],true)], 684425792)
theorem s60_ok : Nat.card {f : D 10 // ∀ g ∈ s60.1, gEl 10 g • f = f} ≡ s60.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s74 : Gens × ℕ := ([([(0,1)],false), ([(2,3),(8,9)],false), ([(4,6),(5,7),(6,7)],false)], 539019160)
theorem s74_ok : Nat.card {f : D 10 // ∀ g ∈ s74.1, gEl 10 g • f = f} ≡ s74.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s97 : Gens × ℕ := ([([(0,1)],false), ([(4,5),(8,9)],true), ([(2,3),(4,6),(5,7),(8,9)],false)], 672465588)
theorem s97_ok : Nat.card {f : D 10 // ∀ g ∈ s97.1, gEl 10 g • f = f} ≡ s97.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s106 : Gens × ℕ := ([([(0,2),(1,3)],false), ([(8,9)],false), ([(0,3),(1,2),(4,6),(5,7),(6,7)],false)], 258926912)
theorem s106_ok : Nat.card {f : D 10 // ∀ g ∈ s106.1, gEl 10 g • f = f} ≡ s106.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s126 : Gens × ℕ := ([([(0,2),(1,3)],false), ([(8,9)],true), ([(0,3),(1,2)],false), ([(4,5),(8,9)],false)], 714712256)
theorem s126_ok : Nat.card {f : D 10 // ∀ g ∈ s126.1, gEl 10 g • f = f} ≡ s126.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s140 : Gens × ℕ := ([([(0,2),(1,3)],false), ([(4,6),(5,7)],false), ([(0,1),(4,7),(5,6),(8,9)],false)], 223980544)
theorem s140_ok : Nat.card {f : D 10 // ∀ g ∈ s140.1, gEl 10 g • f = f} ≡ s140.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s150 : Gens × ℕ := ([([(0,2),(1,3)],false), ([(0,1),(4,5),(8,9)],false), ([(4,5),(6,7)],true)], 813411796)
theorem s150_ok : Nat.card {f : D 10 // ∀ g ∈ s150.1, gEl 10 g • f = f} ≡ s150.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s157 : Gens × ℕ := ([([(0,2),(1,3)],false), ([(4,6),(5,7)],false), ([(0,3),(1,2)],true), ([(4,7),(5,6)],true)], 871172296)
theorem s157_ok : Nat.card {f : D 10 // ∀ g ∈ s157.1, gEl 10 g • f = f} ≡ s157.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s176 : Gens × ℕ := ([([(0,2),(1,3)],false), ([(4,5)],true), ([(0,3),(1,2),(4,6),(5,7),(6,7)],false)], 151233920)
theorem s176_ok : Nat.card {f : D 10 // ∀ g ∈ s176.1, gEl 10 g • f = f} ≡ s176.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s187 : Gens × ℕ := ([([(0,2),(1,3)],false), ([(4,6),(5,7),(6,7),(8,9)],false), ([(0,3),(1,2),(4,6),(5,7)],true)], 136754640)
theorem s187_ok : Nat.card {f : D 10 // ∀ g ∈ s187.1, gEl 10 g • f = f} ≡ s187.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s208 : Gens × ℕ := ([([(0,4),(1,5),(2,6),(3,7)],false), ([(0,5),(1,4),(2,6),(3,7)],false), ([(0,1),(2,3),(8,9)],false)], 763106792)
theorem s208_ok : Nat.card {f : D 10 // ∀ g ∈ s208.1, gEl 10 g • f = f} ≡ s208.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s230 : Gens × ℕ := ([([],true), ([(0,2),(1,3),(2,3)],false), ([(0,1),(4,6),(5,7)],false)], 60426528)
theorem s230_ok : Nat.card {f : D 10 // ∀ g ∈ s230.1, gEl 10 g • f = f} ≡ s230.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s236 : Gens × ℕ := ([([],true), ([(0,1),(8,9)],false), ([(0,1),(2,3),(4,6),(5,7),(6,7)],false)], 144962484)
theorem s236_ok : Nat.card {f : D 10 // ∀ g ∈ s236.1, gEl 10 g • f = f} ≡ s236.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s253 : Gens × ℕ := ([([(0,2),(1,3),(2,3)],false), ([(8,9)],true), ([(4,5),(8,9)],false)], 154576988)
theorem s253_ok : Nat.card {f : D 10 // ∀ g ∈ s253.1, gEl 10 g • f = f} ≡ s253.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s264 : Gens × ℕ := ([([(0,2),(1,3),(2,3)],false), ([(4,5),(8,9)],false), ([(0,1),(4,5),(6,7)],false)], 248472260)
theorem s264_ok : Nat.card {f : D 10 // ∀ g ∈ s264.1, gEl 10 g • f = f} ≡ s264.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s265 : Gens × ℕ := ([([(0,2),(1,3),(2,3)],false), ([(4,5),(8,9)],false), ([(4,5),(6,7)],true)], 941404712)
theorem s265_ok : Nat.card {f : D 10 // ∀ g ∈ s265.1, gEl 10 g • f = f} ≡ s265.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s273 : Gens × ℕ := ([([(0,4),(1,5),(2,6),(3,7),(4,5)],false), ([(0,1),(2,3)],false)], 890268660)
theorem s273_ok : Nat.card {f : D 10 // ∀ g ∈ s273.1, gEl 10 g • f = f} ≡ s273.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s284 : Gens × ℕ := ([([(0,1),(8,9)],false), ([(0,1)],true), ([(2,3),(4,5)],false), ([(0,1),(4,5),(6,7)],false)], 461115068)
theorem s284_ok : Nat.card {f : D 10 // ∀ g ∈ s284.1, gEl 10 g • f = f} ≡ s284.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s303 : Gens × ℕ := ([([(0,1),(8,9)],false), ([(4,5)],true), ([(0,2),(1,3),(2,3),(4,5),(6,7)],false)], 31480980)
theorem s303_ok : Nat.card {f : D 10 // ∀ g ∈ s303.1, gEl 10 g • f = f} ≡ s303.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s374 : Gens × ℕ := ([([(0,4),(1,5),(2,6),(3,7),(8,9)],false), ([(0,4),(1,5),(2,6),(3,7)],true), ([(0,1),(2,3),(6,7)],false)], 42721256)
theorem s374_ok : Nat.card {f : D 10 // ∀ g ∈ s374.1, gEl 10 g • f = f} ≡ s374.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s381 : Gens × ℕ := ([([(0,4),(1,5),(2,6),(3,7),(8,9)],false), ([(0,1),(4,6),(5,7)],false)], 416110012)
theorem s381_ok : Nat.card {f : D 10 // ∀ g ∈ s381.1, gEl 10 g • f = f} ≡ s381.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s387 : Gens × ℕ := ([([(0,4),(1,5),(2,6),(3,7)],true), ([(0,1),(4,5)],false), ([(0,4),(1,5),(2,6),(3,7),(4,5),(6,7)],false)], 87592504)
theorem s387_ok : Nat.card {f : D 10 // ∀ g ∈ s387.1, gEl 10 g • f = f} ≡ s387.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s389 : Gens × ℕ := ([([(0,4),(1,5),(2,6),(3,7)],true), ([(0,1),(4,6),(5,7)],false)], 56287268)
theorem s389_ok : Nat.card {f : D 10 // ∀ g ∈ s389.1, gEl 10 g • f = f} ≡ s389.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s390 : Gens × ℕ := ([([(0,4),(1,5),(2,6),(3,7)],true), ([(0,6),(1,7),(2,4),(3,5),(4,7),(5,6),(6,7),(8,9)],false)], 201552)
theorem s390_ok : Nat.card {f : D 10 // ∀ g ∈ s390.1, gEl 10 g • f = f} ≡ s390.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s402 : Gens × ℕ := ([([(0,2),(1,3),(2,3),(8,9)],false), ([(0,2),(1,3),(4,5)],true), ([(0,1),(4,5),(6,7)],false)], 146650204)
theorem s402_ok : Nat.card {f : D 10 // ∀ g ∈ s402.1, gEl 10 g • f = f} ≡ s402.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s427 : Gens × ℕ := ([([(0,2),(1,3),(2,3),(4,5)],false), ([(0,1),(4,6),(5,7),(8,9)],false)], 207118940)
theorem s427_ok : Nat.card {f : D 10 // ∀ g ∈ s427.1, gEl 10 g • f = f} ≡ s427.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s437 : Gens × ℕ := ([([(0,1),(2,3)],false), ([(0,1),(4,6),(5,7)],true), ([(0,2),(1,3),(4,5)],true)], 106086868)
theorem s437_ok : Nat.card {f : D 10 // ∀ g ∈ s437.1, gEl 10 g • f = f} ≡ s437.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

end Dedekind.M10mod64
