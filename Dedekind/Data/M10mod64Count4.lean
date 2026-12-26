import Dedekind.Split

/-! Generated file. Certified fixed-point counts modulo `2^30`. -/

namespace Dedekind.M10mod64

def s2 : Gens × ℕ := ([([(0,1)],false), ([(0,2),(1,3)],false), ([(8,9)],true)], 191953064)
theorem s2_ok : Nat.card {f : D 10 // ∀ g ∈ s2.1, gEl 10 g • f = f} ≡ s2.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s10 : Gens × ℕ := ([([(0,1)],false), ([(0,4),(1,5),(2,6),(3,7)],false), ([(0,4),(1,5),(2,7),(3,6)],true)], 7868800)
theorem s10_ok : Nat.card {f : D 10 // ∀ g ∈ s10.1, gEl 10 g • f = f} ≡ s10.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s32 : Gens × ℕ := ([([(0,1)],false), ([],true), ([(2,3),(8,9)],false), ([(4,5),(8,9)],false)], 54871552)
theorem s32_ok : Nat.card {f : D 10 // ∀ g ∈ s32.1, gEl 10 g • f = f} ≡ s32.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s158 : Gens × ℕ := ([([(0,2),(1,3)],false), ([(0,4),(1,5),(2,6),(3,7),(4,7),(5,6),(8,9)],false)], 755192356)
theorem s158_ok : Nat.card {f : D 10 // ∀ g ∈ s158.1, gEl 10 g • f = f} ≡ s158.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s179 : Gens × ℕ := ([([(0,2),(1,3)],false), ([(4,6),(5,7),(8,9)],false), ([(0,3),(1,2),(4,6),(5,7),(6,7)],false)], 997355328)
theorem s179_ok : Nat.card {f : D 10 // ∀ g ∈ s179.1, gEl 10 g • f = f} ≡ s179.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s188 : Gens × ℕ := ([([(0,2),(1,3)],false), ([(4,6),(5,7),(6,7)],true), ([(0,3),(1,2),(4,5)],false)], 1065551416)
theorem s188_ok : Nat.card {f : D 10 // ∀ g ∈ s188.1, gEl 10 g • f = f} ≡ s188.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s192 : Gens × ℕ := ([([(0,2),(1,3)],false), ([(4,5),(8,9)],true), ([(0,3),(1,2),(4,6),(5,7)],true)], 64783960)
theorem s192_ok : Nat.card {f : D 10 // ∀ g ∈ s192.1, gEl 10 g • f = f} ≡ s192.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s261 : Gens × ℕ := ([([(0,2),(1,3),(2,3)],false), ([(0,1),(4,6),(5,7)],false), ([(4,7),(5,6)],true)], 959496776)
theorem s261_ok : Nat.card {f : D 10 // ∀ g ∈ s261.1, gEl 10 g • f = f} ≡ s261.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s263 : Gens × ℕ := ([([(0,2),(1,3),(2,3)],false), ([(4,5),(8,9)],false), ([(4,5),(6,7)],false)], 248472260)
theorem s263_ok : Nat.card {f : D 10 // ∀ g ∈ s263.1, gEl 10 g • f = f} ≡ s263.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s268 : Gens × ℕ := ([([(0,2),(1,3),(2,3)],false), ([(0,1),(4,5),(8,9)],false), ([(4,5),(6,7)],true)], 941404712)
theorem s268_ok : Nat.card {f : D 10 // ∀ g ∈ s268.1, gEl 10 g • f = f} ≡ s268.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s274 : Gens × ℕ := ([([(0,4),(1,5),(2,6),(3,7),(4,5)],false), ([(2,3),(8,9)],false)], 396011104)
theorem s274_ok : Nat.card {f : D 10 // ∀ g ∈ s274.1, gEl 10 g • f = f} ≡ s274.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s276 : Gens × ℕ := ([([(0,4),(1,5),(2,6),(3,7),(4,5)],false), ([(0,1),(2,3),(8,9)],false)], 892123572)
theorem s276_ok : Nat.card {f : D 10 // ∀ g ∈ s276.1, gEl 10 g • f = f} ≡ s276.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s281 : Gens × ℕ := ([([(0,1),(8,9)],false), ([(0,1)],true), ([(0,2),(1,3),(2,3),(4,5)],false)], 978014656)
theorem s281_ok : Nat.card {f : D 10 // ∀ g ∈ s281.1, gEl 10 g • f = f} ≡ s281.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s306 : Gens × ℕ := ([([(0,1),(8,9)],false), ([(0,1),(2,3)],false), ([(0,1),(4,6),(5,7),(6,7)],false)], 289488516)
theorem s306_ok : Nat.card {f : D 10 // ∀ g ∈ s306.1, gEl 10 g • f = f} ≡ s306.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s317 : Gens × ℕ := ([([(0,1),(8,9)],false), ([(0,1),(4,6),(5,7)],false), ([(0,1),(4,5)],true)], 270032100)
theorem s317_ok : Nat.card {f : D 10 // ∀ g ∈ s317.1, gEl 10 g • f = f} ≡ s317.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s319 : Gens × ℕ := ([([(0,1),(8,9)],false), ([(0,1),(4,6),(5,7)],false), ([(2,3),(4,5)],true)], 287221248)
theorem s319_ok : Nat.card {f : D 10 // ∀ g ∈ s319.1, gEl 10 g • f = f} ≡ s319.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s332 : Gens × ℕ := ([([(0,1),(8,9)],false), ([(0,1),(4,6),(5,7)],true), ([(2,3),(4,6),(5,7),(6,7)],false)], 240172136)
theorem s332_ok : Nat.card {f : D 10 // ∀ g ∈ s332.1, gEl 10 g • f = f} ≡ s332.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s366 : Gens × ℕ := ([([(0,2),(1,3)],true), ([(0,1),(4,6),(5,7)],false), ([(0,2),(1,3),(4,7),(5,6)],false)], 189224360)
theorem s366_ok : Nat.card {f : D 10 // ∀ g ∈ s366.1, gEl 10 g • f = f} ≡ s366.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s368 : Gens × ℕ := ([([(0,2),(1,3)],true), ([(0,1),(4,5),(8,9)],false), ([(0,2),(1,3),(4,5),(6,7)],false)], 169541540)
theorem s368_ok : Nat.card {f : D 10 // ∀ g ∈ s368.1, gEl 10 g • f = f} ≡ s368.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s373 : Gens × ℕ := ([([(0,2),(1,3)],true), ([(4,6),(5,7),(6,7),(8,9)],true), ([(4,7),(5,6),(6,7),(8,9)],true), ([(0,1),(2,3),(6,7),(8,9)],false), ([(0,1),(2,3),(4,5),(8,9)],false)], 30090720)
theorem s373_ok : Nat.card {f : D 10 // ∀ g ∈ s373.1, gEl 10 g • f = f} ≡ s373.2 [MOD modV] :=
  card_fixed_split (sy := [none, some [(8,9)], some [(6,7)], some [(6,7),(8,9)], some [(4,6),(5,7)]]) (by native_decide)

def s378 : Gens × ℕ := ([([(0,4),(1,5),(2,6),(3,7),(8,9)],false), ([(0,1),(2,3)],false), ([(0,2),(1,3),(2,3),(4,6),(5,7),(6,7)],false)], 800740704)
theorem s378_ok : Nat.card {f : D 10 // ∀ g ∈ s378.1, gEl 10 g • f = f} ≡ s378.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s383 : Gens × ℕ := ([([(0,4),(1,5),(2,6),(3,7),(8,9)],false), ([(0,4),(1,5),(2,6),(3,7),(4,5),(6,7)],false), ([(0,6),(1,7),(2,5),(3,4),(4,5),(6,7)],false)], 78955176)
theorem s383_ok : Nat.card {f : D 10 // ∀ g ∈ s383.1, gEl 10 g • f = f} ≡ s383.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s385 : Gens × ℕ := ([([(0,4),(1,5),(2,6),(3,7)],true), ([(0,1),(2,3)],false), ([(0,1),(4,5)],false)], 527696088)
theorem s385_ok : Nat.card {f : D 10 // ∀ g ∈ s385.1, gEl 10 g • f = f} ≡ s385.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s416 : Gens × ℕ := ([([(0,1),(2,3)],false), ([(0,4),(1,5),(2,6),(3,7),(4,6),(5,7),(6,7)],true)], 88296352)
theorem s416_ok : Nat.card {f : D 10 // ∀ g ∈ s416.1, gEl 10 g • f = f} ≡ s416.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s417 : Gens × ℕ := ([([(0,1),(2,3)],false), ([(0,1),(4,6),(5,7)],false), ([(0,2),(1,3),(4,5)],false)], 811945300)
theorem s417_ok : Nat.card {f : D 10 // ∀ g ∈ s417.1, gEl 10 g • f = f} ≡ s417.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s424 : Gens × ℕ := ([([(0,2),(1,3),(4,6),(5,7)],false), ([(0,2),(1,3),(2,3),(4,5),(8,9)],false)], 336478760)
theorem s424_ok : Nat.card {f : D 10 // ∀ g ∈ s424.1, gEl 10 g • f = f} ≡ s424.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s426 : Gens × ℕ := ([([(0,2),(1,3),(4,6),(5,7)],false), ([(0,2),(1,3),(2,3),(4,5),(8,9)],true)], 780542512)
theorem s426_ok : Nat.card {f : D 10 // ∀ g ∈ s426.1, gEl 10 g • f = f} ≡ s426.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

def s447 : Gens × ℕ := ([([(0,4),(1,5),(2,6),(3,7),(4,6),(5,7),(6,7),(8,9)],false), ([(0,6),(1,7),(2,4),(3,5),(4,5),(6,7)],true)], 226368)
theorem s447_ok : Nat.card {f : D 10 // ∀ g ∈ s447.1, gEl 10 g • f = f} ≡ s447.2 [MOD modV] :=
  card_fixed_split (sy := []) (by native_decide)

end Dedekind.M10mod64
