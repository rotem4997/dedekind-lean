import Dedekind.Dual

/-! Generated file. Certified fixed-point counts. -/

namespace Dedekind.M10mod32

def r3 : Gens × ℕ := ([([(4,5)],false), ([(2,3)],true), ([(8,9)],false), ([(6,7)],false), ([(6,8),(7,9)],false), ([(6,9),(7,8)],false)], 66088412976)
theorem r3_ok : Nat.card {f : D 10 // ∀ g ∈ r3.1, gEl 10 g • f = f} = r3.2 :=
  card_fixed_dual (sy := [some [(0,1)], some [(2,3)], some [(0,1)], none, some [(0,1)], some [(2,3)], some [(0,1)]]) (piv := pivHigh) (by native_decide)

def r5 : Gens × ℕ := ([([(8,9)],false), ([(6,7)],false), ([(6,8),(7,9)],false), ([(6,9),(7,8)],false), ([(4,5)],true), ([(2,3)],true)], 1228318812)
theorem r5_ok : Nat.card {f : D 10 // ∀ g ∈ r5.1, gEl 10 g • f = f} = r5.2 :=
  card_fixed_dual (sy := [some [(4,5)], some [(0,1)], some [(4,5)], some [(2,4),(3,5)], some [(0,1)], some [(2,3)], some [(0,1)], none, some [(0,1)], some [(2,3)], some [(0,1)], some [(3,5),(2,4)], some [(4,5)], some [(0,1)], some [(4,5)]]) (piv := pivHigh) (by native_decide)

def r6 : Gens × ℕ := ([([(4,5)],true), ([(0,1),(2,3)],true), ([(8,9)],false), ([(6,7)],false), ([(6,8),(7,9)],false), ([(6,9),(7,8)],false)], 140139360)
theorem r6_ok : Nat.card {f : D 10 // ∀ g ∈ r6.1, gEl 10 g • f = f} = r6.2 :=
  card_fixed_dual (sy := [some [(4,5)], some [(0,1)], some [(4,5)], some [(0,3),(1,2)], some [(0,1)], some [(4,5)], some [(0,1)], none, some [(0,1)], some [(4,5)], some [(0,1)], some [(1,2),(0,3)], some [(4,5)], some [(0,1)], some [(4,5)]]) (piv := pivHigh) (by native_decide)

def r8 : Gens × ℕ := ([([(4,5)],false), ([(2,3)],false), ([(2,4),(3,5)],false), ([(2,5),(3,4)],false), ([(0,1),(6,7),(8,9)],false), ([(0,1),(6,9),(7,8)],false)], 137617025616)
theorem r8_ok : Nat.card {f : D 10 // ∀ g ∈ r8.1, gEl 10 g • f = f} = r8.2 :=
  card_fixed_dual (sy := [some [(0,1)], some [(7,9)], some [(0,1)], none, some [(0,1)], some [(7,9)], some [(0,1)]]) (piv := pivHigh) (by native_decide)

def r21 : Gens × ℕ := ([([],true), ([(4,5)],false), ([(8,9)],false), ([(6,7)],false), ([(2,3),(6,8),(7,9)],false), ([(2,3),(6,9),(7,8)],false)], 3179260716)
theorem r21_ok : Nat.card {f : D 10 // ∀ g ∈ r21.1, gEl 10 g • f = f} = r21.2 :=
  card_fixed_dual (sy := [some [(0,1)], some [(2,3)], some [(0,1)], none, some [(0,1)], some [(2,3)], some [(0,1)]]) (piv := pivHigh) (by native_decide)

def r33 : Gens × ℕ := ([([(4,5)],false), ([(0,1)],true), ([(8,9)],false), ([(6,7)],false), ([(2,3),(6,8),(7,9)],true), ([(2,3),(6,9),(7,8)],true)], 621063864)
theorem r33_ok : Nat.card {f : D 10 // ∀ g ∈ r33.1, gEl 10 g • f = f} = r33.2 :=
  card_fixed_dual (sy := [some [(2,3)], some [(0,1)], some [(2,3)], none, some [(2,3)], some [(0,1)], some [(2,3)]]) (piv := pivHigh) (by native_decide)

def r34 : Gens × ℕ := ([([(0,1)],false), ([(4,5)],false), ([(2,3)],false), ([(2,4),(3,5),(6,8),(7,9),(8,9)],false), ([(2,4),(3,5),(6,9),(7,8),(8,9)],false), ([(2,5),(3,4),(6,8),(7,9),(8,9)],false), ([(2,5),(3,4),(6,9),(7,8),(8,9)],false)], 109685663856)
theorem r34_ok : Nat.card {f : D 10 // ∀ g ∈ r34.1, gEl 10 g • f = f} = r34.2 :=
  card_fixed_dual (sy := [some [(8,9)], some [(2,5),(3,4)], some [(8,9)], none, some [(8,9)], some [(3,4),(2,5)], some [(8,9)]]) (piv := pivHigh) (by native_decide)

def r86 : Gens × ℕ := ([([(4,5)],false), ([(2,3)],false), ([(0,1),(6,8),(7,9),(8,9)],false), ([(0,1),(6,9),(7,8),(8,9)],false), ([(2,4),(3,5),(6,8),(7,9)],false), ([(2,4),(3,5),(6,9),(7,8)],false), ([(2,5),(3,4),(6,8),(7,9)],false), ([(2,5),(3,4),(6,9),(7,8)],false)], 3557519808)
theorem r86_ok : Nat.card {f : D 10 // ∀ g ∈ r86.1, gEl 10 g • f = f} = r86.2 :=
  card_fixed_dual (sy := [some [(0,1)], some [(8,9)], some [(0,1)], none, some [(0,1)], some [(8,9)], some [(0,1)]]) (piv := pivHigh) (by native_decide)

def r113 : Gens × ℕ := ([([],true), ([(6,8),(7,9)],false), ([(6,9),(7,8)],false), ([(4,5),(8,9)],false), ([(4,5),(6,7)],false), ([(2,3),(8,9)],false), ([(2,3),(6,7)],false)], 219898512)
theorem r113_ok : Nat.card {f : D 10 // ∀ g ∈ r113.1, gEl 10 g • f = f} = r113.2 :=
  card_fixed_dual (sy := [some [(8,9)], some [(0,1)], some [(4,5)], some [(2,4),(3,5)], some [(0,1)], some [(2,3)], some [(0,1)], none, some [(0,1)], some [(2,3)], some [(0,1)], some [(3,5),(2,4)], some [(4,5)], some [(0,1)], some [(8,9)]]) (piv := pivHigh) (by native_decide)

def r173 : Gens × ℕ := ([([(0,1)],false), ([(6,7),(8,9)],false), ([(2,3),(4,5)],false), ([(2,6),(3,7),(4,8),(5,9)],false), ([(2,7),(3,6),(4,9),(5,8)],false), ([(2,8),(3,9),(4,7),(5,6)],false), ([(2,9),(3,8),(4,6),(5,7)],false)], 23196920)
theorem r173_ok : Nat.card {f : D 10 // ∀ g ∈ r173.1, gEl 10 g • f = f} = r173.2 :=
  card_fixed_dual (sy := [some [(2,3),(6,7)], some [(2,4),(3,5),(6,7)], some [(4,5),(6,7)], none, some [(6,7),(4,5)], some [(6,7),(3,5),(2,4)], some [(6,7),(2,3)]]) (piv := pivHigh) (by native_decide)

def r181 : Gens × ℕ := ([([(2,6),(3,7),(4,8),(5,9)],false), ([(2,4),(3,5),(4,5)],true)], 66660)
theorem r181_ok : Nat.card {f : D 10 // ∀ g ∈ r181.1, gEl 10 g • f = f} = r181.2 :=
  card_fixed_dual (sy := [none]) (piv := pivHigh) (by native_decide)

def r190 : Gens × ℕ := ([([(2,6),(3,7),(4,8),(5,9)],false), ([(2,7),(3,6),(4,9),(5,8)],false), ([(2,8),(3,9),(4,7),(5,6)],false), ([(2,9),(3,8),(4,6),(5,7)],false), ([(4,5),(6,8),(7,9)],false), ([(4,5),(6,9),(7,8)],false), ([(2,3),(6,8),(7,9)],false), ([(2,3),(6,9),(7,8)],false), ([(2,4),(3,5),(8,9)],false), ([(2,4),(3,5),(6,7)],false), ([(2,5),(3,4),(8,9)],false), ([(2,5),(3,4),(6,7)],false)], 36700048)
theorem r190_ok : Nat.card {f : D 10 // ∀ g ∈ r190.1, gEl 10 g • f = f} = r190.2 :=
  card_fixed_dual (sy := [some [(0,1)], some [(2,3),(6,7)], some [(0,1)], none, some [(0,1)], some [(6,7),(2,3)], some [(0,1)]]) (piv := pivHigh) (by native_decide)

def r194 : Gens × ℕ := ([([(2,6),(3,7),(4,8),(5,9)],false), ([(2,7),(3,6),(4,9),(5,8)],false), ([(2,8),(3,9),(4,6),(5,7)],false), ([(2,9),(3,8),(4,7),(5,6)],false), ([(0,1),(4,5),(6,8),(7,9),(8,9)],false), ([(0,1),(4,5),(6,9),(7,8),(8,9)],false), ([(0,1),(2,3),(6,8),(7,9),(8,9)],false), ([(0,1),(2,3),(6,9),(7,8),(8,9)],false), ([(0,1),(2,4),(3,5),(4,5),(8,9)],false), ([(0,1),(2,4),(3,5),(4,5),(6,7)],false), ([(0,1),(2,5),(3,4),(4,5),(8,9)],false), ([(0,1),(2,5),(3,4),(4,5),(6,7)],false)], 2045460)
theorem r194_ok : Nat.card {f : D 10 // ∀ g ∈ r194.1, gEl 10 g • f = f} = r194.2 :=
  card_fixed_dual (sy := [some [(0,1)], some [(2,3),(6,7)], some [(0,1)], none, some [(0,1)], some [(6,7),(2,3)], some [(0,1)]]) (piv := pivHigh) (by native_decide)

def r198 : Gens × ℕ := ([([(2,6),(3,7),(4,8),(5,9)],false), ([(2,7),(3,6),(4,9),(5,8)],false), ([(2,8),(3,9),(4,7),(5,6)],false), ([(2,9),(3,8),(4,6),(5,7)],false), ([(0,1),(4,5),(6,8),(7,9)],false), ([(0,1),(4,5),(6,9),(7,8)],false), ([(0,1),(2,3),(6,8),(7,9)],false), ([(0,1),(2,3),(6,9),(7,8)],false), ([(0,1),(2,4),(3,5),(8,9)],false), ([(0,1),(2,4),(3,5),(6,7)],false), ([(0,1),(2,5),(3,4),(8,9)],false), ([(0,1),(2,5),(3,4),(6,7)],false)], 2098512)
theorem r198_ok : Nat.card {f : D 10 // ∀ g ∈ r198.1, gEl 10 g • f = f} = r198.2 :=
  card_fixed_dual (sy := [some [(0,1)], some [(4,5),(6,7)], some [(0,1)], none, some [(0,1)], some [(6,7),(4,5)], some [(0,1)]]) (piv := pivHigh) (by native_decide)

def r233 : Gens × ℕ := ([([(2,4),(3,5),(4,5)],false), ([(2,5),(3,4),(4,5)],false), ([(0,1),(6,8),(7,9),(8,9)],false), ([(0,1),(6,9),(7,8),(8,9)],false), ([(0,1),(4,5)],false), ([(0,1),(2,3)],false)], 188791008)
theorem r233_ok : Nat.card {f : D 10 // ∀ g ∈ r233.1, gEl 10 g • f = f} = r233.2 :=
  card_fixed_dual (sy := [some [(4,5)], some [(8,9)], some [(0,1)], none, some [(0,1)], some [(8,9)], some [(4,5)]]) (piv := pivHigh) (by native_decide)

def r237 : Gens × ℕ := ([([(8,9)],true), ([(6,7)],true), ([(6,8),(7,9)],true), ([(6,9),(7,8)],true), ([(2,3),(4,5)],true), ([(0,1),(2,3)],true)], 1883980)
theorem r237_ok : Nat.card {f : D 10 // ∀ g ∈ r237.1, gEl 10 g • f = f} = r237.2 :=
  card_fixed_dual (sy := [some [(0,1)], some [(8,9)], some [(0,1)], some [(0,4),(1,5)], some [(8,9)], some [(4,5)], some [(8,9)], none, some [(8,9)], some [(4,5)], some [(8,9)], some [(1,5),(0,4)], some [(0,1)], some [(8,9)], some [(0,1)]]) (piv := pivHigh) (by native_decide)

def r261 : Gens × ℕ := ([([(2,4),(3,5),(4,5)],false), ([(0,1),(2,3),(6,8),(7,9)],false), ([(0,1),(6,7)],true)], 261572)
theorem r261_ok : Nat.card {f : D 10 // ∀ g ∈ r261.1, gEl 10 g • f = f} = r261.2 :=
  card_fixed_dual (sy := [none]) (piv := pivHigh) (by native_decide)

def r268 : Gens × ℕ := ([([(4,5)],true), ([(0,1),(2,3)],true), ([(8,9)],true), ([(6,7)],true), ([(2,3),(6,8),(7,9)],true), ([(2,3),(6,9),(7,8)],true)], 3392412)
theorem r268_ok : Nat.card {f : D 10 // ∀ g ∈ r268.1, gEl 10 g • f = f} = r268.2 :=
  card_fixed_dual (sy := [some [(8,9)], some [(0,1)], some [(8,9)], none, some [(8,9)], some [(0,1)], some [(8,9)]]) (piv := pivHigh) (by native_decide)

def r278 : Gens × ℕ := ([([(0,1),(2,3)],false), ([(2,4),(3,5),(6,8),(7,9)],false), ([(2,4),(3,5),(6,7)],true)], 1225344)
theorem r278_ok : Nat.card {f : D 10 // ∀ g ∈ r278.1, gEl 10 g • f = f} = r278.2 :=
  card_fixed_dual (sy := [none]) (piv := pivHigh) (by native_decide)

def r283 : Gens × ℕ := ([([(2,3)],true), ([(2,3),(6,8),(7,9)],false), ([(2,4),(3,5),(6,7)],false)], 3087624)
theorem r283_ok : Nat.card {f : D 10 // ∀ g ∈ r283.1, gEl 10 g • f = f} = r283.2 :=
  card_fixed_dual (sy := [none]) (piv := pivHigh) (by native_decide)

def r308 : Gens × ℕ := ([([(2,4),(3,5)],true), ([(2,4),(3,5),(6,8),(7,9)],false), ([(2,4),(3,5),(4,5),(6,7)],false)], 427740)
theorem r308_ok : Nat.card {f : D 10 // ∀ g ∈ r308.1, gEl 10 g • f = f} = r308.2 :=
  card_fixed_dual (sy := [none]) (piv := pivHigh) (by native_decide)

def r315 : Gens × ℕ := ([([(6,7),(8,9)],true), ([(4,5),(8,9)],true), ([(2,3),(8,9)],true), ([(0,1),(8,9)],true), ([(0,2),(1,3),(4,6),(5,7),(8,9)],false), ([(0,2),(1,3),(4,7),(5,6),(8,9)],false), ([(0,3),(1,2),(4,6),(5,7),(8,9)],false), ([(0,3),(1,2),(4,7),(5,6),(8,9)],false)], 2921216)
theorem r315_ok : Nat.card {f : D 10 // ∀ g ∈ r315.1, gEl 10 g • f = f} = r315.2 :=
  card_fixed_dual (sy := [some [(8,9)], some [(0,1)], some [(8,9)], some [(4,7),(5,6)], some [(4,5)], some [(8,9)], some [(4,5)], some [(0,7),(1,6),(2,5),(3,4)], some [(0,1)], some [(8,9)], some [(0,1)], some [(4,7),(5,6)], some [(0,1)], some [(8,9)], some [(2,3)], none, some [(2,3)], some [(8,9)], some [(0,1)], some [(5,6),(4,7)], some [(0,1)], some [(8,9)], some [(0,1)], some [(3,4),(2,5),(1,6),(0,7)], some [(4,5)], some [(8,9)], some [(4,5)], some [(5,6),(4,7)], some [(8,9)], some [(0,1)], some [(8,9)]]) (piv := pivHigh) (by native_decide)

def r340 : Gens × ℕ := ([([(2,4),(3,5),(4,5)],true), ([(0,1),(2,3),(6,7)],false), ([(0,1),(2,4),(3,5),(6,8),(7,9)],false)], 232896)
theorem r340_ok : Nat.card {f : D 10 // ∀ g ∈ r340.1, gEl 10 g • f = f} = r340.2 :=
  card_fixed_dual (sy := [none]) (piv := pivHigh) (by native_decide)

def r362 : Gens × ℕ := ([([(0,1)],false), ([(0,2),(1,3),(4,6),(5,7)],false), ([(8,9)],false), ([(4,5)],false)], 20776967112)
theorem r362_ok : Nat.card {f : D 10 // ∀ g ∈ r362.1, gEl 10 g • f = f} = r362.2 :=
  card_fixed_dual (sy := [some [(0,1),(2,3)], some [(0,4),(1,5),(2,6),(3,7)], none, some [(3,7),(2,6),(1,5),(0,4)], some [(2,3),(0,1)]]) (piv := pivHigh) (by native_decide)

def r373 : Gens × ℕ := ([([(2,3)],false), ([(0,1),(2,4),(3,5)],false), ([(6,8),(7,9)],false), ([(2,4),(3,5),(6,7)],false)], 388200004)
theorem r373_ok : Nat.card {f : D 10 // ∀ g ∈ r373.1, gEl 10 g • f = f} = r373.2 :=
  card_fixed_dual (sy := [some [(2,3),(4,5),(6,7),(8,9)], some [(0,1)], none, some [(0,1)], some [(8,9),(6,7),(4,5),(2,3)]]) (piv := pivHigh) (by native_decide)

def r379 : Gens × ℕ := ([([(2,3)],false), ([(2,6),(3,7),(4,8),(5,9),(6,8),(7,9)],true)], 5521752)
theorem r379_ok : Nat.card {f : D 10 // ∀ g ∈ r379.1, gEl 10 g • f = f} = r379.2 :=
  card_fixed_dual (sy := [some [(2,3),(4,5),(6,7),(8,9)], some [(0,1)], none, some [(0,1)], some [(8,9),(6,7),(4,5),(2,3)]]) (piv := pivHigh) (by native_decide)

def r384 : Gens × ℕ := ([([(2,4),(3,5)],false), ([(2,6),(3,7),(4,8),(5,9)],false), ([(2,7),(3,6),(4,8),(5,9)],true)], 27588)
theorem r384_ok : Nat.card {f : D 10 // ∀ g ∈ r384.1, gEl 10 g • f = f} = r384.2 :=
  card_fixed_dual (sy := [some [(2,3),(4,5),(6,7),(8,9)], some [(0,1)], none, some [(0,1)], some [(8,9),(6,7),(4,5),(2,3)]]) (piv := pivHigh) (by native_decide)

def r417 : Gens × ℕ := ([([(2,6),(3,7),(4,8),(5,9)],false), ([(2,4),(3,5)],true), ([(2,7),(3,6),(4,8),(5,9)],false)], 25228)
theorem r417_ok : Nat.card {f : D 10 // ∀ g ∈ r417.1, gEl 10 g • f = f} = r417.2 :=
  card_fixed_dual (sy := [some [(6,7)], some [(0,1)], some [(2,3),(4,5),(8,9)], some [(0,1)], none, some [(0,1)], some [(8,9),(4,5),(2,3)], some [(0,1)], some [(6,7)]]) (piv := pivHigh) (by native_decide)

def r431 : Gens × ℕ := ([([(2,4),(3,5),(4,5)],false), ([(2,3)],true), ([(2,3),(6,7)],false), ([(2,3),(6,8),(7,9)],false)], 258456)
theorem r431_ok : Nat.card {f : D 10 // ∀ g ∈ r431.1, gEl 10 g • f = f} = r431.2 :=
  card_fixed_dual (sy := [some [(2,3),(4,5),(6,7),(8,9)], some [(0,1)], none, some [(0,1)], some [(8,9),(6,7),(4,5),(2,3)]]) (piv := pivHigh) (by native_decide)

def r446 : Gens × ℕ := ([([(2,6),(3,7),(4,8),(5,9),(6,8),(7,9)],false), ([(0,1),(2,4),(3,5),(4,5)],false)], 255124)
theorem r446_ok : Nat.card {f : D 10 // ∀ g ∈ r446.1, gEl 10 g • f = f} = r446.2 :=
  card_fixed_dual (sy := [some [(2,3),(4,5),(6,7),(8,9)], some [(0,1)], none, some [(0,1)], some [(8,9),(6,7),(4,5),(2,3)]]) (piv := pivHigh) (by native_decide)

def r449 : Gens × ℕ := ([([(2,4),(3,5)],true), ([(2,6),(3,7),(4,8),(5,9),(6,8),(7,9),(8,9)],false)], 3844)
theorem r449_ok : Nat.card {f : D 10 // ∀ g ∈ r449.1, gEl 10 g • f = f} = r449.2 :=
  card_fixed_dual (sy := [some [(2,3),(4,5),(6,7),(8,9)], some [(0,1)], none, some [(0,1)], some [(8,9),(6,7),(4,5),(2,3)]]) (piv := pivHigh) (by native_decide)

def r475 : Gens × ℕ := ([([(2,6),(3,7),(4,8),(5,9)],false), ([(2,4),(3,5),(4,5)],false), ([(0,1),(2,3)],false)], 88708)
theorem r475_ok : Nat.card {f : D 10 // ∀ g ∈ r475.1, gEl 10 g • f = f} = r475.2 :=
  card_fixed_dual (sy := [some [(2,3),(4,5),(6,7),(8,9)], some [(0,1)], none, some [(0,1)], some [(8,9),(6,7),(4,5),(2,3)]]) (piv := pivHigh) (by native_decide)

end Dedekind.M10mod32
