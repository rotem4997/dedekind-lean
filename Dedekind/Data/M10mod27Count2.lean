import Dedekind.Sym

/-! Generated file. Certified fixed-point counts. -/

namespace Dedekind.M10mod27

def r3 : Gens × ℕ := ([([(1,4),(2,5),(3,6),(4,7),(5,8),(6,9)],false), ([(1,8),(2,9),(3,7),(4,9),(5,7),(6,8)],false)], 7751544283)
theorem r3_ok : Nat.card {f : D 10 // ∀ g ∈ r3.1, gEl 10 g • f = f} = r3.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r4 : Gens × ℕ := ([([(1,4),(2,5),(3,6),(4,7),(5,8),(6,9),(7,8),(8,9)],false)], 1702659955)
theorem r4_ok : Nat.card {f : D 10 // ∀ g ∈ r4.1, gEl 10 g • f = f} = r4.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r5 : Gens × ℕ := ([([(1,4),(2,5),(3,6),(4,7),(5,8),(6,9),(7,9),(8,9)],false)], 1702659955)
theorem r5_ok : Nat.card {f : D 10 // ∀ g ∈ r5.1, gEl 10 g • f = f} = r5.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r6 : Gens × ℕ := ([([(1,2),(2,3),(4,5),(5,6)],false), ([(1,2),(2,3),(7,8),(8,9)],false)], 3925342826836)
theorem r6_ok : Nat.card {f : D 10 // ∀ g ∈ r6.1, gEl 10 g • f = f} = r6.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r7 : Gens × ℕ := ([([(1,3),(2,3),(4,5),(5,6)],false), ([(1,3),(2,3),(7,8),(8,9)],false)], 3925342826836)
theorem r7_ok : Nat.card {f : D 10 // ∀ g ∈ r7.1, gEl 10 g • f = f} = r7.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r8 : Gens × ℕ := ([([(1,2),(2,3)],false), ([(4,5),(5,6)],false), ([(7,8),(8,9)],false)], 6188212000)
theorem r8_ok : Nat.card {f : D 10 // ∀ g ∈ r8.1, gEl 10 g • f = f} = r8.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r9 : Gens × ℕ := ([([(1,4),(2,5),(3,6),(4,7),(5,8),(6,9)],false), ([(1,5),(2,6),(3,4),(4,7),(5,8),(6,9)],false)], 164689)
theorem r9_ok : Nat.card {f : D 10 // ∀ g ∈ r9.1, gEl 10 g • f = f} = r9.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r10 : Gens × ℕ := ([([(1,4),(2,5),(3,6),(4,7),(5,8),(6,9),(7,8),(8,9)],false), ([(1,5),(2,6),(3,4),(4,7),(5,8),(6,9),(7,8),(8,9)],false)], 31798)
theorem r10_ok : Nat.card {f : D 10 // ∀ g ∈ r10.1, gEl 10 g • f = f} = r10.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r11 : Gens × ℕ := ([([(1,4),(2,5),(3,6),(4,7),(5,8),(6,9),(7,9),(8,9)],false), ([(1,5),(2,6),(3,4),(4,7),(5,8),(6,9),(7,9),(8,9)],false)], 31798)
theorem r11_ok : Nat.card {f : D 10 // ∀ g ∈ r11.1, gEl 10 g • f = f} = r11.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

end Dedekind.M10mod27
