import Dedekind.Regen
import Dedekind.Data.M10mod32

/-! Generated file. Counts of the mod 32 proof, for smaller sets of generators. -/

namespace Dedekind.M10mod64

open M10mod32

def t0 : Gens × ℕ := ([([],true), ([(4,5)],false), ([(8,9)],false), ([(6,8),(7,9)],false)], r0.2)
theorem t0_ok : Nat.card {f : D 10 // ∀ g ∈ t0.1, gEl 10 g • f = f} = t0.2 :=
  card_regen (ls := [[0], [1], [2], [3, 2, 3], [3], [2, 3, 2]]) (by decide +kernel) r0_ok

def t1 : Gens × ℕ := ([([(8,9)],false), ([(6,8),(7,9)],false), ([(4,5)],false), ([(2,3)],false)], r1.2)
theorem t1_ok : Nat.card {f : D 10 // ∀ g ∈ t1.1, gEl 10 g • f = f} = t1.2 :=
  card_regen (ls := [[0], [1, 0, 1], [1], [0, 1, 0], [2], [3]]) (by decide +kernel) r1_ok

def t2 : Gens × ℕ := ([([(4,5)],false), ([(0,1),(2,3)],false), ([(8,9)],false), ([(6,8),(7,9)],false)], r2.2)
theorem t2_ok : Nat.card {f : D 10 // ∀ g ∈ t2.1, gEl 10 g • f = f} = t2.2 :=
  card_regen (ls := [[0], [1], [2], [3, 2, 3], [3], [2, 3, 2]]) (by decide +kernel) r2_ok

def t3 : Gens × ℕ := ([([(4,5)],false), ([(2,3)],true), ([(8,9)],false), ([(6,8),(7,9)],false)], r3.2)
theorem t3_ok : Nat.card {f : D 10 // ∀ g ∈ t3.1, gEl 10 g • f = f} = t3.2 :=
  card_regen (ls := [[0], [1], [2], [3, 2, 3], [3], [2, 3, 2]]) (by decide +kernel) r3_ok

def t4 : Gens × ℕ := ([([],true), ([(2,3),(4,5)],false), ([(8,9)],false), ([(6,8),(7,9)],false)], r4.2)
theorem t4_ok : Nat.card {f : D 10 // ∀ g ∈ t4.1, gEl 10 g • f = f} = t4.2 :=
  card_regen (ls := [[0], [1], [2], [3, 2, 3], [3], [2, 3, 2]]) (by decide +kernel) r4_ok

def t5 : Gens × ℕ := ([([(8,9)],false), ([(6,8),(7,9)],false), ([(4,5)],true), ([(2,3)],true)], r5.2)
theorem t5_ok : Nat.card {f : D 10 // ∀ g ∈ t5.1, gEl 10 g • f = f} = t5.2 :=
  card_regen (ls := [[0], [1, 0, 1], [1], [0, 1, 0], [2], [3]]) (by decide +kernel) r5_ok

def t6 : Gens × ℕ := ([([(4,5)],true), ([(0,1),(2,3)],true), ([(8,9)],false), ([(6,8),(7,9)],false)], r6.2)
theorem t6_ok : Nat.card {f : D 10 // ∀ g ∈ t6.1, gEl 10 g • f = f} = t6.2 :=
  card_regen (ls := [[0], [1], [2], [3, 2, 3], [3], [2, 3, 2]]) (by decide +kernel) r6_ok

def t7 : Gens × ℕ := ([([(4,5)],false), ([(2,4),(3,5)],false), ([(6,7),(8,9)],false), ([(6,8),(7,9)],false)], r7.2)
theorem t7_ok : Nat.card {f : D 10 // ∀ g ∈ t7.1, gEl 10 g • f = f} = t7.2 :=
  card_regen (ls := [[0], [1, 0, 1], [1], [0, 1, 0], [2], [3], [2, 3]]) (by decide +kernel) r7_ok

def t8 : Gens × ℕ := ([([(4,5)],false), ([(2,4),(3,5)],false), ([(0,1),(6,7),(8,9)],false), ([(0,1),(6,9),(7,8)],false)], r8.2)
theorem t8_ok : Nat.card {f : D 10 // ∀ g ∈ t8.1, gEl 10 g • f = f} = t8.2 :=
  card_regen (ls := [[0], [1, 0, 1], [1], [0, 1, 0], [2], [3]]) (by decide +kernel) r8_ok

def t9 : Gens × ℕ := ([([(6,7),(8,9)],true), ([(6,9),(7,8)],true), ([(4,5)],false), ([(2,4),(3,5)],false)], r9.2)
theorem t9_ok : Nat.card {f : D 10 // ∀ g ∈ t9.1, gEl 10 g • f = f} = t9.2 :=
  card_regen (ls := [[0], [1], [2], [3, 2, 3], [3], [2, 3, 2]]) (by decide +kernel) r9_ok

def t10 : Gens × ℕ := ([([(6,8),(7,9),(8,9)],false), ([(4,5)],false), ([(2,4),(3,5)],false)], r10.2)
theorem t10_ok : Nat.card {f : D 10 // ∀ g ∈ t10.1, gEl 10 g • f = f} = t10.2 :=
  card_regen (ls := [[0], [0, 0, 0], [1], [2, 1, 2], [2], [1, 2, 1]]) (by decide +kernel) r10_ok

def t11 : Gens × ℕ := ([([(8,9)],false), ([(6,8),(7,9)],false), ([(2,3),(4,5)],false), ([(0,1),(4,5)],false)], r11.2)
theorem t11_ok : Nat.card {f : D 10 // ∀ g ∈ t11.1, gEl 10 g • f = f} = t11.2 :=
  card_regen (ls := [[0], [1, 0, 1], [1], [0, 1, 0], [2], [3], [2, 3]]) (by decide +kernel) r11_ok

def t12 : Gens × ℕ := ([([(8,9)],false), ([(6,8),(7,9)],false), ([(2,3),(4,5)],true), ([(0,1),(2,3)],true)], r12.2)
theorem t12_ok : Nat.card {f : D 10 // ∀ g ∈ t12.1, gEl 10 g • f = f} = t12.2 :=
  card_regen (ls := [[0], [1, 0, 1], [1], [0, 1, 0], [2], [3]]) (by decide +kernel) r12_ok

def t13 : Gens × ℕ := ([([(4,5)],false), ([(2,4),(3,5)],false), ([(0,1),(6,8),(7,9),(8,9)],false)], r13.2)
theorem t13_ok : Nat.card {f : D 10 // ∀ g ∈ t13.1, gEl 10 g • f = f} = t13.2 :=
  card_regen (ls := [[0], [1, 0, 1], [1], [0, 1, 0], [2], [2, 2, 2]]) (by decide +kernel) r13_ok

def t14 : Gens × ℕ := ([([(6,8),(7,9),(8,9)],true), ([(4,5)],false), ([(2,4),(3,5)],false)], r14.2)
theorem t14_ok : Nat.card {f : D 10 // ∀ g ∈ t14.1, gEl 10 g • f = f} = t14.2 :=
  card_regen (ls := [[0], [0, 0, 0], [1], [2, 1, 2], [2], [1, 2, 1]]) (by decide +kernel) r14_ok

def t15 : Gens × ℕ := ([([(0,1)],false), ([(4,5)],false), ([(2,4),(3,5),(6,8),(7,9)],false), ([(2,4),(3,5),(6,9),(7,8)],false)], r15.2)
theorem t15_ok : Nat.card {f : D 10 // ∀ g ∈ t15.1, gEl 10 g • f = f} = t15.2 :=
  card_regen (ls := [[0], [1], [2, 1, 2], [2], [3], [1, 2, 1], [1, 3, 1]]) (by decide +kernel) r15_ok

def t16 : Gens × ℕ := ([([],true), ([(4,5)],false), ([(2,4),(3,5),(6,8),(7,9)],false), ([(2,4),(3,5),(6,9),(7,8)],false)], r16.2)
theorem t16_ok : Nat.card {f : D 10 // ∀ g ∈ t16.1, gEl 10 g • f = f} = t16.2 :=
  card_regen (ls := [[0], [1], [2, 1, 2], [2], [3], [1, 2, 1], [1, 3, 1]]) (by decide +kernel) r16_ok

def t17 : Gens × ℕ := ([([(8,9)],false), ([(4,5)],false), ([(2,4),(3,5),(6,8),(7,9)],false)], r17.2)
theorem t17_ok : Nat.card {f : D 10 // ∀ g ∈ t17.1, gEl 10 g • f = f} = t17.2 :=
  card_regen (ls := [[0], [2, 0, 2], [1], [2, 1, 2], [2], [0, 2, 0], [1, 2, 1], [0, 1, 2, 0, 1]]) (by decide +kernel) r17_ok

def t18 : Gens × ℕ := ([([(4,5)],false), ([(0,1),(8,9)],false), ([(2,4),(3,5),(6,8),(7,9)],false)], r18.2)
theorem t18_ok : Nat.card {f : D 10 // ∀ g ∈ t18.1, gEl 10 g • f = f} = t18.2 :=
  card_regen (ls := [[0], [2, 0, 2], [1], [2, 1, 2], [2], [1, 2, 1], [0, 2, 0], [0, 1, 2, 0, 1]]) (by decide +kernel) r18_ok

def t19 : Gens × ℕ := ([([(8,9)],true), ([(4,5)],false), ([(2,4),(3,5),(6,8),(7,9)],false)], r19.2)
theorem t19_ok : Nat.card {f : D 10 // ∀ g ∈ t19.1, gEl 10 g • f = f} = t19.2 :=
  card_regen (ls := [[0], [2, 0, 2], [1], [2, 1, 2], [2], [0, 2, 0], [1, 2, 1], [0, 1, 2, 0, 1]]) (by decide +kernel) r19_ok

def t20 : Gens × ℕ := ([([],true), ([(4,5)],false), ([(8,9)],false), ([(2,3),(6,8),(7,9)],false)], r21.2)
theorem t20_ok : Nat.card {f : D 10 // ∀ g ∈ t20.1, gEl 10 g • f = f} = t20.2 :=
  card_regen (ls := [[0], [1], [2], [3, 2, 3], [3], [2, 3, 2]]) (by decide +kernel) r21_ok

def t21 : Gens × ℕ := ([([],true), ([(6,8),(7,9),(8,9)],false), ([(4,5)],false), ([(2,3)],false)], r23.2)
theorem t21_ok : Nat.card {f : D 10 // ∀ g ∈ t21.1, gEl 10 g • f = f} = t21.2 :=
  card_regen (ls := [[0], [1], [1, 1, 1], [2], [3]]) (by decide +kernel) r23_ok

def t22 : Gens × ℕ := ([([(8,9)],false), ([(6,8),(7,9)],true), ([(4,5)],false), ([(2,3)],false)], r25.2)
theorem t22_ok : Nat.card {f : D 10 // ∀ g ∈ t22.1, gEl 10 g • f = f} = t22.2 :=
  card_regen (ls := [[0], [1, 0, 1], [1], [0, 1, 0], [2], [3]]) (by decide +kernel) r25_ok

def t23 : Gens × ℕ := ([([(4,5)],false), ([(2,3)],true), ([(8,9)],false), ([(6,8),(7,9)],true)], r26.2)
theorem t23_ok : Nat.card {f : D 10 // ∀ g ∈ t23.1, gEl 10 g • f = f} = t23.2 :=
  card_regen (ls := [[0], [1], [2], [3, 2, 3], [3], [2, 3, 2]]) (by decide +kernel) r26_ok

def t24 : Gens × ℕ := ([([(8,9)],false), ([(4,5)],false), ([(0,1)],false), ([(2,3),(6,8),(7,9)],false)], r28.2)
theorem t24_ok : Nat.card {f : D 10 // ∀ g ∈ t24.1, gEl 10 g • f = f} = t24.2 :=
  card_regen (ls := [[0], [3, 0, 3], [1], [2], [3], [0, 3, 0]]) (by decide +kernel) r28_ok

def t25 : Gens × ℕ := ([([(6,7),(8,9)],false), ([(6,8),(7,9)],false), ([(4,5)],false), ([(2,3)],false), ([(0,1)],false)], r29.2)
theorem t25_ok : Nat.card {f : D 10 // ∀ g ∈ t25.1, gEl 10 g • f = f} = t25.2 :=
  card_regen (ls := [[0], [1], [0, 1], [2], [3], [4]]) (by decide +kernel) r29_ok

def t26 : Gens × ℕ := ([([(4,5)],false), ([(8,9)],false), ([(2,3),(6,8),(7,9)],false), ([(0,1),(6,8),(7,9)],false)], r30.2)
theorem t26_ok : Nat.card {f : D 10 // ∀ g ∈ t26.1, gEl 10 g • f = f} = t26.2 :=
  card_regen (ls := [[0], [1], [2, 1, 2], [2], [1, 2, 1], [3], [1, 3, 1]]) (by decide +kernel) r30_ok

def t27 : Gens × ℕ := ([([(6,8),(7,9),(8,9)],false), ([(4,5)],false), ([(2,3)],false), ([(0,1)],false)], r31.2)
theorem t27_ok : Nat.card {f : D 10 // ∀ g ∈ t27.1, gEl 10 g • f = f} = t27.2 :=
  card_regen (ls := [[0], [0, 0, 0], [1], [2], [3]]) (by decide +kernel) r31_ok

def t28 : Gens × ℕ := ([([(4,5)],false), ([(0,1)],true), ([(8,9)],false), ([(2,3),(6,8),(7,9)],true)], r33.2)
theorem t28_ok : Nat.card {f : D 10 // ∀ g ∈ t28.1, gEl 10 g • f = f} = t28.2 :=
  card_regen (ls := [[0], [1], [2], [3, 2, 3], [3], [2, 3, 2]]) (by decide +kernel) r33_ok

def t29 : Gens × ℕ := ([([(0,1)],false), ([(4,5)],false), ([(2,4),(3,5),(6,8),(7,9),(8,9)],false)], r34.2)
theorem t29_ok : Nat.card {f : D 10 // ∀ g ∈ t29.1, gEl 10 g • f = f} = t29.2 :=
  card_regen (ls := [[0], [1], [2, 1, 2, 2, 2], [2], [2, 2, 2], [1, 2, 1], [1, 2, 1, 2, 2]]) (by decide +kernel) r34_ok

def t30 : Gens × ℕ := ([([(4,5)],false), ([(8,9)],false), ([(2,3),(6,8),(7,9)],true), ([(0,1),(6,8),(7,9)],true)], r35.2)
theorem t30_ok : Nat.card {f : D 10 // ∀ g ∈ t30.1, gEl 10 g • f = f} = t30.2 :=
  card_regen (ls := [[0], [1], [2, 1, 2], [2], [1, 2, 1], [3], [1, 3, 1]]) (by decide +kernel) r35_ok

def t31 : Gens × ℕ := ([([(8,9)],true), ([(6,8),(7,9)],false), ([(4,5)],false), ([(2,3)],false)], r36.2)
theorem t31_ok : Nat.card {f : D 10 // ∀ g ∈ t31.1, gEl 10 g • f = f} = t31.2 :=
  card_regen (ls := [[0], [1, 0, 1], [1], [0, 1, 0], [2], [3]]) (by decide +kernel) r36_ok

def t32 : Gens × ℕ := ([([(6,8),(7,9)],false), ([(4,5)],false), ([(0,1)],false), ([(2,3),(8,9)],false)], r37.2)
theorem t32_ok : Nat.card {f : D 10 // ∀ g ∈ t32.1, gEl 10 g • f = f} = t32.2 :=
  card_regen (ls := [[0], [3, 0, 3], [1], [2], [3], [0, 3, 0]]) (by decide +kernel) r37_ok

def t33 : Gens × ℕ := ([([(8,9)],true), ([(6,8),(7,9)],true), ([(4,5)],false), ([(2,3)],false)], r38.2)
theorem t33_ok : Nat.card {f : D 10 // ∀ g ∈ t33.1, gEl 10 g • f = f} = t33.2 :=
  card_regen (ls := [[0], [1, 0, 1], [1], [0, 1, 0], [2], [3]]) (by decide +kernel) r38_ok

def t34 : Gens × ℕ := ([([(6,8),(7,9),(8,9)],false), ([(4,5)],false), ([(0,1)],false), ([(2,3),(8,9)],false)], r39.2)
theorem t34_ok : Nat.card {f : D 10 // ∀ g ∈ t34.1, gEl 10 g • f = f} = t34.2 :=
  card_regen (ls := [[0], [0, 0, 0], [1], [2], [3], [0, 0, 3]]) (by decide +kernel) r39_ok

def t35 : Gens × ℕ := ([([(6,8),(7,9)],true), ([(4,5)],false), ([(0,1)],false), ([(2,3),(8,9)],true)], r40.2)
theorem t35_ok : Nat.card {f : D 10 // ∀ g ∈ t35.1, gEl 10 g • f = f} = t35.2 :=
  card_regen (ls := [[0], [3, 0, 3], [1], [2], [3], [0, 3, 0]]) (by decide +kernel) r40_ok

def t36 : Gens × ℕ := ([([(6,8),(7,9),(8,9)],true), ([(4,5)],false), ([(0,1)],false), ([(2,3),(8,9)],true)], r41.2)
theorem t36_ok : Nat.card {f : D 10 // ∀ g ∈ t36.1, gEl 10 g • f = f} = t36.2 :=
  card_regen (ls := [[0], [0, 0, 0], [1], [2], [3], [0, 0, 3]]) (by decide +kernel) r41_ok

def t37 : Gens × ℕ := ([([],true), ([(8,9)],false), ([(4,5),(6,8),(7,9)],false), ([(2,3),(6,8),(7,9)],false)], r42.2)
theorem t37_ok : Nat.card {f : D 10 // ∀ g ∈ t37.1, gEl 10 g • f = f} = t37.2 :=
  card_regen (ls := [[0], [1], [2, 1, 2], [2], [1, 2, 1], [3], [1, 3, 1]]) (by decide +kernel) r42_ok

def t38 : Gens × ℕ := ([([],true), ([(8,9)],false), ([(2,3),(4,5),(6,8),(7,9)],false), ([(0,1),(2,3),(6,8),(7,9)],false)], r43.2)
theorem t38_ok : Nat.card {f : D 10 // ∀ g ∈ t38.1, gEl 10 g • f = f} = t38.2 :=
  card_regen (ls := [[0], [1], [2, 1, 2], [2], [1, 2, 1], [3], [1, 3, 1]]) (by decide +kernel) r43_ok

def t39 : Gens × ℕ := ([([],true), ([(4,5)],false), ([(2,4),(3,5),(6,8),(7,9),(8,9)],false)], r44.2)
theorem t39_ok : Nat.card {f : D 10 // ∀ g ∈ t39.1, gEl 10 g • f = f} = t39.2 :=
  card_regen (ls := [[0], [1], [2, 1, 2, 2, 2], [2], [2, 2, 2], [1, 2, 1], [1, 2, 1, 2, 2]]) (by decide +kernel) r44_ok

def t40 : Gens × ℕ := ([([],true), ([(2,3)],false), ([(6,8),(7,9)],false), ([(4,5),(8,9)],false)], r45.2)
theorem t40_ok : Nat.card {f : D 10 // ∀ g ∈ t40.1, gEl 10 g • f = f} = t40.2 :=
  card_regen (ls := [[0], [1], [2], [3, 2, 3], [3], [2, 3, 2]]) (by decide +kernel) r45_ok

def t41 : Gens × ℕ := ([([],true), ([(2,3)],false), ([(6,8),(7,9),(8,9)],false), ([(4,5),(8,9)],false)], r46.2)
theorem t41_ok : Nat.card {f : D 10 // ∀ g ∈ t41.1, gEl 10 g • f = f} = t41.2 :=
  card_regen (ls := [[0], [1], [2], [2, 2, 2], [3], [2, 2, 3]]) (by decide +kernel) r46_ok

def t42 : Gens × ℕ := ([([],true), ([(0,1)],false), ([(4,5),(6,8),(7,9)],false), ([(2,3),(6,8),(7,9),(8,9)],false)], r47.2)
theorem t42_ok : Nat.card {f : D 10 // ∀ g ∈ t42.1, gEl 10 g • f = f} = t42.2 :=
  card_regen (ls := [[0], [1], [2], [2, 3, 3], [3], [2, 3, 2]]) (by decide +kernel) r47_ok

def t43 : Gens × ℕ := ([([(8,9)],false), ([(6,8),(7,9)],true), ([(4,5)],true), ([(2,3)],true)], r48.2)
theorem t43_ok : Nat.card {f : D 10 // ∀ g ∈ t43.1, gEl 10 g • f = f} = t43.2 :=
  card_regen (ls := [[0], [1, 0, 1], [1], [0, 1, 0], [2], [3]]) (by decide +kernel) r48_ok

def t44 : Gens × ℕ := ([([(2,3)],false), ([(0,2),(1,3),(8,9)],false), ([(4,5),(6,7)],false), ([(4,6),(5,7)],false)], r49.2)
theorem t44_ok : Nat.card {f : D 10 // ∀ g ∈ t44.1, gEl 10 g • f = f} = t44.2 :=
  card_regen (ls := [[0], [1, 0, 1], [1], [0, 1, 0], [2], [3], [2, 3]]) (by decide +kernel) r49_ok

def t45 : Gens × ℕ := ([([(4,5)],false), ([(0,1),(6,7),(8,9)],false), ([(0,1),(6,9),(7,8)],false), ([(0,1),(2,4),(3,5)],false)], r50.2)
theorem t45_ok : Nat.card {f : D 10 // ∀ g ∈ t45.1, gEl 10 g • f = f} = t45.2 :=
  card_regen (ls := [[0], [3, 0, 3], [1], [2], [3], [0, 3, 0]]) (by decide +kernel) r50_ok

def t46 : Gens × ℕ := ([([(8,9)],false), ([(0,1),(2,3),(4,5),(6,8),(7,9)],false), ([(2,3),(4,5)],false), ([(0,1),(4,5)],false)], r51.2)
theorem t46_ok : Nat.card {f : D 10 // ∀ g ∈ t46.1, gEl 10 g • f = f} = t46.2 :=
  card_regen (ls := [[0], [1, 0, 1], [1], [0, 1, 0], [2], [3], [2, 3]]) (by decide +kernel) r51_ok

def t47 : Gens × ℕ := ([([(6,8),(7,9),(8,9)],false), ([(4,5)],false), ([(0,1),(2,4),(3,5)],false)], r52.2)
theorem t47_ok : Nat.card {f : D 10 // ∀ g ∈ t47.1, gEl 10 g • f = f} = t47.2 :=
  card_regen (ls := [[0], [0, 0, 0], [1], [2, 1, 2], [2], [1, 2, 1]]) (by decide +kernel) r52_ok

def t48 : Gens × ℕ := ([([(8,9)],false), ([(4,5),(6,8),(7,9)],false), ([(2,3)],true), ([(0,1)],true)], r53.2)
theorem t48_ok : Nat.card {f : D 10 // ∀ g ∈ t48.1, gEl 10 g • f = f} = t48.2 :=
  card_regen (ls := [[0], [1, 0, 1], [1], [0, 1, 0], [2], [3]]) (by decide +kernel) r53_ok

def t49 : Gens × ℕ := ([([(2,3),(4,5)],true), ([(0,1)],true), ([(8,9)],false), ([(4,5),(6,8),(7,9)],false)], r54.2)
theorem t49_ok : Nat.card {f : D 10 // ∀ g ∈ t49.1, gEl 10 g • f = f} = t49.2 :=
  card_regen (ls := [[0], [1], [2], [3, 2, 3], [3], [2, 3, 2]]) (by decide +kernel) r54_ok

def t50 : Gens × ℕ := ([([(4,5)],false), ([(0,1),(6,8),(7,9),(8,9)],false), ([(0,1),(2,4),(3,5)],false)], r55.2)
theorem t50_ok : Nat.card {f : D 10 // ∀ g ∈ t50.1, gEl 10 g • f = f} = t50.2 :=
  card_regen (ls := [[0], [2, 0, 2], [1], [1, 1, 1], [2], [0, 2, 0]]) (by decide +kernel) r55_ok

def t51 : Gens × ℕ := ([([(8,9)],false), ([(4,5),(6,8),(7,9)],false), ([(2,3),(4,5)],true), ([(0,1),(4,5)],true)], r56.2)
theorem t51_ok : Nat.card {f : D 10 // ∀ g ∈ t51.1, gEl 10 g • f = f} = t51.2 :=
  card_regen (ls := [[0], [1, 0, 1], [1], [0, 1, 0], [2], [3]]) (by decide +kernel) r56_ok

def t52 : Gens × ℕ := ([([(4,5)],false), ([(2,4),(3,5)],true), ([(6,7),(8,9)],false), ([(6,8),(7,9)],false)], r57.2)
theorem t52_ok : Nat.card {f : D 10 // ∀ g ∈ t52.1, gEl 10 g • f = f} = t52.2 :=
  card_regen (ls := [[0], [1, 0, 1], [1], [0, 1, 0], [2], [3], [2, 3]]) (by decide +kernel) r57_ok

def t53 : Gens × ℕ := ([([(6,7),(8,9)],true), ([(6,9),(7,8)],true), ([(4,5)],false), ([(2,4),(3,5)],true)], r58.2)
theorem t53_ok : Nat.card {f : D 10 // ∀ g ∈ t53.1, gEl 10 g • f = f} = t53.2 :=
  card_regen (ls := [[0], [1], [2], [3, 2, 3], [3], [2, 3, 2]]) (by decide +kernel) r58_ok

def t54 : Gens × ℕ := ([([(6,8),(7,9),(8,9)],false), ([(4,5)],false), ([(2,4),(3,5)],true)], r59.2)
theorem t54_ok : Nat.card {f : D 10 // ∀ g ∈ t54.1, gEl 10 g • f = f} = t54.2 :=
  card_regen (ls := [[0], [0, 0, 0], [1], [2, 1, 2], [2], [1, 2, 1]]) (by decide +kernel) r59_ok

def t55 : Gens × ℕ := ([([(8,9)],false), ([(6,8),(7,9)],true), ([(2,3),(4,5)],false), ([(0,1),(4,5)],false)], r60.2)
theorem t55_ok : Nat.card {f : D 10 // ∀ g ∈ t55.1, gEl 10 g • f = f} = t55.2 :=
  card_regen (ls := [[0], [1, 0, 1], [1], [0, 1, 0], [2], [3], [2, 3]]) (by decide +kernel) r60_ok

def t56 : Gens × ℕ := ([([(8,9)],false), ([(6,8),(7,9)],true), ([(2,3),(4,5)],true), ([(0,1),(2,3)],true)], r61.2)
theorem t56_ok : Nat.card {f : D 10 // ∀ g ∈ t56.1, gEl 10 g • f = f} = t56.2 :=
  card_regen (ls := [[0], [1, 0, 1], [1], [0, 1, 0], [2], [3]]) (by decide +kernel) r61_ok

def t57 : Gens × ℕ := ([([(6,8),(7,9),(8,9)],true), ([(4,5)],false), ([(2,4),(3,5)],true)], r62.2)
theorem t57_ok : Nat.card {f : D 10 // ∀ g ∈ t57.1, gEl 10 g • f = f} = t57.2 :=
  card_regen (ls := [[0], [0, 0, 0], [1], [2, 1, 2], [2], [1, 2, 1]]) (by decide +kernel) r62_ok

def t58 : Gens × ℕ := ([([(8,9)],false), ([(4,5)],false), ([(0,1),(2,4),(3,5),(6,8),(7,9)],false)], r63.2)
theorem t58_ok : Nat.card {f : D 10 // ∀ g ∈ t58.1, gEl 10 g • f = f} = t58.2 :=
  card_regen (ls := [[0], [2, 0, 2], [1], [2, 1, 2], [2], [0, 2, 0], [1, 2, 1], [0, 1, 2, 0, 1]]) (by decide +kernel) r63_ok

def t59 : Gens × ℕ := ([([(4,5)],false), ([(0,1),(8,9)],false), ([(2,4),(3,5),(6,8),(7,9),(8,9)],false)], r64.2)
theorem t59_ok : Nat.card {f : D 10 // ∀ g ∈ t59.1, gEl 10 g • f = f} = t59.2 :=
  card_regen (ls := [[0], [1, 2, 0, 1, 2], [1], [1, 2, 2], [2], [1, 2, 1], [0, 2, 0], [0, 1, 2, 0, 1]]) (by decide +kernel) r64_ok

def t60 : Gens × ℕ := ([([(4,5)],false), ([(0,1),(8,9)],true), ([(2,4),(3,5),(6,8),(7,9),(8,9)],true)], r65.2)
theorem t60_ok : Nat.card {f : D 10 // ∀ g ∈ t60.1, gEl 10 g • f = f} = t60.2 :=
  card_regen (ls := [[0], [1, 2, 0, 1, 2], [1], [1, 2, 2], [2], [1, 2, 1], [0, 2, 0], [0, 1, 2, 0, 1]]) (by decide +kernel) r65_ok

def t61 : Gens × ℕ := ([([(8,9)],false), ([(4,5)],false), ([(2,4),(3,5),(6,8),(7,9)],true)], r66.2)
theorem t61_ok : Nat.card {f : D 10 // ∀ g ∈ t61.1, gEl 10 g • f = f} = t61.2 :=
  card_regen (ls := [[0], [2, 0, 2], [1], [2, 1, 2], [2], [0, 2, 0], [1, 2, 1], [0, 1, 2, 0, 1]]) (by decide +kernel) r66_ok

def t62 : Gens × ℕ := ([([(8,9)],true), ([(4,5)],false), ([(2,4),(3,5),(6,8),(7,9)],true)], r67.2)
theorem t62_ok : Nat.card {f : D 10 // ∀ g ∈ t62.1, gEl 10 g • f = f} = t62.2 :=
  card_regen (ls := [[0], [2, 0, 2], [1], [2, 1, 2], [2], [0, 2, 0], [1, 2, 1], [0, 1, 2, 0, 1]]) (by decide +kernel) r67_ok

def t63 : Gens × ℕ := ([([(4,5)],false), ([(0,1),(8,9)],true), ([(2,4),(3,5),(6,8),(7,9)],true)], r68.2)
theorem t63_ok : Nat.card {f : D 10 // ∀ g ∈ t63.1, gEl 10 g • f = f} = t63.2 :=
  card_regen (ls := [[0], [2, 0, 2], [1], [2, 1, 2], [2], [1, 2, 1], [0, 2, 0], [0, 1, 2, 0, 1]]) (by decide +kernel) r68_ok

def t64 : Gens × ℕ := ([([(4,5)],true), ([(2,3)],false), ([(8,9)],true), ([(6,8),(7,9)],false)], r70.2)
theorem t64_ok : Nat.card {f : D 10 // ∀ g ∈ t64.1, gEl 10 g • f = f} = t64.2 :=
  card_regen (ls := [[0], [1], [2], [3, 2, 3], [3], [2, 3, 2]]) (by decide +kernel) r70_ok

def t65 : Gens × ℕ := ([([(4,5)],true), ([(0,1)],false), ([(6,8),(7,9)],false), ([(2,3),(8,9)],true)], r71.2)
theorem t65_ok : Nat.card {f : D 10 // ∀ g ∈ t65.1, gEl 10 g • f = f} = t65.2 :=
  card_regen (ls := [[0], [1], [2], [3, 2, 3], [3], [2, 3, 2]]) (by decide +kernel) r71_ok

def t66 : Gens × ℕ := ([([(0,1)],false), ([(6,8),(7,9),(8,9)],false), ([(4,5)],true), ([(2,3)],true)], r72.2)
theorem t66_ok : Nat.card {f : D 10 // ∀ g ∈ t66.1, gEl 10 g • f = f} = t66.2 :=
  card_regen (ls := [[0], [1], [1, 1, 1], [2], [3]]) (by decide +kernel) r72_ok

def t67 : Gens × ℕ := ([([(4,5)],true), ([(2,3)],false), ([(8,9)],true), ([(6,8),(7,9)],true)], r74.2)
theorem t67_ok : Nat.card {f : D 10 // ∀ g ∈ t67.1, gEl 10 g • f = f} = t67.2 :=
  card_regen (ls := [[0], [1], [2], [3, 2, 3], [3], [2, 3, 2]]) (by decide +kernel) r74_ok

def t68 : Gens × ℕ := ([([(4,5)],true), ([(0,1)],false), ([(6,8),(7,9),(8,9)],false), ([(2,3),(8,9)],true)], r75.2)
theorem t68_ok : Nat.card {f : D 10 // ∀ g ∈ t68.1, gEl 10 g • f = f} = t68.2 :=
  card_regen (ls := [[0], [1], [2], [2, 2, 2], [3], [2, 2, 3]]) (by decide +kernel) r75_ok

def t69 : Gens × ℕ := ([([(4,5)],true), ([(0,1)],false), ([(6,8),(7,9)],true), ([(2,3),(8,9)],false)], r76.2)
theorem t69_ok : Nat.card {f : D 10 // ∀ g ∈ t69.1, gEl 10 g • f = f} = t69.2 :=
  card_regen (ls := [[0], [1], [2], [3, 2, 3], [3], [2, 3, 2]]) (by decide +kernel) r76_ok

def t70 : Gens × ℕ := ([([(4,5)],true), ([(0,1)],false), ([(6,8),(7,9),(8,9)],true), ([(2,3),(8,9)],false)], r77.2)
theorem t70_ok : Nat.card {f : D 10 // ∀ g ∈ t70.1, gEl 10 g • f = f} = t70.2 :=
  card_regen (ls := [[0], [1], [2], [2, 2, 2], [3], [2, 2, 3]]) (by decide +kernel) r77_ok

def t71 : Gens × ℕ := ([([(6,8),(7,9)],false), ([(4,5)],false), ([(2,4),(3,5),(8,9)],false)], r78.2)
theorem t71_ok : Nat.card {f : D 10 // ∀ g ∈ t71.1, gEl 10 g • f = f} = t71.2 :=
  card_regen (ls := [[0], [2, 0, 2], [1], [2, 1, 2], [2], [0, 2, 0], [1, 2, 1], [0, 1, 2, 0, 1]]) (by decide +kernel) r78_ok

def t72 : Gens × ℕ := ([([(6,8),(7,9)],false), ([(4,5)],false), ([(0,1),(2,4),(3,5),(8,9)],false)], r79.2)
theorem t72_ok : Nat.card {f : D 10 // ∀ g ∈ t72.1, gEl 10 g • f = f} = t72.2 :=
  card_regen (ls := [[0], [2, 0, 2], [1], [2, 1, 2], [2], [0, 2, 0], [1, 2, 1], [0, 1, 2, 0, 1]]) (by decide +kernel) r79_ok

def t73 : Gens × ℕ := ([([(6,8),(7,9)],false), ([(4,5)],false), ([(2,4),(3,5),(8,9)],true)], r80.2)
theorem t73_ok : Nat.card {f : D 10 // ∀ g ∈ t73.1, gEl 10 g • f = f} = t73.2 :=
  card_regen (ls := [[0], [2, 0, 2], [1], [2, 1, 2], [2], [0, 2, 0], [1, 2, 1], [0, 1, 2, 0, 1]]) (by decide +kernel) r80_ok

def t74 : Gens × ℕ := ([([(6,8),(7,9),(8,9)],false), ([(4,5)],false), ([(2,4),(3,5),(8,9)],false)], r81.2)
theorem t74_ok : Nat.card {f : D 10 // ∀ g ∈ t74.1, gEl 10 g • f = f} = t74.2 :=
  card_regen (ls := [[0], [0, 0, 0], [1], [2, 1, 2], [2], [0, 0, 2], [1, 2, 1], [0, 0, 1, 2, 1]]) (by decide +kernel) r81_ok

def t75 : Gens × ℕ := ([([(4,5)],false), ([(0,1),(6,8),(7,9)],false), ([(2,4),(3,5),(8,9)],false)], r82.2)
theorem t75_ok : Nat.card {f : D 10 // ∀ g ∈ t75.1, gEl 10 g • f = f} = t75.2 :=
  card_regen (ls := [[0], [2, 0, 2], [1], [2, 1, 2], [2], [1, 2, 1], [0, 2, 0], [0, 1, 2, 0, 1]]) (by decide +kernel) r82_ok

def t76 : Gens × ℕ := ([([(6,8),(7,9)],true), ([(4,5)],false), ([(2,4),(3,5),(8,9)],false)], r83.2)
theorem t76_ok : Nat.card {f : D 10 // ∀ g ∈ t76.1, gEl 10 g • f = f} = t76.2 :=
  card_regen (ls := [[0], [2, 0, 2], [1], [2, 1, 2], [2], [0, 2, 0], [1, 2, 1], [0, 1, 2, 0, 1]]) (by decide +kernel) r83_ok

def t77 : Gens × ℕ := ([([(4,5)],false), ([(0,1),(6,8),(7,9),(8,9)],false), ([(2,4),(3,5),(8,9)],false)], r84.2)
theorem t77_ok : Nat.card {f : D 10 // ∀ g ∈ t77.1, gEl 10 g • f = f} = t77.2 :=
  card_regen (ls := [[0], [2, 0, 2], [1], [1, 1, 1], [2], [1, 1, 2], [0, 2, 0], [0, 1, 1, 2, 0]]) (by decide +kernel) r84_ok

def t78 : Gens × ℕ := ([([(6,8),(7,9),(8,9)],true), ([(4,5)],false), ([(2,4),(3,5),(8,9)],false)], r85.2)
theorem t78_ok : Nat.card {f : D 10 // ∀ g ∈ t78.1, gEl 10 g • f = f} = t78.2 :=
  card_regen (ls := [[0], [0, 0, 0], [1], [2, 1, 2], [2], [0, 0, 2], [1, 2, 1], [0, 0, 1, 2, 1]]) (by decide +kernel) r85_ok

def t79 : Gens × ℕ := ([([(4,5)],false), ([(0,1),(6,8),(7,9),(8,9)],false), ([(2,4),(3,5),(6,8),(7,9)],false)], r86.2)
theorem t79_ok : Nat.card {f : D 10 // ∀ g ∈ t79.1, gEl 10 g • f = f} = t79.2 :=
  card_regen (ls := [[0], [2, 0, 2], [1], [1, 1, 1], [2], [1, 1, 2], [0, 2, 0], [0, 1, 1, 2, 0]]) (by decide +kernel) r86_ok

def t80 : Gens × ℕ := ([([(6,8),(7,9),(8,9)],true), ([(4,5)],false), ([(2,4),(3,5),(8,9)],true)], r87.2)
theorem t80_ok : Nat.card {f : D 10 // ∀ g ∈ t80.1, gEl 10 g • f = f} = t80.2 :=
  card_regen (ls := [[0], [0, 0, 0], [1], [2, 1, 2], [2], [0, 0, 2], [1, 2, 1], [0, 0, 1, 2, 1]]) (by decide +kernel) r87_ok

def t81 : Gens × ℕ := ([([(6,8),(7,9),(8,9)],false), ([(4,5)],false), ([(0,1),(2,4),(3,5),(8,9)],false)], r88.2)
theorem t81_ok : Nat.card {f : D 10 // ∀ g ∈ t81.1, gEl 10 g • f = f} = t81.2 :=
  card_regen (ls := [[0], [0, 0, 0], [1], [2, 1, 2], [2], [0, 0, 2], [1, 2, 1], [0, 0, 1, 2, 1]]) (by decide +kernel) r88_ok

def t82 : Gens × ℕ := ([([(6,8),(7,9),(8,9)],false), ([(4,5)],false), ([(2,4),(3,5),(8,9)],true)], r89.2)
theorem t82_ok : Nat.card {f : D 10 // ∀ g ∈ t82.1, gEl 10 g • f = f} = t82.2 :=
  card_regen (ls := [[0], [0, 0, 0], [1], [2, 1, 2], [2], [0, 0, 2], [1, 2, 1], [0, 0, 1, 2, 1]]) (by decide +kernel) r89_ok

def t83 : Gens × ℕ := ([([(4,5)],false), ([(0,1),(6,8),(7,9)],false), ([(2,4),(3,5),(6,8),(7,9),(8,9)],false)], r90.2)
theorem t83_ok : Nat.card {f : D 10 // ∀ g ∈ t83.1, gEl 10 g • f = f} = t83.2 :=
  card_regen (ls := [[0], [1, 2, 0, 1, 2], [1], [1, 2, 2], [2], [1, 2, 1], [0, 2, 0], [0, 1, 2, 0, 1]]) (by decide +kernel) r90_ok

def t84 : Gens × ℕ := ([([(4,5)],false), ([(0,1),(6,8),(7,9)],false), ([(2,4),(3,5),(6,8),(7,9),(8,9)],true)], r91.2)
theorem t84_ok : Nat.card {f : D 10 // ∀ g ∈ t84.1, gEl 10 g • f = f} = t84.2 :=
  card_regen (ls := [[0], [1, 2, 0, 1, 2], [1], [1, 2, 2], [2], [1, 2, 1], [0, 2, 0], [0, 1, 2, 0, 1]]) (by decide +kernel) r91_ok

def t85 : Gens × ℕ := ([([(6,8),(7,9)],true), ([(4,5)],false), ([(2,4),(3,5),(8,9)],true)], r92.2)
theorem t85_ok : Nat.card {f : D 10 // ∀ g ∈ t85.1, gEl 10 g • f = f} = t85.2 :=
  card_regen (ls := [[0], [2, 0, 2], [1], [2, 1, 2], [2], [0, 2, 0], [1, 2, 1], [0, 1, 2, 0, 1]]) (by decide +kernel) r92_ok

def t86 : Gens × ℕ := ([([(6,8),(7,9)],true), ([(4,5)],false), ([(0,1),(2,4),(3,5),(8,9)],true)], r93.2)
theorem t86_ok : Nat.card {f : D 10 // ∀ g ∈ t86.1, gEl 10 g • f = f} = t86.2 :=
  card_regen (ls := [[0], [2, 0, 2], [1], [2, 1, 2], [2], [0, 2, 0], [1, 2, 1], [0, 1, 2, 0, 1]]) (by decide +kernel) r93_ok

def t87 : Gens × ℕ := ([([(6,8),(7,9),(8,9)],true), ([(4,5)],false), ([(0,1),(2,4),(3,5),(8,9)],true)], r94.2)
theorem t87_ok : Nat.card {f : D 10 // ∀ g ∈ t87.1, gEl 10 g • f = f} = t87.2 :=
  card_regen (ls := [[0], [0, 0, 0], [1], [2, 1, 2], [2], [0, 0, 2], [1, 2, 1], [0, 0, 1, 2, 1]]) (by decide +kernel) r94_ok

def t88 : Gens × ℕ := ([([(4,5)],false), ([(0,1),(6,8),(7,9),(8,9)],false), ([(2,4),(3,5),(6,8),(7,9)],true)], r95.2)
theorem t88_ok : Nat.card {f : D 10 // ∀ g ∈ t88.1, gEl 10 g • f = f} = t88.2 :=
  card_regen (ls := [[0], [2, 0, 2], [1], [1, 1, 1], [2], [1, 1, 2], [0, 2, 0], [0, 1, 1, 2, 0]]) (by decide +kernel) r95_ok

def t89 : Gens × ℕ := ([([(0,1)],false), ([(6,8),(7,9)],false), ([(4,5),(8,9)],false), ([(2,3),(8,9)],false)], r96.2)
theorem t89_ok : Nat.card {f : D 10 // ∀ g ∈ t89.1, gEl 10 g • f = f} = t89.2 :=
  card_regen (ls := [[0], [1], [2, 1, 2], [2], [1, 2, 1], [3], [1, 3, 1]]) (by decide +kernel) r96_ok

def t90 : Gens × ℕ := ([([(0,1)],false), ([(6,8),(7,9)],false), ([(4,5),(8,9)],true), ([(2,3),(8,9)],true)], r97.2)
theorem t90_ok : Nat.card {f : D 10 // ∀ g ∈ t90.1, gEl 10 g • f = f} = t90.2 :=
  card_regen (ls := [[0], [1], [2, 1, 2], [2], [1, 2, 1], [3], [1, 3, 1]]) (by decide +kernel) r97_ok

def t91 : Gens × ℕ := ([([(0,1)],false), ([(6,8),(7,9),(8,9)],false), ([(4,5),(8,9)],false), ([(2,3),(8,9)],false)], r98.2)
theorem t91_ok : Nat.card {f : D 10 // ∀ g ∈ t91.1, gEl 10 g • f = f} = t91.2 :=
  card_regen (ls := [[0], [1], [1, 1, 1], [2], [1, 1, 2], [3], [1, 1, 3]]) (by decide +kernel) r98_ok

def t92 : Gens × ℕ := ([([(0,1)],false), ([(6,8),(7,9),(8,9)],false), ([(4,5),(8,9)],true), ([(2,3),(8,9)],true)], r99.2)
theorem t92_ok : Nat.card {f : D 10 // ∀ g ∈ t92.1, gEl 10 g • f = f} = t92.2 :=
  card_regen (ls := [[0], [1], [1, 1, 1], [2], [1, 1, 2], [3], [1, 1, 3]]) (by decide +kernel) r99_ok

def t93 : Gens × ℕ := ([([(0,1)],false), ([(8,9)],true), ([(4,5),(6,8),(7,9)],false), ([(2,3),(6,8),(7,9)],false)], r100.2)
theorem t93_ok : Nat.card {f : D 10 // ∀ g ∈ t93.1, gEl 10 g • f = f} = t93.2 :=
  card_regen (ls := [[0], [1], [2, 1, 2], [2], [1, 2, 1], [3], [1, 3, 1]]) (by decide +kernel) r100_ok

def t94 : Gens × ℕ := ([([(0,1)],false), ([(8,9)],true), ([(4,5),(6,8),(7,9)],true), ([(2,3),(6,8),(7,9)],true)], r101.2)
theorem t94_ok : Nat.card {f : D 10 // ∀ g ∈ t94.1, gEl 10 g • f = f} = t94.2 :=
  card_regen (ls := [[0], [1], [2, 1, 2], [2], [1, 2, 1], [3], [1, 3, 1]]) (by decide +kernel) r101_ok

def t95 : Gens × ℕ := ([([(0,1)],false), ([(6,8),(7,9)],false), ([(2,6),(3,7),(4,8),(5,9)],false), ([(2,7),(3,6),(4,9),(5,8)],false)], r102.2)
theorem t95_ok : Nat.card {f : D 10 // ∀ g ∈ t95.1, gEl 10 g • f = f} = t95.2 :=
  card_regen (ls := [[0], [1], [2, 1, 2], [2], [3], [1, 2, 1], [1, 3, 1]]) (by decide +kernel) r102_ok

def t96 : Gens × ℕ := ([([(2,6),(3,7),(4,8),(5,9)],false), ([(6,7),(8,9)],false), ([(6,8),(7,9)],false)], r104.2)
theorem t96_ok : Nat.card {f : D 10 // ∀ g ∈ t96.1, gEl 10 g • f = f} = t96.2 :=
  card_regen (ls := [[0], [1, 0, 1], [2, 0, 2], [1, 2, 0, 1, 2], [1], [2], [1, 2], [0, 1, 0], [0, 2, 0], [0, 1, 2, 0]]) (by decide +kernel) r104_ok

def t97 : Gens × ℕ := ([([(2,6),(3,7),(4,8),(5,9)],false), ([(0,1),(6,7),(8,9)],false), ([(0,1),(6,9),(7,8)],false)], r105.2)
theorem t97_ok : Nat.card {f : D 10 // ∀ g ∈ t97.1, gEl 10 g • f = f} = t97.2 :=
  card_regen (ls := [[0], [1, 0, 1], [1, 2, 0, 1, 2], [2, 0, 2], [1], [2], [0, 1, 0], [0, 2, 0]]) (by decide +kernel) r105_ok

def t98 : Gens × ℕ := ([([(4,5),(6,7),(8,9)],false), ([(4,6),(5,7),(8,9)],false), ([(4,7),(5,6),(8,9)],false), ([(0,1),(2,3),(8,9)],false), ([(0,2),(1,3),(8,9)],false)], r107.2)
theorem t98_ok : Nat.card {f : D 10 // ∀ g ∈ t98.1, gEl 10 g • f = f} = t98.2 :=
  card_regen (ls := [[0], [1], [2], [3], [4], [0, 1, 2, 3, 4]]) (by decide +kernel) r107_ok

def t99 : Gens × ℕ := ([([(0,1)],false), ([(2,4),(3,5)],false), ([(4,5),(6,7),(8,9)],false), ([(4,5),(6,9),(7,8)],false)], r108.2)
theorem t99_ok : Nat.card {f : D 10 // ∀ g ∈ t99.1, gEl 10 g • f = f} = t99.2 :=
  card_regen (ls := [[0], [1], [2, 1, 2], [2], [3], [1, 2, 1], [1, 3, 1]]) (by decide +kernel) r108_ok

def t100 : Gens × ℕ := ([([(6,8),(7,9),(8,9)],false), ([(0,1),(2,3),(4,5)],false), ([(0,1),(2,4),(3,5)],false), ([(0,1),(2,5),(3,4)],false)], r109.2)
theorem t100_ok : Nat.card {f : D 10 // ∀ g ∈ t100.1, gEl 10 g • f = f} = t100.2 :=
  card_regen (ls := [[0], [0, 0, 0], [1], [2], [3]]) (by decide +kernel) r109_ok

def t101 : Gens × ℕ := ([([(0,1)],false), ([(2,4),(3,5)],false), ([(4,5),(6,8),(7,9),(8,9)],false)], r110.2)
theorem t101_ok : Nat.card {f : D 10 // ∀ g ∈ t101.1, gEl 10 g • f = f} = t101.2 :=
  card_regen (ls := [[0], [1], [2, 1, 2, 2, 2], [2], [2, 2, 2], [1, 2, 1], [1, 2, 1, 2, 2]]) (by decide +kernel) r110_ok

def t102 : Gens × ℕ := ([([(0,1)],false), ([(2,6),(3,7),(4,8),(5,9),(6,7),(8,9)],false), ([(2,6),(3,7),(4,8),(5,9),(6,9),(7,8)],false)], r111.2)
theorem t102_ok : Nat.card {f : D 10 // ∀ g ∈ t102.1, gEl 10 g • f = f} = t102.2 :=
  card_regen (ls := [[0], [1], [2], [1, 1, 1], [1, 1, 2], [1, 1, 1, 2, 1], [1, 1, 1, 2, 2], [1, 2, 1], [1, 2, 2]]) (by decide +kernel) r111_ok

def t103 : Gens × ℕ := ([([(0,1)],false), ([(6,8),(7,9),(8,9)],false), ([(2,3),(4,5),(8,9)],false), ([(2,5),(3,4),(8,9)],false)], r112.2)
theorem t103_ok : Nat.card {f : D 10 // ∀ g ∈ t103.1, gEl 10 g • f = f} = t103.2 :=
  card_regen (ls := [[0], [1], [1, 1, 1], [2], [1, 1, 2], [3], [1, 1, 3]]) (by decide +kernel) r112_ok

def t104 : Gens × ℕ := ([([],true), ([(6,8),(7,9)],false), ([(4,5),(8,9)],false), ([(2,3),(8,9)],false)], r113.2)
theorem t104_ok : Nat.card {f : D 10 // ∀ g ∈ t104.1, gEl 10 g • f = f} = t104.2 :=
  card_regen (ls := [[0], [1], [2, 1, 2], [2], [1, 2, 1], [3], [1, 3, 1]]) (by decide +kernel) r113_ok

def t105 : Gens × ℕ := ([([(6,7),(8,9)],true), ([(6,8),(7,9)],true), ([(6,9),(7,8)],true), ([(2,3),(4,5)],true), ([(2,4),(3,5)],true)], r114.2)
theorem t105_ok : Nat.card {f : D 10 // ∀ g ∈ t105.1, gEl 10 g • f = f} = t105.2 :=
  card_regen (ls := [[0], [1], [2], [3], [4], [0, 1, 2, 3, 4]]) (by decide +kernel) r114_ok

def t106 : Gens × ℕ := ([([],true), ([(2,4),(3,5)],false), ([(4,5),(6,7),(8,9)],false), ([(4,5),(6,9),(7,8)],false)], r115.2)
theorem t106_ok : Nat.card {f : D 10 // ∀ g ∈ t106.1, gEl 10 g • f = f} = t106.2 :=
  card_regen (ls := [[0], [1], [2, 1, 2], [2], [3], [1, 2, 1], [1, 3, 1]]) (by decide +kernel) r115_ok

def t107 : Gens × ℕ := ([([],true), ([(6,8),(7,9)],false), ([(2,3),(4,5),(8,9)],false), ([(0,1),(2,3),(8,9)],false)], r118.2)
theorem t107_ok : Nat.card {f : D 10 // ∀ g ∈ t107.1, gEl 10 g • f = f} = t107.2 :=
  card_regen (ls := [[0], [1], [2, 1, 2], [2], [1, 2, 1], [3], [1, 3, 1]]) (by decide +kernel) r118_ok

def t108 : Gens × ℕ := ([([],true), ([(6,8),(7,9),(8,9)],false), ([(2,3),(4,5),(8,9)],false), ([(2,5),(3,4),(8,9)],false)], r121.2)
theorem t108_ok : Nat.card {f : D 10 // ∀ g ∈ t108.1, gEl 10 g • f = f} = t108.2 :=
  card_regen (ls := [[0], [1], [1, 1, 1], [2], [1, 1, 2], [3], [1, 1, 3]]) (by decide +kernel) r121_ok

def t109 : Gens × ℕ := ([([(8,9)],true), ([(6,8),(7,9)],false), ([(4,5)],true), ([(2,3)],true)], r122.2)
theorem t109_ok : Nat.card {f : D 10 // ∀ g ∈ t109.1, gEl 10 g • f = f} = t109.2 :=
  card_regen (ls := [[0], [1, 0, 1], [1], [0, 1, 0], [2], [3]]) (by decide +kernel) r122_ok

def t110 : Gens × ℕ := ([([(2,3),(8,9)],false), ([(0,2),(1,3)],false), ([(4,5),(6,7)],false), ([(4,6),(5,7)],false)], r123.2)
theorem t110_ok : Nat.card {f : D 10 // ∀ g ∈ t110.1, gEl 10 g • f = f} = t110.2 :=
  card_regen (ls := [[0], [1, 0, 1], [1], [0, 1, 0], [2], [3], [2, 3]]) (by decide +kernel) r123_ok

def t111 : Gens × ℕ := ([([(2,4),(3,5)],false), ([(0,1),(6,7),(8,9)],false), ([(0,1),(6,9),(7,8)],false), ([(0,1),(4,5)],false)], r124.2)
theorem t111_ok : Nat.card {f : D 10 // ∀ g ∈ t111.1, gEl 10 g • f = f} = t111.2 :=
  card_regen (ls := [[0], [3, 0, 3], [1], [2], [3], [0, 3, 0]]) (by decide +kernel) r124_ok

def t112 : Gens × ℕ := ([([(6,8),(7,9)],false), ([(0,1),(2,3),(4,5),(8,9)],false), ([(2,3),(4,5)],false), ([(0,1),(4,5)],false)], r125.2)
theorem t112_ok : Nat.card {f : D 10 // ∀ g ∈ t112.1, gEl 10 g • f = f} = t112.2 :=
  card_regen (ls := [[0], [1, 0, 1], [1], [0, 1, 0], [2], [3], [2, 3]]) (by decide +kernel) r125_ok

def t113 : Gens × ℕ := ([([(6,8),(7,9),(8,9)],false), ([(2,4),(3,5)],false), ([(0,1),(4,5)],false)], r126.2)
theorem t113_ok : Nat.card {f : D 10 // ∀ g ∈ t113.1, gEl 10 g • f = f} = t113.2 :=
  card_regen (ls := [[0], [0, 0, 0], [1], [2, 1, 2], [2], [1, 2, 1]]) (by decide +kernel) r126_ok

def t114 : Gens × ℕ := ([([(6,8),(7,9)],false), ([(4,5),(8,9)],false), ([(2,3)],true), ([(0,1)],true)], r127.2)
theorem t114_ok : Nat.card {f : D 10 // ∀ g ∈ t114.1, gEl 10 g • f = f} = t114.2 :=
  card_regen (ls := [[0], [1, 0, 1], [1], [0, 1, 0], [2], [3]]) (by decide +kernel) r127_ok

def t115 : Gens × ℕ := ([([(2,3),(4,5)],true), ([(0,1)],true), ([(6,8),(7,9)],false), ([(4,5),(8,9)],false)], r128.2)
theorem t115_ok : Nat.card {f : D 10 // ∀ g ∈ t115.1, gEl 10 g • f = f} = t115.2 :=
  card_regen (ls := [[0], [1], [2], [3, 2, 3], [3], [2, 3, 2]]) (by decide +kernel) r128_ok

def t116 : Gens × ℕ := ([([(2,4),(3,5)],false), ([(0,1),(6,8),(7,9),(8,9)],false), ([(0,1),(4,5)],false)], r129.2)
theorem t116_ok : Nat.card {f : D 10 // ∀ g ∈ t116.1, gEl 10 g • f = f} = t116.2 :=
  card_regen (ls := [[0], [2, 0, 2], [1], [1, 1, 1], [2], [0, 2, 0]]) (by decide +kernel) r129_ok

def t117 : Gens × ℕ := ([([(6,8),(7,9)],false), ([(4,5),(8,9)],false), ([(2,3),(4,5)],true), ([(0,1),(4,5)],true)], r130.2)
theorem t117_ok : Nat.card {f : D 10 // ∀ g ∈ t117.1, gEl 10 g • f = f} = t117.2 :=
  card_regen (ls := [[0], [1, 0, 1], [1], [0, 1, 0], [2], [3]]) (by decide +kernel) r130_ok

def t118 : Gens × ℕ := ([([(4,5)],true), ([(2,4),(3,5)],false), ([(6,7),(8,9)],false), ([(6,8),(7,9)],false)], r131.2)
theorem t118_ok : Nat.card {f : D 10 // ∀ g ∈ t118.1, gEl 10 g • f = f} = t118.2 :=
  card_regen (ls := [[0], [1, 0, 1], [1], [0, 1, 0], [2], [3], [2, 3]]) (by decide +kernel) r131_ok

def t119 : Gens × ℕ := ([([(6,7),(8,9)],true), ([(6,9),(7,8)],true), ([(4,5)],true), ([(2,4),(3,5)],false)], r132.2)
theorem t119_ok : Nat.card {f : D 10 // ∀ g ∈ t119.1, gEl 10 g • f = f} = t119.2 :=
  card_regen (ls := [[0], [1], [2], [3, 2, 3], [3], [2, 3, 2]]) (by decide +kernel) r132_ok

def t120 : Gens × ℕ := ([([(6,8),(7,9),(8,9)],false), ([(4,5)],true), ([(2,4),(3,5)],false)], r133.2)
theorem t120_ok : Nat.card {f : D 10 // ∀ g ∈ t120.1, gEl 10 g • f = f} = t120.2 :=
  card_regen (ls := [[0], [0, 0, 0], [1], [2, 1, 2], [2], [1, 2, 1]]) (by decide +kernel) r133_ok

def t121 : Gens × ℕ := ([([(8,9)],true), ([(6,8),(7,9)],false), ([(2,3),(4,5)],false), ([(0,1),(4,5)],false)], r134.2)
theorem t121_ok : Nat.card {f : D 10 // ∀ g ∈ t121.1, gEl 10 g • f = f} = t121.2 :=
  card_regen (ls := [[0], [1, 0, 1], [1], [0, 1, 0], [2], [3], [2, 3]]) (by decide +kernel) r134_ok

def t122 : Gens × ℕ := ([([(8,9)],true), ([(6,8),(7,9)],false), ([(2,3),(4,5)],true), ([(0,1),(2,3)],true)], r135.2)
theorem t122_ok : Nat.card {f : D 10 // ∀ g ∈ t122.1, gEl 10 g • f = f} = t122.2 :=
  card_regen (ls := [[0], [1, 0, 1], [1], [0, 1, 0], [2], [3]]) (by decide +kernel) r135_ok

def t123 : Gens × ℕ := ([([(0,1),(2,6),(3,7),(4,8),(5,9)],false), ([(6,7),(8,9)],false), ([(6,8),(7,9)],false)], r137.2)
theorem t123_ok : Nat.card {f : D 10 // ∀ g ∈ t123.1, gEl 10 g • f = f} = t123.2 :=
  card_regen (ls := [[0], [1, 0, 1], [2, 0, 2], [1, 2, 0, 1, 2], [1], [2], [1, 2], [0, 1, 0], [0, 2, 0], [0, 1, 2, 0]]) (by decide +kernel) r137_ok

def t124 : Gens × ℕ := ([([(0,1),(6,7),(8,9)],false), ([(0,1),(6,9),(7,8)],false), ([(0,1),(2,6),(3,7),(4,8),(5,9)],false)], r138.2)
theorem t124_ok : Nat.card {f : D 10 // ∀ g ∈ t124.1, gEl 10 g • f = f} = t124.2 :=
  card_regen (ls := [[0], [1], [2, 0, 2], [2, 1, 2], [2], [0, 2, 0], [0, 1, 2, 0, 1], [1, 2, 1]]) (by decide +kernel) r138_ok

def t125 : Gens × ℕ := ([([(6,8),(7,9)],false), ([(2,4),(3,5)],false), ([(4,5),(8,9)],false)], r141.2)
theorem t125_ok : Nat.card {f : D 10 // ∀ g ∈ t125.1, gEl 10 g • f = f} = t125.2 :=
  card_regen (ls := [[0], [2, 0, 2], [1], [2, 1, 2], [2], [0, 2, 0], [1, 2, 1], [0, 1, 2, 0, 1]]) (by decide +kernel) r141_ok

def t126 : Gens × ℕ := ([([(4,6),(5,7)],false), ([(0,2),(1,3)],false), ([(2,3),(6,7),(8,9)],false)], r142.2)
theorem t126_ok : Nat.card {f : D 10 // ∀ g ∈ t126.1, gEl 10 g • f = f} = t126.2 :=
  card_regen (ls := [[0], [2, 0, 2], [1], [2, 1, 2], [2], [0, 2, 0], [1, 2, 1], [0, 1, 2, 0, 1]]) (by decide +kernel) r142_ok

def t127 : Gens × ℕ := ([([(6,8),(7,9)],false), ([(2,4),(3,5)],false), ([(4,5),(8,9)],true)], r143.2)
theorem t127_ok : Nat.card {f : D 10 // ∀ g ∈ t127.1, gEl 10 g • f = f} = t127.2 :=
  card_regen (ls := [[0], [2, 0, 2], [1], [2, 1, 2], [2], [0, 2, 0], [1, 2, 1], [0, 1, 2, 0, 1]]) (by decide +kernel) r143_ok

def t128 : Gens × ℕ := ([([(6,8),(7,9),(8,9)],false), ([(2,4),(3,5)],false), ([(4,5),(8,9)],false)], r144.2)
theorem t128_ok : Nat.card {f : D 10 // ∀ g ∈ t128.1, gEl 10 g • f = f} = t128.2 :=
  card_regen (ls := [[0], [0, 0, 0], [1], [2, 1, 2], [2], [0, 0, 2], [1, 2, 1], [0, 0, 1, 2, 1]]) (by decide +kernel) r144_ok

def t129 : Gens × ℕ := ([([(2,4),(3,5)],false), ([(0,1),(6,8),(7,9)],false), ([(4,5),(8,9)],false)], r145.2)
theorem t129_ok : Nat.card {f : D 10 // ∀ g ∈ t129.1, gEl 10 g • f = f} = t129.2 :=
  card_regen (ls := [[0], [2, 0, 2], [1], [2, 1, 2], [2], [1, 2, 1], [0, 2, 0], [0, 1, 2, 0, 1]]) (by decide +kernel) r145_ok

def t130 : Gens × ℕ := ([([(6,8),(7,9)],true), ([(2,4),(3,5)],false), ([(4,5),(8,9)],false)], r146.2)
theorem t130_ok : Nat.card {f : D 10 // ∀ g ∈ t130.1, gEl 10 g • f = f} = t130.2 :=
  card_regen (ls := [[0], [2, 0, 2], [1], [2, 1, 2], [2], [0, 2, 0], [1, 2, 1], [0, 1, 2, 0, 1]]) (by decide +kernel) r146_ok

def t131 : Gens × ℕ := ([([(2,4),(3,5)],false), ([(0,1),(6,8),(7,9),(8,9)],false), ([(4,5),(8,9)],false)], r147.2)
theorem t131_ok : Nat.card {f : D 10 // ∀ g ∈ t131.1, gEl 10 g • f = f} = t131.2 :=
  card_regen (ls := [[0], [2, 0, 2], [1], [1, 1, 1], [2], [1, 1, 2], [0, 2, 0], [0, 1, 1, 2, 0]]) (by decide +kernel) r147_ok

def t132 : Gens × ℕ := ([([(6,8),(7,9),(8,9)],true), ([(2,4),(3,5)],false), ([(4,5),(8,9)],false)], r148.2)
theorem t132_ok : Nat.card {f : D 10 // ∀ g ∈ t132.1, gEl 10 g • f = f} = t132.2 :=
  card_regen (ls := [[0], [0, 0, 0], [1], [2, 1, 2], [2], [0, 0, 2], [1, 2, 1], [0, 0, 1, 2, 1]]) (by decide +kernel) r148_ok

def t133 : Gens × ℕ := ([([(2,4),(3,5)],false), ([(0,1),(8,9)],false), ([(4,5),(6,8),(7,9)],false)], r149.2)
theorem t133_ok : Nat.card {f : D 10 // ∀ g ∈ t133.1, gEl 10 g • f = f} = t133.2 :=
  card_regen (ls := [[0], [2, 0, 2], [1], [2, 1, 2], [2], [1, 2, 1], [0, 2, 0], [0, 1, 2, 0, 1]]) (by decide +kernel) r149_ok

def t134 : Gens × ℕ := ([([(8,9)],true), ([(2,4),(3,5)],false), ([(4,5),(6,8),(7,9)],false)], r150.2)
theorem t134_ok : Nat.card {f : D 10 // ∀ g ∈ t134.1, gEl 10 g • f = f} = t134.2 :=
  card_regen (ls := [[0], [2, 0, 2], [1], [2, 1, 2], [2], [0, 2, 0], [1, 2, 1], [0, 1, 2, 0, 1]]) (by decide +kernel) r150_ok

def t135 : Gens × ℕ := ([([(2,4),(3,5)],false), ([(0,1),(6,8),(7,9),(8,9)],false), ([(4,5),(6,8),(7,9)],false)], r151.2)
theorem t135_ok : Nat.card {f : D 10 // ∀ g ∈ t135.1, gEl 10 g • f = f} = t135.2 :=
  card_regen (ls := [[0], [2, 0, 2], [1], [1, 1, 1], [2], [1, 1, 2], [0, 2, 0], [0, 1, 1, 2, 0]]) (by decide +kernel) r151_ok

def t136 : Gens × ℕ := ([([(6,8),(7,9),(8,9)],true), ([(2,4),(3,5)],false), ([(4,5),(8,9)],true)], r152.2)
theorem t136_ok : Nat.card {f : D 10 // ∀ g ∈ t136.1, gEl 10 g • f = f} = t136.2 :=
  card_regen (ls := [[0], [0, 0, 0], [1], [2, 1, 2], [2], [0, 0, 2], [1, 2, 1], [0, 0, 1, 2, 1]]) (by decide +kernel) r152_ok

def t137 : Gens × ℕ := ([([(6,8),(7,9),(8,9)],false), ([(0,1),(8,9)],false), ([(2,3),(4,5)],false), ([(2,4),(3,5)],false)], r153.2)
theorem t137_ok : Nat.card {f : D 10 // ∀ g ∈ t137.1, gEl 10 g • f = f} = t137.2 :=
  card_regen (ls := [[0], [0, 0, 0], [1], [0, 0, 1], [2], [3], [2, 3]]) (by decide +kernel) r153_ok

def t138 : Gens × ℕ := ([([(6,8),(7,9),(8,9)],false), ([(2,4),(3,5)],false), ([(0,1),(4,5),(8,9)],false)], r155.2)
theorem t138_ok : Nat.card {f : D 10 // ∀ g ∈ t138.1, gEl 10 g • f = f} = t138.2 :=
  card_regen (ls := [[0], [0, 0, 0], [1], [2, 1, 2], [2], [0, 0, 2], [1, 2, 1], [0, 0, 1, 2, 1]]) (by decide +kernel) r155_ok

def t139 : Gens × ℕ := ([([(6,8),(7,9),(8,9)],false), ([(2,4),(3,5)],false), ([(4,5),(8,9)],true)], r156.2)
theorem t139_ok : Nat.card {f : D 10 // ∀ g ∈ t139.1, gEl 10 g • f = f} = t139.2 :=
  card_regen (ls := [[0], [0, 0, 0], [1], [2, 1, 2], [2], [0, 0, 2], [1, 2, 1], [0, 0, 1, 2, 1]]) (by decide +kernel) r156_ok

def t140 : Gens × ℕ := ([([(2,4),(3,5)],false), ([(0,1),(8,9)],false), ([(4,5),(6,8),(7,9),(8,9)],false)], r157.2)
theorem t140_ok : Nat.card {f : D 10 // ∀ g ∈ t140.1, gEl 10 g • f = f} = t140.2 :=
  card_regen (ls := [[0], [1, 2, 0, 1, 2], [1], [1, 2, 2], [2], [1, 2, 1], [0, 2, 0], [0, 1, 2, 0, 1]]) (by decide +kernel) r157_ok

def t141 : Gens × ℕ := ([([(2,4),(3,5)],false), ([(0,1),(6,8),(7,9)],false), ([(4,5),(6,8),(7,9),(8,9)],false)], r159.2)
theorem t141_ok : Nat.card {f : D 10 // ∀ g ∈ t141.1, gEl 10 g • f = f} = t141.2 :=
  card_regen (ls := [[0], [1, 2, 0, 1, 2], [1], [1, 2, 2], [2], [1, 2, 1], [0, 2, 0], [0, 1, 2, 0, 1]]) (by decide +kernel) r159_ok

def t142 : Gens × ℕ := ([([(6,8),(7,9),(8,9)],false), ([(0,1),(8,9)],false), ([(0,1),(2,3),(4,5)],false), ([(0,1),(2,5),(3,4)],false)], r169.2)
theorem t142_ok : Nat.card {f : D 10 // ∀ g ∈ t142.1, gEl 10 g • f = f} = t142.2 :=
  card_regen (ls := [[0], [0, 0, 0], [1], [0, 0, 1], [2], [3]]) (by decide +kernel) r169_ok

def t143 : Gens × ℕ := ([([(8,9)],true), ([(6,8),(7,9)],true), ([(2,3),(4,5)],true), ([(2,5),(3,4)],true)], r170.2)
theorem t143_ok : Nat.card {f : D 10 // ∀ g ∈ t143.1, gEl 10 g • f = f} = t143.2 :=
  card_regen (ls := [[0], [1, 0, 1], [1], [0, 1, 0], [2], [3]]) (by decide +kernel) r170_ok

def t144 : Gens × ℕ := ([([(8,9)],false), ([(2,3),(6,7)],false), ([(2,3),(4,5)],false), ([(0,2),(1,3),(4,6),(5,7)],false)], r171.2)
theorem t144_ok : Nat.card {f : D 10 // ∀ g ∈ t144.1, gEl 10 g • f = f} = t144.2 :=
  card_regen (ls := [[0], [1], [2], [3, 2, 3], [3, 1, 3], [3], [1, 2, 3], [1, 3, 2], [1, 3, 1]]) (by decide +kernel) r171_ok

def t145 : Gens × ℕ := ([([(0,1)],false), ([(4,5),(6,9),(7,8)],false), ([(2,6),(3,7),(4,8),(5,9)],false)], r172.2)
theorem t145_ok : Nat.card {f : D 10 // ∀ g ∈ t145.1, gEl 10 g • f = f} = t145.2 :=
  card_regen (ls := [[0], [1], [2, 1, 2, 1, 2, 1, 2], [1, 2, 1, 2, 1], [2, 1, 2], [2], [1, 2, 1, 2, 1, 2, 1], [2, 1, 2, 1, 2], [1, 2, 1]]) (by decide +kernel) r172_ok

def t146 : Gens × ℕ := ([([(0,1)],false), ([(6,7),(8,9)],false), ([(2,6),(3,7),(4,8),(5,9)],false), ([(2,8),(3,9),(4,7),(5,6)],false)], r173.2)
theorem t146_ok : Nat.card {f : D 10 // ∀ g ∈ t146.1, gEl 10 g • f = f} = t146.2 :=
  card_regen (ls := [[0], [1], [2, 1, 2], [2], [1, 2, 1], [3], [1, 3, 1]]) (by decide +kernel) r173_ok

def t147 : Gens × ℕ := ([([],true), ([(4,5),(8,9)],false), ([(4,5),(6,7)],false), ([(2,4),(3,5),(6,8),(7,9)],false)], r174.2)
theorem t147_ok : Nat.card {f : D 10 // ∀ g ∈ t147.1, gEl 10 g • f = f} = t147.2 :=
  card_regen (ls := [[0], [1], [2], [3, 2, 3], [3, 1, 3], [3], [1, 2, 3], [1, 3, 2], [1, 3, 1]]) (by decide +kernel) r174_ok

def t148 : Gens × ℕ := ([([(6,8),(7,9),(8,9)],false), ([(2,6),(3,7),(4,8),(5,9)],false)], r177.2)
theorem t148_ok : Nat.card {f : D 10 // ∀ g ∈ t148.1, gEl 10 g • f = f} = t148.2 :=
  card_regen (ls := [[0], [0, 0, 0], [1, 0, 1], [1, 0, 0, 0, 1], [1], [0, 0, 1, 0, 0], [0, 1, 0, 0, 0], [0, 0, 0, 1, 0]]) (by decide +kernel) r177_ok

def t149 : Gens × ℕ := ([([(6,7),(8,9)],false), ([(2,3),(8,9)],false), ([(0,2),(1,3),(4,6),(5,7)],false)], r178.2)
theorem t149_ok : Nat.card {f : D 10 // ∀ g ∈ t149.1, gEl 10 g • f = f} = t149.2 :=
  card_regen (ls := [[0], [2, 0, 2], [1], [2, 1, 2], [2], [0, 2, 0], [1, 2, 1], [0, 1, 2, 0, 1]]) (by decide +kernel) r178_ok

def t150 : Gens × ℕ := ([([(8,9)],true), ([(4,5)],true), ([(2,4),(3,5),(6,8),(7,9)],false)], r179.2)
theorem t150_ok : Nat.card {f : D 10 // ∀ g ∈ t150.1, gEl 10 g • f = f} = t150.2 :=
  card_regen (ls := [[0], [2, 0, 2], [1], [2, 1, 2], [2], [0, 2, 0], [1, 2, 1], [0, 1, 2, 0, 1]]) (by decide +kernel) r179_ok

def t151 : Gens × ℕ := ([([(2,4),(3,5),(6,8),(7,9)],false), ([(2,4),(3,5),(6,9),(7,8)],false), ([(2,6),(3,7),(4,8),(5,9)],false), ([(2,6),(3,7),(4,9),(5,8)],false)], r182.2)
theorem t151_ok : Nat.card {f : D 10 // ∀ g ∈ t151.1, gEl 10 g • f = f} = t151.2 :=
  card_regen (ls := [[0], [1], [2, 1, 2], [3, 0, 3], [2], [3], [0, 3, 0], [1, 2, 1], [0, 2], [0, 1, 3, 0], [1, 3], [0, 1, 2, 1]]) (by decide +kernel) r182_ok

def t152 : Gens × ℕ := ([([(2,4),(3,5),(6,8),(7,9)],false), ([(2,8),(3,9),(4,6),(5,7)],false), ([(0,1),(6,7),(8,9)],false), ([(0,1),(4,5),(6,7)],false)], r183.2)
theorem t152_ok : Nat.card {f : D 10 // ∀ g ∈ t152.1, gEl 10 g • f = f} = t152.2 :=
  card_regen (ls := [[0], [3, 0, 3], [1], [2, 1, 2], [2], [3], [0, 3, 0], [1, 2, 1]]) (by decide +kernel) r183_ok

def t153 : Gens × ℕ := ([([(2,4),(3,5),(6,8),(7,9),(8,9)],false), ([(2,8),(3,9),(4,6),(5,7),(8,9)],false)], r185.2)
theorem t153_ok : Nat.card {f : D 10 // ∀ g ∈ t153.1, gEl 10 g • f = f} = t153.2 :=
  card_regen (ls := [[0], [0, 0, 0], [0, 0, 1, 1, 0], [1, 1, 0], [0, 1, 1], [0, 0, 0, 1, 1], [1, 0, 1], [0, 0, 1, 0, 1], [1], [1, 0, 0], [0, 0, 1, 1, 1], [0, 1, 0], [1, 1, 1], [0, 0, 0, 1, 0], [0, 0, 1], [0, 0, 1, 0, 0]]) (by decide +kernel) r185_ok

def t154 : Gens × ℕ := ([([(0,1),(2,4),(3,5),(6,8),(7,9)],false), ([(0,1),(2,4),(3,5),(6,9),(7,8)],false), ([(0,1),(2,8),(3,9),(4,6),(5,7)],false), ([(0,1),(2,8),(3,9),(4,7),(5,6)],false)], r186.2)
theorem t154_ok : Nat.card {f : D 10 // ∀ g ∈ t154.1, gEl 10 g • f = f} = t154.2 :=
  card_regen (ls := [[0], [1], [2, 1, 2], [3, 0, 3], [2], [3], [0, 3, 0], [1, 2, 1]]) (by decide +kernel) r186_ok

def t155 : Gens × ℕ := ([([(2,4),(3,5),(6,8),(7,9)],true), ([(2,4),(3,5),(6,9),(7,8)],true), ([(2,8),(3,9),(4,6),(5,7)],true), ([(2,8),(3,9),(4,7),(5,6)],true)], r187.2)
theorem t155_ok : Nat.card {f : D 10 // ∀ g ∈ t155.1, gEl 10 g • f = f} = t155.2 :=
  card_regen (ls := [[0], [1], [2, 1, 2], [3, 0, 3], [2], [3], [0, 3, 0], [1, 2, 1]]) (by decide +kernel) r187_ok

def t156 : Gens × ℕ := ([([(0,1),(2,4),(3,5),(6,8),(7,9),(8,9)],false), ([(0,1),(2,8),(3,9),(4,6),(5,7),(8,9)],false)], r188.2)
theorem t156_ok : Nat.card {f : D 10 // ∀ g ∈ t156.1, gEl 10 g • f = f} = t156.2 :=
  card_regen (ls := [[0], [0, 0, 0], [0, 0, 1, 1, 0], [1, 1, 0], [0, 1, 1], [0, 0, 0, 1, 1], [1, 0, 1], [0, 0, 1, 0, 1], [1], [1, 0, 0], [0, 0, 1, 1, 1], [0, 1, 0], [1, 1, 1], [0, 0, 0, 1, 0], [0, 0, 1], [0, 0, 1, 0, 0]]) (by decide +kernel) r188_ok

def t157 : Gens × ℕ := ([([(2,4),(3,5),(6,8),(7,9),(8,9)],true), ([(2,8),(3,9),(4,6),(5,7),(8,9)],true)], r189.2)
theorem t157_ok : Nat.card {f : D 10 // ∀ g ∈ t157.1, gEl 10 g • f = f} = t157.2 :=
  card_regen (ls := [[0], [0, 0, 0], [0, 0, 1, 1, 0], [1, 1, 0], [0, 1, 1], [0, 0, 0, 1, 1], [1, 0, 1], [0, 0, 1, 0, 1], [1], [1, 0, 0], [0, 0, 1, 1, 1], [0, 1, 0], [1, 1, 1], [0, 0, 0, 1, 0], [0, 0, 1], [0, 0, 1, 0, 0]]) (by decide +kernel) r189_ok

def t158 : Gens × ℕ := ([([(2,6),(3,7),(4,8),(5,9)],false), ([(4,5),(6,8),(7,9)],false), ([(4,5),(6,9),(7,8)],false)], r190.2)
theorem t158_ok : Nat.card {f : D 10 // ∀ g ∈ t158.1, gEl 10 g • f = f} = t158.2 :=
  card_regen (ls := [[0], [1, 2, 0, 1, 2], [1, 0, 1], [2, 0, 2], [1], [2], [0, 1, 2, 0, 1], [0, 1, 2, 0, 2], [0, 1, 0], [0, 1, 0, 1, 2], [0, 2, 0], [0, 2, 0, 1, 2]]) (by decide +kernel) r190_ok

def t159 : Gens × ℕ := ([([(0,1),(6,7),(8,9)],false), ([(4,5),(6,9),(7,8)],false), ([(2,6),(3,7),(4,8),(5,9)],false)], r191.2)
theorem t159_ok : Nat.card {f : D 10 // ∀ g ∈ t159.1, gEl 10 g • f = f} = t159.2 :=
  card_regen (ls := [[0], [2, 0, 2], [1], [0, 1, 2, 0, 2], [0, 2, 0, 1, 2], [2, 1, 2], [2], [0, 2, 0], [0, 1, 2, 0, 1], [1, 2, 1]]) (by decide +kernel) r191_ok

def t160 : Gens × ℕ := ([([(2,6),(3,7),(4,8),(5,9)],false), ([(4,5),(6,8),(7,9),(8,9)],false)], r193.2)
theorem t160_ok : Nat.card {f : D 10 // ∀ g ∈ t160.1, gEl 10 g • f = f} = t160.2 :=
  card_regen (ls := [[0], [1, 1, 0, 1, 1], [1, 0, 1, 1, 1], [1, 1, 1, 0, 1], [1], [1, 1, 1], [0, 1, 1, 0, 1], [0, 1, 1, 0, 1, 1, 1], [0, 1, 0], [0, 1, 0, 1, 1], [0, 1, 1, 1, 0], [0, 1, 1, 1, 0, 1, 1]]) (by decide +kernel) r193_ok

def t161 : Gens × ℕ := ([([(2,6),(3,7),(4,8),(5,9)],false), ([(0,1),(4,5),(6,8),(7,9),(8,9)],false)], r194.2)
theorem t161_ok : Nat.card {f : D 10 // ∀ g ∈ t161.1, gEl 10 g • f = f} = t161.2 :=
  card_regen (ls := [[0], [1, 1, 0, 1, 1], [1, 0, 1, 1, 1], [1, 1, 1, 0, 1], [1], [1, 1, 1], [0, 1, 1, 0, 1], [0, 1, 1, 0, 1, 1, 1], [0, 1, 0], [0, 1, 0, 1, 1], [0, 1, 1, 1, 0], [0, 1, 1, 1, 0, 1, 1]]) (by decide +kernel) r194_ok

def t162 : Gens × ℕ := ([([(2,6),(3,7),(4,8),(5,9)],false), ([(2,8),(3,9),(4,7),(5,6)],false), ([(0,1),(4,5),(8,9)],false), ([(0,1),(4,5),(6,7)],false)], r196.2)
theorem t162_ok : Nat.card {f : D 10 // ∀ g ∈ t162.1, gEl 10 g • f = f} = t162.2 :=
  card_regen (ls := [[0], [1, 0, 1], [1], [0, 1, 0], [2], [3], [0, 3, 0], [1, 2, 1]]) (by decide +kernel) r196_ok

def t163 : Gens × ℕ := ([([(2,6),(3,7),(4,8),(5,9)],false), ([(0,1),(4,5),(6,8),(7,9)],false), ([(0,1),(4,5),(6,9),(7,8)],false)], r198.2)
theorem t163_ok : Nat.card {f : D 10 // ∀ g ∈ t163.1, gEl 10 g • f = f} = t163.2 :=
  card_regen (ls := [[0], [1, 2, 0, 1, 2], [1, 0, 1], [2, 0, 2], [1], [2], [0, 1, 2, 0, 1], [0, 1, 2, 0, 2], [0, 1, 0], [0, 1, 0, 1, 2], [0, 2, 0], [0, 2, 0, 1, 2]]) (by decide +kernel) r198_ok

def t164 : Gens × ℕ := ([([(8,9)],false), ([(4,6),(5,7),(6,7)],false), ([(0,2),(1,3),(2,3)],false)], r200.2)
theorem t164_ok : Nat.card {f : D 10 // ∀ g ∈ t164.1, gEl 10 g • f = f} = t164.2 :=
  card_regen (ls := [[0], [1], [1, 1, 1], [2], [2, 2, 2]]) (by decide +kernel) r200_ok

def t165 : Gens × ℕ := ([([(0,1)],false), ([(2,4),(3,5),(4,5)],false), ([(4,5),(6,8),(7,9),(8,9)],false)], r201.2)
theorem t165_ok : Nat.card {f : D 10 // ∀ g ∈ t165.1, gEl 10 g • f = f} = t165.2 :=
  card_regen (ls := [[0], [1], [1, 1, 1], [2], [2, 2, 2], [1, 1, 2], [1, 1, 2, 2, 2]]) (by decide +kernel) r201_ok

def t166 : Gens × ℕ := ([([(8,9)],false), ([(0,2),(1,3),(4,6),(5,7),(6,7)],false), ([(0,2),(1,3),(2,3),(4,6),(5,7)],false)], r202.2)
theorem t166_ok : Nat.card {f : D 10 // ∀ g ∈ t166.1, gEl 10 g • f = f} = t166.2 :=
  card_regen (ls := [[0], [1], [1, 1, 1], [2], [1, 1, 2], [1, 2, 1], [1, 1, 1, 2, 1], [1, 2, 2], [1, 1, 1, 2, 2]]) (by decide +kernel) r202_ok

def t167 : Gens × ℕ := ([([(0,1)],false), ([(2,6),(3,7),(4,8),(5,9),(6,8),(7,9),(8,9)],false), ([(2,6),(3,7),(4,8),(5,9),(6,9),(7,8),(8,9)],false)], r203.2)
theorem t167_ok : Nat.card {f : D 10 // ∀ g ∈ t167.1, gEl 10 g • f = f} = t167.2 :=
  card_regen (ls := [[0], [1], [2], [1, 1, 1, 1, 2], [1, 1, 1, 1, 1], [1, 1, 2], [1, 1, 1], [1, 2, 2], [1, 2, 1]]) (by decide +kernel) r203_ok

def t168 : Gens × ℕ := ([([(0,1)],false), ([(4,5),(6,8),(7,9)],false), ([(2,6),(3,7),(4,8),(5,9),(6,8),(7,9),(8,9)],false)], r204.2)
theorem t168_ok : Nat.card {f : D 10 // ∀ g ∈ t168.1, gEl 10 g • f = f} = t168.2 :=
  card_regen (ls := [[0], [1], [2, 1, 2], [2, 2, 1], [1, 2, 2], [2], [1, 2, 1, 2, 2], [1, 2, 1], [1, 2, 2, 1, 2]]) (by decide +kernel) r204_ok

def t169 : Gens × ℕ := ([([(8,9)],false), ([(2,3),(4,6),(5,7)],false), ([(2,3),(4,7),(5,6)],false), ([(0,2),(1,3),(6,7)],false)], r205.2)
theorem t169_ok : Nat.card {f : D 10 // ∀ g ∈ t169.1, gEl 10 g • f = f} = t169.2 :=
  card_regen (ls := [[0], [1], [2], [3, 2, 3], [3, 1, 3], [3], [1, 2, 3], [1, 3, 2], [1, 3, 1]]) (by decide +kernel) r205_ok

def t170 : Gens × ℕ := ([([(0,1)],false), ([(4,5),(6,8),(7,9)],false), ([(2,4),(3,5),(6,8),(7,9),(8,9)],false)], r206.2)
theorem t170_ok : Nat.card {f : D 10 // ∀ g ∈ t170.1, gEl 10 g • f = f} = t170.2 :=
  card_regen (ls := [[0], [1], [1, 2, 2], [2, 1, 2], [2, 1, 2, 2, 2], [2], [2, 2, 2], [1, 2, 1, 2, 2], [1, 2, 1]]) (by decide +kernel) r206_ok

def t171 : Gens × ℕ := ([([(8,9)],false), ([(2,3),(4,6),(5,7),(6,7)],false), ([(0,2),(1,3),(2,3),(6,7)],false)], r207.2)
theorem t171_ok : Nat.card {f : D 10 // ∀ g ∈ t171.1, gEl 10 g • f = f} = t171.2 :=
  card_regen (ls := [[0], [1], [1, 1, 1], [1, 2, 2], [1, 1, 1, 2, 2], [2], [1, 1, 2], [1, 2, 1], [1, 1, 1, 2, 1]]) (by decide +kernel) r207_ok

def t172 : Gens × ℕ := ([([(0,1)],false), ([(4,5),(6,8),(7,9),(8,9)],true), ([(2,4),(3,5),(4,5),(8,9)],true)], r208.2)
theorem t172_ok : Nat.card {f : D 10 // ∀ g ∈ t172.1, gEl 10 g • f = f} = t172.2 :=
  card_regen (ls := [[0], [1], [1, 1, 1], [1, 2, 2], [1, 1, 1, 2, 2], [2], [1, 1, 2], [1, 2, 1], [1, 1, 1, 2, 1]]) (by decide +kernel) r208_ok

def t173 : Gens × ℕ := ([([],true), ([(6,8),(7,9),(8,9)],false), ([(4,5),(8,9)],false), ([(2,3),(8,9)],false)], r211.2)
theorem t173_ok : Nat.card {f : D 10 // ∀ g ∈ t173.1, gEl 10 g • f = f} = t173.2 :=
  card_regen (ls := [[0], [1], [1, 1, 1], [2], [1, 1, 2], [3], [1, 1, 3]]) (by decide +kernel) r211_ok

def t174 : Gens × ℕ := ([([],true), ([(6,8),(7,9),(8,9)],false), ([(2,3),(4,5),(8,9)],false), ([(0,1),(2,3),(8,9)],false)], r214.2)
theorem t174_ok : Nat.card {f : D 10 // ∀ g ∈ t174.1, gEl 10 g • f = f} = t174.2 :=
  card_regen (ls := [[0], [1], [1, 1, 1], [2], [1, 1, 2], [3], [1, 1, 3]]) (by decide +kernel) r214_ok

def t175 : Gens × ℕ := ([([],true), ([(2,4),(3,5),(6,8),(7,9),(8,9)],false), ([(2,4),(3,5),(4,5),(6,8),(7,9)],false)], r216.2)
theorem t175_ok : Nat.card {f : D 10 // ∀ g ∈ t175.1, gEl 10 g • f = f} = t175.2 :=
  card_regen (ls := [[0], [1], [1, 1, 1], [2], [1, 1, 2], [1, 2, 1], [1, 1, 1, 2, 1], [1, 2, 2], [1, 1, 1, 2, 2]]) (by decide +kernel) r216_ok

def t176 : Gens × ℕ := ([([],true), ([(4,5),(8,9)],false), ([(2,3),(6,8),(7,9)],false), ([(0,1),(6,8),(7,9)],false)], r218.2)
theorem t176_ok : Nat.card {f : D 10 // ∀ g ∈ t176.1, gEl 10 g • f = f} = t176.2 :=
  card_regen (ls := [[0], [1], [2, 1, 2], [2], [1, 2, 1], [3], [1, 3, 1]]) (by decide +kernel) r218_ok

def t177 : Gens × ℕ := ([([],true), ([(4,5),(8,9)],false), ([(2,3),(6,8),(7,9),(8,9)],false), ([(0,1),(6,8),(7,9),(8,9)],false)], r219.2)
theorem t177_ok : Nat.card {f : D 10 // ∀ g ∈ t177.1, gEl 10 g • f = f} = t177.2 :=
  card_regen (ls := [[0], [1], [1, 2, 2], [2], [1, 2, 1], [3], [1, 3, 1]]) (by decide +kernel) r219_ok

def t178 : Gens × ℕ := ([([],true), ([(4,5),(6,8),(7,9)],false), ([(4,5),(6,9),(7,8)],false), ([(2,4),(3,5),(8,9)],false)], r222.2)
theorem t178_ok : Nat.card {f : D 10 // ∀ g ∈ t178.1, gEl 10 g • f = f} = t178.2 :=
  card_regen (ls := [[0], [1], [2], [3, 2, 3], [3, 1, 3], [3], [1, 2, 3], [1, 3, 2], [1, 3, 1]]) (by decide +kernel) r222_ok

def t179 : Gens × ℕ := ([([(8,9)],true), ([(6,8),(7,9)],true), ([(4,5)],true), ([(2,3)],true)], r228.2)
theorem t179_ok : Nat.card {f : D 10 // ∀ g ∈ t179.1, gEl 10 g • f = f} = t179.2 :=
  card_regen (ls := [[0], [1, 0, 1], [1], [0, 1, 0], [2], [3]]) (by decide +kernel) r228_ok

def t180 : Gens × ℕ := ([([(6,8),(7,9),(8,9)],false), ([(0,1),(2,3),(4,5),(8,9)],false), ([(2,3),(4,5)],false), ([(0,1),(4,5)],false)], r229.2)
theorem t180_ok : Nat.card {f : D 10 // ∀ g ∈ t180.1, gEl 10 g • f = f} = t180.2 :=
  card_regen (ls := [[0], [0, 0, 0], [1], [0, 0, 1], [2], [3], [2, 3]]) (by decide +kernel) r229_ok

def t181 : Gens × ℕ := ([([(6,8),(7,9),(8,9)],false), ([(2,4),(3,5),(4,5)],false), ([(0,1),(4,5)],false)], r230.2)
theorem t181_ok : Nat.card {f : D 10 // ∀ g ∈ t181.1, gEl 10 g • f = f} = t181.2 :=
  card_regen (ls := [[0], [0, 0, 0], [1], [1, 1, 1], [2], [1, 1, 2]]) (by decide +kernel) r230_ok

def t182 : Gens × ℕ := ([([(6,8),(7,9),(8,9)],false), ([(4,5),(8,9)],false), ([(2,3)],true), ([(0,1)],true)], r231.2)
theorem t182_ok : Nat.card {f : D 10 // ∀ g ∈ t182.1, gEl 10 g • f = f} = t182.2 :=
  card_regen (ls := [[0], [0, 0, 0], [1], [0, 0, 1], [2], [3]]) (by decide +kernel) r231_ok

def t183 : Gens × ℕ := ([([(2,3),(4,5)],true), ([(0,1)],true), ([(6,8),(7,9),(8,9)],false), ([(4,5),(8,9)],false)], r232.2)
theorem t183_ok : Nat.card {f : D 10 // ∀ g ∈ t183.1, gEl 10 g • f = f} = t183.2 :=
  card_regen (ls := [[0], [1], [2], [2, 2, 2], [3], [2, 2, 3]]) (by decide +kernel) r232_ok

def t184 : Gens × ℕ := ([([(2,4),(3,5),(4,5)],false), ([(0,1),(6,8),(7,9),(8,9)],false), ([(0,1),(4,5)],false)], r233.2)
theorem t184_ok : Nat.card {f : D 10 // ∀ g ∈ t184.1, gEl 10 g • f = f} = t184.2 :=
  card_regen (ls := [[0], [0, 0, 0], [1], [1, 1, 1], [2], [0, 0, 2]]) (by decide +kernel) r233_ok

def t185 : Gens × ℕ := ([([(6,8),(7,9),(8,9)],false), ([(4,5),(8,9)],false), ([(2,3),(4,5)],true), ([(0,1),(4,5)],true)], r234.2)
theorem t185_ok : Nat.card {f : D 10 // ∀ g ∈ t185.1, gEl 10 g • f = f} = t185.2 :=
  card_regen (ls := [[0], [0, 0, 0], [1], [0, 0, 1], [2], [3]]) (by decide +kernel) r234_ok

def t186 : Gens × ℕ := ([([(8,9)],true), ([(6,8),(7,9)],true), ([(2,3),(4,5)],true), ([(0,1),(2,3)],true)], r237.2)
theorem t186_ok : Nat.card {f : D 10 // ∀ g ∈ t186.1, gEl 10 g • f = f} = t186.2 :=
  card_regen (ls := [[0], [1, 0, 1], [1], [0, 1, 0], [2], [3]]) (by decide +kernel) r237_ok

def t187 : Gens × ℕ := ([([(6,8),(7,9),(8,9)],false), ([(0,1),(2,6),(3,7),(4,8),(5,9)],false)], r239.2)
theorem t187_ok : Nat.card {f : D 10 // ∀ g ∈ t187.1, gEl 10 g • f = f} = t187.2 :=
  card_regen (ls := [[0], [0, 0, 0], [1, 0, 1], [1, 0, 0, 0, 1], [1], [0, 0, 1, 0, 0], [0, 1, 0, 0, 0], [0, 0, 0, 1, 0]]) (by decide +kernel) r239_ok

def t188 : Gens × ℕ := ([([(6,8),(7,9),(8,9)],false), ([(2,4),(3,5),(4,5)],false), ([(4,5),(8,9)],false)], r241.2)
theorem t188_ok : Nat.card {f : D 10 // ∀ g ∈ t188.1, gEl 10 g • f = f} = t188.2 :=
  card_regen (ls := [[0], [0, 0, 0], [1], [1, 1, 1], [2], [0, 0, 2], [1, 1, 2], [0, 0, 1, 1, 2]]) (by decide +kernel) r241_ok

def t189 : Gens × ℕ := ([([(2,4),(3,5),(4,5)],false), ([(0,1),(6,8),(7,9)],false), ([(4,5),(8,9)],false)], r242.2)
theorem t189_ok : Nat.card {f : D 10 // ∀ g ∈ t189.1, gEl 10 g • f = f} = t189.2 :=
  card_regen (ls := [[0], [0, 0, 0], [1], [2, 1, 2], [2], [1, 2, 1], [0, 0, 2], [0, 0, 1, 2, 1]]) (by decide +kernel) r242_ok

def t190 : Gens × ℕ := ([([(6,8),(7,9)],true), ([(2,4),(3,5),(4,5)],false), ([(4,5),(8,9)],false)], r243.2)
theorem t190_ok : Nat.card {f : D 10 // ∀ g ∈ t190.1, gEl 10 g • f = f} = t190.2 :=
  card_regen (ls := [[0], [2, 0, 2], [1], [1, 1, 1], [2], [0, 2, 0], [1, 1, 2], [0, 1, 1, 2, 0]]) (by decide +kernel) r243_ok

def t191 : Gens × ℕ := ([([(2,4),(3,5),(4,5)],false), ([(0,1),(6,8),(7,9),(8,9)],false), ([(4,5),(8,9)],false)], r244.2)
theorem t191_ok : Nat.card {f : D 10 // ∀ g ∈ t191.1, gEl 10 g • f = f} = t191.2 :=
  card_regen (ls := [[0], [0, 0, 0], [1], [1, 1, 1], [2], [1, 1, 2], [0, 0, 2], [0, 0, 1, 1, 2]]) (by decide +kernel) r244_ok

def t192 : Gens × ℕ := ([([(6,8),(7,9),(8,9)],true), ([(2,4),(3,5),(4,5)],false), ([(4,5),(8,9)],false)], r245.2)
theorem t192_ok : Nat.card {f : D 10 // ∀ g ∈ t192.1, gEl 10 g • f = f} = t192.2 :=
  card_regen (ls := [[0], [0, 0, 0], [1], [1, 1, 1], [2], [0, 0, 2], [1, 1, 2], [0, 0, 1, 1, 2]]) (by decide +kernel) r245_ok

def t193 : Gens × ℕ := ([([(2,4),(3,5),(4,5)],false), ([(0,1),(8,9)],false), ([(4,5),(6,8),(7,9)],false)], r246.2)
theorem t193_ok : Nat.card {f : D 10 // ∀ g ∈ t193.1, gEl 10 g • f = f} = t193.2 :=
  card_regen (ls := [[0], [0, 0, 0], [1], [2, 1, 2], [2], [1, 2, 1], [0, 0, 2], [0, 0, 1, 2, 1]]) (by decide +kernel) r246_ok

def t194 : Gens × ℕ := ([([(2,4),(3,5),(4,5)],false), ([(0,1),(6,8),(7,9),(8,9)],false), ([(4,5),(6,8),(7,9)],false)], r248.2)
theorem t194_ok : Nat.card {f : D 10 // ∀ g ∈ t194.1, gEl 10 g • f = f} = t194.2 :=
  card_regen (ls := [[0], [0, 0, 0], [1], [1, 1, 1], [2], [1, 1, 2], [0, 0, 2], [0, 0, 1, 1, 2]]) (by decide +kernel) r248_ok

def t195 : Gens × ℕ := ([([(4,6),(5,7),(6,7)],false), ([(0,2),(1,3),(2,3)],false), ([(2,3),(6,7),(8,9)],false)], r250.2)
theorem t195_ok : Nat.card {f : D 10 // ∀ g ∈ t195.1, gEl 10 g • f = f} = t195.2 :=
  card_regen (ls := [[0], [0, 0, 0], [1], [1, 1, 1], [2], [0, 0, 2], [1, 1, 2], [0, 0, 1, 1, 2]]) (by decide +kernel) r250_ok

def t196 : Gens × ℕ := ([([(2,4),(3,5),(4,5)],false), ([(0,1),(8,9)],false), ([(4,5),(6,8),(7,9),(8,9)],false)], r252.2)
theorem t196_ok : Nat.card {f : D 10 // ∀ g ∈ t196.1, gEl 10 g • f = f} = t196.2 :=
  card_regen (ls := [[0], [0, 0, 0], [1], [1, 2, 2], [2], [1, 2, 1], [0, 0, 2], [0, 0, 1, 2, 1]]) (by decide +kernel) r252_ok

def t197 : Gens × ℕ := ([([(2,4),(3,5),(4,5)],false), ([(0,1),(6,8),(7,9)],false), ([(4,5),(6,8),(7,9),(8,9)],false)], r254.2)
theorem t197_ok : Nat.card {f : D 10 // ∀ g ∈ t197.1, gEl 10 g • f = f} = t197.2 :=
  card_regen (ls := [[0], [0, 0, 0], [1], [1, 2, 2], [2], [1, 2, 1], [0, 0, 2], [0, 0, 1, 2, 1]]) (by decide +kernel) r254_ok

def t198 : Gens × ℕ := ([([(6,7),(8,9)],false), ([(2,3),(8,9)],false), ([(0,2),(1,3),(4,6),(5,7),(8,9)],false)], r264.2)
theorem t198_ok : Nat.card {f : D 10 // ∀ g ∈ t198.1, gEl 10 g • f = f} = t198.2 :=
  card_regen (ls := [[0], [2, 0, 2], [1], [2, 1, 2], [2], [0, 2, 0], [1, 2, 1], [0, 1, 2, 0, 1]]) (by decide +kernel) r264_ok

def t199 : Gens × ℕ := ([([(8,9)],true), ([(4,5)],true), ([(2,4),(3,5),(6,8),(7,9)],true)], r265.2)
theorem t199_ok : Nat.card {f : D 10 // ∀ g ∈ t199.1, gEl 10 g • f = f} = t199.2 :=
  card_regen (ls := [[0], [2, 0, 2], [1], [2, 1, 2], [2], [0, 2, 0], [1, 2, 1], [0, 1, 2, 0, 1]]) (by decide +kernel) r265_ok

def t200 : Gens × ℕ := ([([(0,1),(2,8),(3,9),(4,6),(5,7)],false), ([(2,6),(3,7),(4,8),(5,9),(8,9)],false)], r266.2)
theorem t200_ok : Nat.card {f : D 10 // ∀ g ∈ t200.1, gEl 10 g • f = f} = t200.2 :=
  card_regen (ls := [[0], [1, 0, 1, 1, 1], [1, 1, 1, 0, 1], [1, 1, 0, 1, 1], [1], [0, 1, 1, 1, 0], [1, 1, 1], [0, 1, 1, 1, 0, 1, 1], [0, 1, 0], [0, 1, 1, 0, 1], [0, 1, 0, 1, 1], [0, 1, 1, 0, 1, 1, 1]]) (by decide +kernel) r266_ok

def t201 : Gens × ℕ := ([([(2,8),(3,9),(4,6),(5,7)],true), ([(2,4),(3,5),(6,8),(7,9),(8,9)],true)], r267.2)
theorem t201_ok : Nat.card {f : D 10 // ∀ g ∈ t201.1, gEl 10 g • f = f} = t201.2 :=
  card_regen (ls := [[0], [1, 0, 1, 1, 1], [1, 1, 1, 0, 1], [1, 1, 0, 1, 1], [1], [1, 1, 1], [0, 1, 1, 1, 0], [0, 1, 1, 1, 0, 1, 1], [0, 1, 0], [0, 1, 0, 1, 1], [0, 1, 1, 0, 1], [0, 1, 1, 0, 1, 1, 1]]) (by decide +kernel) r267_ok

def t202 : Gens × ℕ := ([([(4,5)],true), ([(0,1),(2,3)],true), ([(8,9)],true), ([(2,3),(6,8),(7,9)],true)], r268.2)
theorem t202_ok : Nat.card {f : D 10 // ∀ g ∈ t202.1, gEl 10 g • f = f} = t202.2 :=
  card_regen (ls := [[0], [1], [2], [3, 2, 3], [3], [2, 3, 2]]) (by decide +kernel) r268_ok

def t203 : Gens × ℕ := ([([(6,8),(7,9)],true), ([(4,5)],true), ([(0,1)],true), ([(2,3),(8,9)],true)], r269.2)
theorem t203_ok : Nat.card {f : D 10 // ∀ g ∈ t203.1, gEl 10 g • f = f} = t203.2 :=
  card_regen (ls := [[0], [3, 0, 3], [1], [2], [3], [0, 3, 0]]) (by decide +kernel) r269_ok

def t204 : Gens × ℕ := ([([(6,8),(7,9),(8,9)],true), ([(4,5)],true), ([(0,1)],true), ([(2,3),(8,9)],true)], r270.2)
theorem t204_ok : Nat.card {f : D 10 // ∀ g ∈ t204.1, gEl 10 g • f = f} = t204.2 :=
  card_regen (ls := [[0], [0, 0, 0], [1], [2], [3], [0, 0, 3]]) (by decide +kernel) r270_ok

def t205 : Gens × ℕ := ([([(6,8),(7,9)],true), ([(2,3),(8,9)],true), ([(2,3),(4,5)],true), ([(0,1),(2,3)],true)], r271.2)
theorem t205_ok : Nat.card {f : D 10 // ∀ g ∈ t205.1, gEl 10 g • f = f} = t205.2 :=
  card_regen (ls := [[0], [1, 0, 1], [1], [0, 1, 0], [2], [3]]) (by decide +kernel) r271_ok

def t206 : Gens × ℕ := ([([(6,8),(7,9),(8,9)],true), ([(2,3),(8,9)],true), ([(2,3),(4,5)],true), ([(0,1),(2,3)],true)], r272.2)
theorem t206_ok : Nat.card {f : D 10 // ∀ g ∈ t206.1, gEl 10 g • f = f} = t206.2 :=
  card_regen (ls := [[0], [0, 0, 0], [1], [0, 0, 1], [2], [3]]) (by decide +kernel) r272_ok

def t207 : Gens × ℕ := ([([(0,1),(6,8),(7,9)],false), ([(0,1),(4,5)],false), ([(2,4),(3,5),(8,9)],false)], r273.2)
theorem t207_ok : Nat.card {f : D 10 // ∀ g ∈ t207.1, gEl 10 g • f = f} = t207.2 :=
  card_regen (ls := [[0], [2, 0, 2], [1], [2, 1, 2], [2], [0, 2, 0], [1, 2, 1], [0, 1, 2, 0, 1]]) (by decide +kernel) r273_ok

def t208 : Gens × ℕ := ([([(0,1),(6,8),(7,9)],false), ([(0,1),(4,5)],false), ([(2,4),(3,5),(6,8),(7,9),(8,9)],false)], r274.2)
theorem t208_ok : Nat.card {f : D 10 // ∀ g ∈ t208.1, gEl 10 g • f = f} = t208.2 :=
  card_regen (ls := [[0], [0, 2, 2], [1], [0, 2, 0, 1, 2], [2], [0, 2, 0], [1, 2, 1], [0, 1, 2, 0, 1]]) (by decide +kernel) r274_ok

def t209 : Gens × ℕ := ([([(0,1),(6,8),(7,9),(8,9)],false), ([(0,1),(4,5)],false), ([(2,4),(3,5),(8,9)],false)], r276.2)
theorem t209_ok : Nat.card {f : D 10 // ∀ g ∈ t209.1, gEl 10 g • f = f} = t209.2 :=
  card_regen (ls := [[0], [0, 0, 0], [1], [2, 1, 2], [2], [0, 0, 2], [1, 2, 1], [0, 0, 1, 2, 1]]) (by decide +kernel) r276_ok

def t210 : Gens × ℕ := ([([(0,1),(6,8),(7,9),(8,9)],false), ([(0,1),(4,5)],false), ([(2,4),(3,5),(6,8),(7,9)],false)], r277.2)
theorem t210_ok : Nat.card {f : D 10 // ∀ g ∈ t210.1, gEl 10 g • f = f} = t210.2 :=
  card_regen (ls := [[0], [0, 0, 0], [1], [2, 1, 2], [2], [0, 0, 2], [1, 2, 1], [0, 0, 1, 2, 1]]) (by decide +kernel) r277_ok

def t211 : Gens × ℕ := ([([(2,6),(3,7),(4,8),(5,9),(6,8),(7,9)],false), ([(2,6),(3,7),(4,9),(5,8),(6,9),(7,8)],false)], r291.2)
theorem t211_ok : Nat.card {f : D 10 // ∀ g ∈ t211.1, gEl 10 g • f = f} = t211.2 :=
  card_regen (ls := [[0], [0, 0, 0, 1, 1], [1], [0, 0, 0, 1, 0], [0, 0, 1, 1, 1], [0, 0, 1, 0, 0], [0, 0, 1, 1, 0], [0, 0, 1, 0, 1], [0, 0, 0], [0, 1, 1], [0, 0, 1], [0, 1, 0], [1, 1, 1], [1, 0, 0], [1, 1, 0], [1, 0, 1]]) (by decide +kernel) r291_ok

def t212 : Gens × ℕ := ([([(0,1),(4,5),(8,9)],false), ([(2,6),(3,7),(4,8),(5,9),(6,8),(7,9)],false)], r294.2)
theorem t212_ok : Nat.card {f : D 10 // ∀ g ∈ t212.1, gEl 10 g • f = f} = t212.2 :=
  card_regen (ls := [[0], [1, 1, 1, 0, 1], [1, 0, 1, 1, 1], [1, 1, 0, 1, 1], [1], [0, 1, 0], [0, 1, 1, 1, 0, 1, 1], [0, 1, 1, 0, 1, 1, 1], [1, 1, 1], [0, 1, 0, 1, 1], [0, 1, 1, 1, 0], [0, 1, 1, 0, 1]]) (by decide +kernel) r294_ok

def t213 : Gens × ℕ := ([([(4,6),(5,7),(8,9)],false), ([(0,2),(1,3),(8,9)],false), ([(2,3),(6,7)],false)], r296.2)
theorem t213_ok : Nat.card {f : D 10 // ∀ g ∈ t213.1, gEl 10 g • f = f} = t213.2 :=
  card_regen (ls := [[0], [2, 0, 2], [1], [2, 1, 2], [2], [0, 2, 0], [1, 2, 1], [0, 1, 2, 0, 1]]) (by decide +kernel) r296_ok

def t214 : Gens × ℕ := ([([(0,1),(6,8),(7,9),(8,9)],false), ([(0,1),(2,4),(3,5)],false), ([(4,5),(8,9)],false)], r297.2)
theorem t214_ok : Nat.card {f : D 10 // ∀ g ∈ t214.1, gEl 10 g • f = f} = t214.2 :=
  card_regen (ls := [[0], [0, 0, 0], [1], [2, 1, 2], [2], [0, 0, 2], [1, 2, 1], [0, 0, 1, 2, 1]]) (by decide +kernel) r297_ok

def t215 : Gens × ℕ := ([([(0,1),(6,8),(7,9),(8,9)],false), ([(0,1),(2,4),(3,5)],false), ([(4,5),(6,8),(7,9)],false)], r298.2)
theorem t215_ok : Nat.card {f : D 10 // ∀ g ∈ t215.1, gEl 10 g • f = f} = t215.2 :=
  card_regen (ls := [[0], [0, 0, 0], [1], [2, 1, 2], [2], [0, 0, 2], [1, 2, 1], [0, 0, 1, 2, 1]]) (by decide +kernel) r298_ok

def t216 : Gens × ℕ := ([([(4,6),(5,7),(8,9)],false), ([(0,2),(1,3),(8,9)],false), ([(2,3),(6,7),(8,9)],false)], r300.2)
theorem t216_ok : Nat.card {f : D 10 // ∀ g ∈ t216.1, gEl 10 g • f = f} = t216.2 :=
  card_regen (ls := [[0], [2, 0, 2], [1], [2, 1, 2], [2], [0, 2, 0], [1, 2, 1], [0, 1, 2, 0, 1]]) (by decide +kernel) r300_ok

def t217 : Gens × ℕ := ([([(6,8),(7,9)],true), ([(2,4),(3,5)],true), ([(4,5),(8,9)],false)], r304.2)
theorem t217_ok : Nat.card {f : D 10 // ∀ g ∈ t217.1, gEl 10 g • f = f} = t217.2 :=
  card_regen (ls := [[0], [2, 0, 2], [1], [2, 1, 2], [2], [0, 2, 0], [1, 2, 1], [0, 1, 2, 0, 1]]) (by decide +kernel) r304_ok

def t218 : Gens × ℕ := ([([(6,8),(7,9),(8,9)],true), ([(2,4),(3,5)],true), ([(4,5),(8,9)],false)], r305.2)
theorem t218_ok : Nat.card {f : D 10 // ∀ g ∈ t218.1, gEl 10 g • f = f} = t218.2 :=
  card_regen (ls := [[0], [0, 0, 0], [1], [2, 1, 2], [2], [0, 0, 2], [1, 2, 1], [0, 0, 1, 2, 1]]) (by decide +kernel) r305_ok

def t219 : Gens × ℕ := ([([(0,1),(2,6),(3,7),(4,8),(5,9)],false), ([(2,6),(3,7),(4,9),(5,8),(6,9),(7,8),(8,9)],false), ([(2,6),(3,7),(4,9),(5,8),(6,8),(7,9),(8,9)],false)], r313.2)
theorem t219_ok : Nat.card {f : D 10 // ∀ g ∈ t219.1, gEl 10 g • f = f} = t219.2 :=
  card_regen (ls := [[0], [0, 1, 1, 1, 1], [0, 1, 1], [0, 2, 2], [1], [2], [0, 1, 0, 2, 1], [0, 1, 0, 2, 2], [0, 1, 0], [1, 2, 1], [0, 2, 0], [1, 1, 1]]) (by decide +kernel) r313_ok

def t220 : Gens × ℕ := ([([(0,1),(6,7),(8,9)],false), ([(4,5),(6,8),(7,9)],false), ([(2,6),(3,7),(4,8),(5,9),(6,7),(8,9)],false)], r314.2)
theorem t220_ok : Nat.card {f : D 10 // ∀ g ∈ t220.1, gEl 10 g • f = f} = t220.2 :=
  card_regen (ls := [[0], [0, 2, 2], [1], [1, 2, 2], [0, 2, 0, 1, 2], [2, 1, 2], [2], [0, 2, 0], [1, 2, 1], [0, 1, 2, 0, 1]]) (by decide +kernel) r314_ok

def t221 : Gens × ℕ := ([([(6,7),(8,9)],true), ([(2,3),(8,9)],true), ([(0,2),(1,3),(4,6),(5,7),(8,9)],false)], r315.2)
theorem t221_ok : Nat.card {f : D 10 // ∀ g ∈ t221.1, gEl 10 g • f = f} = t221.2 :=
  card_regen (ls := [[0], [2, 0, 2], [1], [2, 1, 2], [2], [0, 2, 0], [1, 2, 1], [0, 1, 2, 0, 1]]) (by decide +kernel) r315_ok

def t222 : Gens × ℕ := ([([(0,1),(2,6),(3,7),(4,8),(5,9)],false), ([(4,5),(6,8),(7,9)],false), ([(4,5),(6,9),(7,8)],false)], r316.2)
theorem t222_ok : Nat.card {f : D 10 // ∀ g ∈ t222.1, gEl 10 g • f = f} = t222.2 :=
  card_regen (ls := [[0], [1, 2, 0, 1, 2], [1, 0, 1], [2, 0, 2], [1], [2], [0, 1, 2, 0, 1], [0, 1, 2, 0, 2], [0, 1, 0], [0, 1, 0, 1, 2], [0, 2, 0], [0, 2, 0, 1, 2]]) (by decide +kernel) r316_ok

def t223 : Gens × ℕ := ([([(0,1),(2,6),(3,7),(4,8),(5,9)],false), ([(4,5),(6,8),(7,9),(8,9)],false)], r318.2)
theorem t223_ok : Nat.card {f : D 10 // ∀ g ∈ t223.1, gEl 10 g • f = f} = t223.2 :=
  card_regen (ls := [[0], [1, 1, 0, 1, 1], [1, 0, 1, 1, 1], [1, 1, 1, 0, 1], [1], [1, 1, 1], [0, 1, 1, 0, 1], [0, 1, 1, 0, 1, 1, 1], [0, 1, 0], [0, 1, 0, 1, 1], [0, 1, 1, 1, 0], [0, 1, 1, 1, 0, 1, 1]]) (by decide +kernel) r318_ok

def t224 : Gens × ℕ := ([([(6,7),(8,9)],true), ([(2,3),(8,9)],true), ([(0,2),(1,3),(4,6),(5,7)],true)], r323.2)
theorem t224_ok : Nat.card {f : D 10 // ∀ g ∈ t224.1, gEl 10 g • f = f} = t224.2 :=
  card_regen (ls := [[0], [2, 0, 2], [1], [2, 1, 2], [2], [0, 2, 0], [1, 2, 1], [0, 1, 2, 0, 1]]) (by decide +kernel) r323_ok

def t225 : Gens × ℕ := ([([(2,6),(3,7),(4,8),(5,9),(6,8),(7,9),(8,9)],false), ([(2,6),(3,7),(4,9),(5,8),(6,9),(7,8),(8,9)],false)], r328.2)
theorem t225_ok : Nat.card {f : D 10 // ∀ g ∈ t225.1, gEl 10 g • f = f} = t225.2 :=
  card_regen (ls := [[0], [0, 0, 1, 1, 0], [1], [0, 0, 1, 1, 1], [0, 0, 0, 1, 0], [0, 0, 0, 0, 1], [0, 0, 0, 1, 1], [0, 0, 0, 0, 0], [0, 1, 0], [0, 0, 1], [0, 1, 1], [0, 0, 0], [1, 0, 1], [1, 1, 0], [1, 0, 0], [1, 1, 1]]) (by decide +kernel) r328_ok

def t226 : Gens × ℕ := ([([(0,1),(4,5),(8,9)],false), ([(2,6),(3,7),(4,8),(5,9),(6,8),(7,9),(8,9)],false)], r329.2)
theorem t226_ok : Nat.card {f : D 10 // ∀ g ∈ t226.1, gEl 10 g • f = f} = t226.2 :=
  card_regen (ls := [[0], [1, 0, 1, 1, 1], [1, 1, 1, 0, 1], [0, 1, 1, 1, 1], [1], [0, 1, 0], [0, 1, 0, 1, 1, 1, 1], [1, 1, 1, 1, 1], [0, 1, 0, 1, 1], [1, 1, 1], [0, 1, 1, 0, 1], [0, 1, 1, 1, 0]]) (by decide +kernel) r329_ok

def t227 : Gens × ℕ := ([([(4,6),(5,7),(6,7),(8,9)],false), ([(0,2),(1,3),(2,3),(8,9)],false), ([(2,3),(6,7)],false)], r331.2)
theorem t227_ok : Nat.card {f : D 10 // ∀ g ∈ t227.1, gEl 10 g • f = f} = t227.2 :=
  card_regen (ls := [[0], [0, 0, 0], [1], [1, 1, 1], [2], [0, 0, 2], [1, 1, 2], [0, 0, 1, 1, 2]]) (by decide +kernel) r331_ok

def t228 : Gens × ℕ := ([([(4,6),(5,7),(6,7),(8,9)],false), ([(0,2),(1,3),(2,3),(8,9)],false), ([(2,3),(6,7),(8,9)],false)], r332.2)
theorem t228_ok : Nat.card {f : D 10 // ∀ g ∈ t228.1, gEl 10 g • f = f} = t228.2 :=
  card_regen (ls := [[0], [0, 0, 0], [1], [1, 1, 1], [2], [0, 0, 2], [1, 1, 2], [0, 0, 1, 1, 2]]) (by decide +kernel) r332_ok

def t229 : Gens × ℕ := ([([(6,8),(7,9),(8,9)],true), ([(2,4),(3,5),(4,5)],true), ([(4,5),(8,9)],false)], r336.2)
theorem t229_ok : Nat.card {f : D 10 // ∀ g ∈ t229.1, gEl 10 g • f = f} = t229.2 :=
  card_regen (ls := [[0], [0, 0, 0], [1], [1, 1, 1], [2], [0, 0, 2], [1, 1, 2], [0, 0, 1, 1, 2]]) (by decide +kernel) r336_ok

def t230 : Gens × ℕ := ([([(6,8),(7,9),(8,9)],true), ([(2,4),(3,5),(4,5)],true), ([(4,5),(8,9)],true)], r337.2)
theorem t230_ok : Nat.card {f : D 10 // ∀ g ∈ t230.1, gEl 10 g • f = f} = t230.2 :=
  card_regen (ls := [[0], [0, 0, 0], [1], [1, 1, 1], [2], [0, 0, 2], [1, 1, 2], [0, 0, 1, 1, 2]]) (by decide +kernel) r337_ok

def t231 : Gens × ℕ := ([([(0,1),(2,6),(3,7),(4,8),(5,9),(6,8),(7,9)],false), ([(0,1),(2,6),(3,7),(4,9),(5,8),(6,9),(7,8)],false)], r341.2)
theorem t231_ok : Nat.card {f : D 10 // ∀ g ∈ t231.1, gEl 10 g • f = f} = t231.2 :=
  card_regen (ls := [[0], [0, 0, 0, 1, 1], [1], [0, 0, 0, 1, 0], [0, 0, 1, 1, 1], [0, 0, 1, 0, 0], [0, 0, 1, 1, 0], [0, 0, 1, 0, 1], [0, 0, 0], [0, 1, 1], [0, 0, 1], [0, 1, 0], [1, 1, 1], [1, 0, 0], [1, 1, 0], [1, 0, 1]]) (by decide +kernel) r341_ok

def t232 : Gens × ℕ := ([([(0,1),(2,6),(3,7),(4,8),(5,9),(6,8),(7,9),(8,9)],false), ([(0,1),(2,6),(3,7),(4,9),(5,8),(6,9),(7,8),(8,9)],false)], r343.2)
theorem t232_ok : Nat.card {f : D 10 // ∀ g ∈ t232.1, gEl 10 g • f = f} = t232.2 :=
  card_regen (ls := [[0], [0, 0, 1, 1, 0], [1], [0, 0, 1, 1, 1], [0, 0, 0, 1, 0], [0, 0, 0, 0, 1], [0, 0, 0, 1, 1], [0, 0, 0, 0, 0], [0, 1, 0], [0, 0, 1], [0, 1, 1], [0, 0, 0], [1, 0, 1], [1, 1, 0], [1, 0, 0], [1, 1, 1]]) (by decide +kernel) r343_ok

end Dedekind.M10mod64
