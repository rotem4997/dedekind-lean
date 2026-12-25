import Dedekind.Sym

/-! Generated file. Certified fixed-point counts. -/

namespace Dedekind.M7mod16

def r0 : Gens × ℕ := ([([(3,4)],false), ([(5,6)],false)], 11147994)
theorem r0_ok : Nat.card {f : D 7 // ∀ g ∈ r0.1, gEl 7 g • f = f} = r0.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r1 : Gens × ℕ := ([([(0,1)],false), ([],true)], 43556)
theorem r1_ok : Nat.card {f : D 7 // ∀ g ∈ r1.1, gEl 7 g • f = f} = r1.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r2 : Gens × ℕ := ([([(0,1)],false), ([(2,3)],true)], 41118)
theorem r2_ok : Nat.card {f : D 7 // ∀ g ∈ r2.1, gEl 7 g • f = f} = r2.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r3 : Gens × ℕ := ([([(3,4)],false), ([(5,6)],false)], 11147994)
theorem r3_ok : Nat.card {f : D 7 // ∀ g ∈ r3.1, gEl 7 g • f = f} = r3.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r4 : Gens × ℕ := ([([(1,2)],false), ([(3,4),(5,6)],false)], 832212)
theorem r4_ok : Nat.card {f : D 7 // ∀ g ∈ r4.1, gEl 7 g • f = f} = r4.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r5 : Gens × ℕ := ([([(0,1)],false), ([(2,3)],true)], 41118)
theorem r5_ok : Nat.card {f : D 7 // ∀ g ∈ r5.1, gEl 7 g • f = f} = r5.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r6 : Gens × ℕ := ([([(0,1)],false), ([(2,3),(4,5)],true)], 15856)
theorem r6_ok : Nat.card {f : D 7 // ∀ g ∈ r6.1, gEl 7 g • f = f} = r6.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r7 : Gens × ℕ := ([([(1,2),(3,4)],false), ([(5,6)],false)], 832212)
theorem r7_ok : Nat.card {f : D 7 // ∀ g ∈ r7.1, gEl 7 g • f = f} = r7.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r8 : Gens × ℕ := ([([(3,4),(5,6)],false), ([],true)], 7212)
theorem r8_ok : Nat.card {f : D 7 // ∀ g ∈ r8.1, gEl 7 g • f = f} = r8.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r9 : Gens × ℕ := ([([(0,1),(2,3)],false), ([(4,5)],true)], 2838)
theorem r9_ok : Nat.card {f : D 7 // ∀ g ∈ r9.1, gEl 7 g • f = f} = r9.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r10 : Gens × ℕ := ([([(3,5),(4,6)],false), ([(3,6),(4,5)],false)], 486288)
theorem r10_ok : Nat.card {f : D 7 // ∀ g ∈ r10.1, gEl 7 g • f = f} = r10.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r11 : Gens × ℕ := ([([(3,5),(4,6)],false), ([(1,2),(3,6),(4,5)],false)], 71882)
theorem r11_ok : Nat.card {f : D 7 // ∀ g ∈ r11.1, gEl 7 g • f = f} = r11.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r12 : Gens × ℕ := ([([(3,5),(4,6)],false), ([(3,6),(4,5)],true)], 6614)
theorem r12_ok : Nat.card {f : D 7 // ∀ g ∈ r12.1, gEl 7 g • f = f} = r12.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r13 : Gens × ℕ := ([([(0,2),(1,3)],false), ([(0,3),(1,2),(4,5)],true)], 1108)
theorem r13_ok : Nat.card {f : D 7 // ∀ g ∈ r13.1, gEl 7 g • f = f} = r13.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r14 : Gens × ℕ := ([([(0,1)],false), ([],true)], 43556)
theorem r14_ok : Nat.card {f : D 7 // ∀ g ∈ r14.1, gEl 7 g • f = f} = r14.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r15 : Gens × ℕ := ([([(2,3)],false), ([(0,1)],true)], 41118)
theorem r15_ok : Nat.card {f : D 7 // ∀ g ∈ r15.1, gEl 7 g • f = f} = r15.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r16 : Gens × ℕ := ([([(4,5)],false), ([(0,1),(2,3)],true)], 15856)
theorem r16_ok : Nat.card {f : D 7 // ∀ g ∈ r16.1, gEl 7 g • f = f} = r16.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r17 : Gens × ℕ := ([([(5,6)],false), ([(1,2),(3,4)],false)], 832212)
theorem r17_ok : Nat.card {f : D 7 // ∀ g ∈ r17.1, gEl 7 g • f = f} = r17.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r18 : Gens × ℕ := ([([(4,5)],false), ([(0,1),(2,3)],true)], 15856)
theorem r18_ok : Nat.card {f : D 7 // ∀ g ∈ r18.1, gEl 7 g • f = f} = r18.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r19 : Gens × ℕ := ([([],true), ([(3,4),(5,6)],false)], 7212)
theorem r19_ok : Nat.card {f : D 7 // ∀ g ∈ r19.1, gEl 7 g • f = f} = r19.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r20 : Gens × ℕ := ([([],true), ([(0,1),(2,3),(4,5)],false)], 1284)
theorem r20_ok : Nat.card {f : D 7 // ∀ g ∈ r20.1, gEl 7 g • f = f} = r20.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r21 : Gens × ℕ := ([([],true), ([(3,4),(5,6)],false)], 7212)
theorem r21_ok : Nat.card {f : D 7 // ∀ g ∈ r21.1, gEl 7 g • f = f} = r21.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r22 : Gens × ℕ := ([([],true), ([(0,1),(2,3),(4,5)],false)], 1284)
theorem r22_ok : Nat.card {f : D 7 // ∀ g ∈ r22.1, gEl 7 g • f = f} = r22.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r23 : Gens × ℕ := ([([(3,5),(4,6),(5,6)],false)], 60312)
theorem r23_ok : Nat.card {f : D 7 // ∀ g ∈ r23.1, gEl 7 g • f = f} = r23.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r24 : Gens × ℕ := ([([(3,4),(5,6)],false), ([(3,4)],true)], 7440)
theorem r24_ok : Nat.card {f : D 7 // ∀ g ∈ r24.1, gEl 7 g • f = f} = r24.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r25 : Gens × ℕ := ([([(1,2),(5,6)],false), ([(1,2),(3,4)],false)], 358780)
theorem r25_ok : Nat.card {f : D 7 // ∀ g ∈ r25.1, gEl 7 g • f = f} = r25.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r26 : Gens × ℕ := ([([(0,1),(4,5)],false), ([(2,3)],true)], 2838)
theorem r26_ok : Nat.card {f : D 7 // ∀ g ∈ r26.1, gEl 7 g • f = f} = r26.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r27 : Gens × ℕ := ([([(1,2),(5,6)],false), ([(1,2),(3,4)],true)], 6582)
theorem r27_ok : Nat.card {f : D 7 // ∀ g ∈ r27.1, gEl 7 g • f = f} = r27.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r28 : Gens × ℕ := ([([(3,4)],true), ([(3,4),(5,6)],false)], 7440)
theorem r28_ok : Nat.card {f : D 7 // ∀ g ∈ r28.1, gEl 7 g • f = f} = r28.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r29 : Gens × ℕ := ([([(1,2)],true), ([(1,2),(3,4),(5,6)],false)], 2968)
theorem r29_ok : Nat.card {f : D 7 // ∀ g ∈ r29.1, gEl 7 g • f = f} = r29.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r30 : Gens × ℕ := ([([(1,2),(3,4),(5,6)],false), ([(1,2),(3,4)],true)], 2968)
theorem r30_ok : Nat.card {f : D 7 // ∀ g ∈ r30.1, gEl 7 g • f = f} = r30.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r31 : Gens × ℕ := ([([(1,2),(3,5),(4,6)],false), ([(3,4),(5,6)],false)], 71882)
theorem r31_ok : Nat.card {f : D 7 // ∀ g ∈ r31.1, gEl 7 g • f = f} = r31.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r32 : Gens × ℕ := ([([(0,2),(1,3),(4,5)],false), ([(0,3),(1,2)],true)], 1226)
theorem r32_ok : Nat.card {f : D 7 // ∀ g ∈ r32.1, gEl 7 g • f = f} = r32.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r33 : Gens × ℕ := ([([(0,2),(1,3),(4,5)],false), ([(0,1),(2,3)],true)], 1226)
theorem r33_ok : Nat.card {f : D 7 // ∀ g ∈ r33.1, gEl 7 g • f = f} = r33.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r34 : Gens × ℕ := ([([(3,5),(4,6)],true), ([(3,4),(5,6)],false)], 6614)
theorem r34_ok : Nat.card {f : D 7 // ∀ g ∈ r34.1, gEl 7 g • f = f} = r34.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r35 : Gens × ℕ := ([([(0,2),(1,3)],true), ([(0,1),(2,3),(4,5)],false)], 1226)
theorem r35_ok : Nat.card {f : D 7 // ∀ g ∈ r35.1, gEl 7 g • f = f} = r35.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r36 : Gens × ℕ := ([([(4,5)],true), ([(0,1),(2,3)],false)], 2838)
theorem r36_ok : Nat.card {f : D 7 // ∀ g ∈ r36.1, gEl 7 g • f = f} = r36.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r37 : Gens × ℕ := ([([(5,6)],true), ([(1,2),(3,4),(5,6)],false)], 2968)
theorem r37_ok : Nat.card {f : D 7 // ∀ g ∈ r37.1, gEl 7 g • f = f} = r37.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r38 : Gens × ℕ := ([([(1,2),(3,5),(4,6),(5,6)],false)], 26878)
theorem r38_ok : Nat.card {f : D 7 // ∀ g ∈ r38.1, gEl 7 g • f = f} = r38.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r39 : Gens × ℕ := ([([(3,5),(4,6),(5,6)],true)], 6806)
theorem r39_ok : Nat.card {f : D 7 // ∀ g ∈ r39.1, gEl 7 g • f = f} = r39.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r40 : Gens × ℕ := ([([(1,2),(5,6)],true), ([(1,2),(3,4)],false)], 6582)
theorem r40_ok : Nat.card {f : D 7 // ∀ g ∈ r40.1, gEl 7 g • f = f} = r40.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r41 : Gens × ℕ := ([([(0,2),(1,3),(4,5)],true), ([(0,1),(2,3)],false)], 1108)
theorem r41_ok : Nat.card {f : D 7 // ∀ g ∈ r41.1, gEl 7 g • f = f} = r41.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r42 : Gens × ℕ := ([([(0,2),(1,3),(2,3),(4,5)],true)], 1976)
theorem r42_ok : Nat.card {f : D 7 // ∀ g ∈ r42.1, gEl 7 g • f = f} = r42.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r43 : Gens × ℕ := ([([(3,4)],false), ([(3,5),(4,6)],false)], 60312)
theorem r43_ok : Nat.card {f : D 7 // ∀ g ∈ r43.1, gEl 7 g • f = f} = r43.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r44 : Gens × ℕ := ([([(0,1)],false), ([(2,3)],false), ([],true)], 3042)
theorem r44_ok : Nat.card {f : D 7 // ∀ g ∈ r44.1, gEl 7 g • f = f} = r44.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r45 : Gens × ℕ := ([([(1,2)],false), ([(5,6)],false), ([(3,4)],false)], 211250)
theorem r45_ok : Nat.card {f : D 7 // ∀ g ∈ r45.1, gEl 7 g • f = f} = r45.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r46 : Gens × ℕ := ([([(0,1)],false), ([(4,5)],false), ([(2,3)],true)], 1854)
theorem r46_ok : Nat.card {f : D 7 // ∀ g ∈ r46.1, gEl 7 g • f = f} = r46.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r47 : Gens × ℕ := ([([(0,1)],false), ([],true), ([(2,3)],false)], 3042)
theorem r47_ok : Nat.card {f : D 7 // ∀ g ∈ r47.1, gEl 7 g • f = f} = r47.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r48 : Gens × ℕ := ([([(1,2)],false), ([],true), ([(3,4),(5,6)],false)], 520)
theorem r48_ok : Nat.card {f : D 7 // ∀ g ∈ r48.1, gEl 7 g • f = f} = r48.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r49 : Gens × ℕ := ([([(3,4)],false), ([(1,2),(3,5),(4,6)],false)], 16424)
theorem r49_ok : Nat.card {f : D 7 // ∀ g ∈ r49.1, gEl 7 g • f = f} = r49.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r50 : Gens × ℕ := ([([(3,4)],false), ([(3,5),(4,6)],true)], 2816)
theorem r50_ok : Nat.card {f : D 7 // ∀ g ∈ r50.1, gEl 7 g • f = f} = r50.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r51 : Gens × ℕ := ([([(0,1)],false), ([(4,5)],true), ([(2,3)],false)], 1854)
theorem r51_ok : Nat.card {f : D 7 // ∀ g ∈ r51.1, gEl 7 g • f = f} = r51.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r52 : Gens × ℕ := ([([(1,2)],false), ([(5,6)],true), ([(3,4),(5,6)],false)], 798)
theorem r52_ok : Nat.card {f : D 7 // ∀ g ∈ r52.1, gEl 7 g • f = f} = r52.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r53 : Gens × ℕ := ([([(0,1)],false), ([(0,2),(1,3),(4,5)],true)], 708)
theorem r53_ok : Nat.card {f : D 7 // ∀ g ∈ r53.1, gEl 7 g • f = f} = r53.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r54 : Gens × ℕ := ([([(0,1),(2,3)],false), ([(4,5)],false), ([],true)], 520)
theorem r54_ok : Nat.card {f : D 7 // ∀ g ∈ r54.1, gEl 7 g • f = f} = r54.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r55 : Gens × ℕ := ([([(3,5),(4,6)],false), ([(1,2)],false), ([(3,6),(4,5)],false)], 20298)
theorem r55_ok : Nat.card {f : D 7 // ∀ g ∈ r55.1, gEl 7 g • f = f} = r55.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r56 : Gens × ℕ := ([([(0,2),(1,3)],false), ([(4,5)],false), ([(0,3),(1,2)],true)], 310)
theorem r56_ok : Nat.card {f : D 7 // ∀ g ∈ r56.1, gEl 7 g • f = f} = r56.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r57 : Gens × ℕ := ([([(3,5),(4,6)],false), ([],true), ([(3,6),(4,5)],false)], 582)
theorem r57_ok : Nat.card {f : D 7 // ∀ g ∈ r57.1, gEl 7 g • f = f} = r57.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r58 : Gens × ℕ := ([([(0,2),(1,3)],false), ([],true), ([(0,3),(1,2),(4,5)],false)], 98)
theorem r58_ok : Nat.card {f : D 7 // ∀ g ∈ r58.1, gEl 7 g • f = f} = r58.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r59 : Gens × ℕ := ([([(3,5),(4,6)],false), ([(1,2),(3,4)],false)], 7446)
theorem r59_ok : Nat.card {f : D 7 // ∀ g ∈ r59.1, gEl 7 g • f = f} = r59.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r60 : Gens × ℕ := ([([(3,5),(4,6)],false), ([(3,4)],true)], 614)
theorem r60_ok : Nat.card {f : D 7 // ∀ g ∈ r60.1, gEl 7 g • f = f} = r60.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r61 : Gens × ℕ := ([([(0,2),(1,3)],false), ([(4,5)],true), ([(0,3),(1,2)],false)], 140)
theorem r61_ok : Nat.card {f : D 7 // ∀ g ∈ r61.1, gEl 7 g • f = f} = r61.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r62 : Gens × ℕ := ([([(0,2),(1,3)],false), ([(4,5)],true), ([(0,3),(1,2),(4,5)],false)], 150)
theorem r62_ok : Nat.card {f : D 7 // ∀ g ∈ r62.1, gEl 7 g • f = f} = r62.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r63 : Gens × ℕ := ([([(3,5),(4,6)],false), ([(1,2),(3,4)],true)], 320)
theorem r63_ok : Nat.card {f : D 7 // ∀ g ∈ r63.1, gEl 7 g • f = f} = r63.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r64 : Gens × ℕ := ([([(4,5)],false), ([],true), ([(0,1),(2,3)],false)], 520)
theorem r64_ok : Nat.card {f : D 7 // ∀ g ∈ r64.1, gEl 7 g • f = f} = r64.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r65 : Gens × ℕ := ([([(1,2)],false), ([(3,5),(4,6),(5,6)],false)], 4176)
theorem r65_ok : Nat.card {f : D 7 // ∀ g ∈ r65.1, gEl 7 g • f = f} = r65.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r66 : Gens × ℕ := ([([(4,5)],false), ([(0,1)],true), ([(0,1),(2,3)],false)], 798)
theorem r66_ok : Nat.card {f : D 7 // ∀ g ∈ r66.1, gEl 7 g • f = f} = r66.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r67 : Gens × ℕ := ([([(4,5)],false), ([(0,2),(1,3)],true), ([(0,1),(2,3)],false)], 310)
theorem r67_ok : Nat.card {f : D 7 // ∀ g ∈ r67.1, gEl 7 g • f = f} = r67.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r68 : Gens × ℕ := ([([(1,2)],false), ([(3,5),(4,6),(5,6)],true)], 428)
theorem r68_ok : Nat.card {f : D 7 // ∀ g ∈ r68.1, gEl 7 g • f = f} = r68.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r69 : Gens × ℕ := ([([],true), ([(3,5),(4,6),(5,6)],false)], 216)
theorem r69_ok : Nat.card {f : D 7 // ∀ g ∈ r69.1, gEl 7 g • f = f} = r69.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r70 : Gens × ℕ := ([([],true), ([(1,2),(5,6)],false), ([(1,2),(3,4)],false)], 502)
theorem r70_ok : Nat.card {f : D 7 // ∀ g ∈ r70.1, gEl 7 g • f = f} = r70.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r71 : Gens × ℕ := ([([],true), ([(0,2),(1,3),(4,5)],false), ([(0,1),(2,3)],false)], 98)
theorem r71_ok : Nat.card {f : D 7 // ∀ g ∈ r71.1, gEl 7 g • f = f} = r71.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r72 : Gens × ℕ := ([([],true), ([(1,2),(3,5),(4,6),(5,6)],false)], 76)
theorem r72_ok : Nat.card {f : D 7 // ∀ g ∈ r72.1, gEl 7 g • f = f} = r72.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r73 : Gens × ℕ := ([([(3,5),(4,6),(5,6)],false), ([(1,2),(3,4)],false)], 4176)
theorem r73_ok : Nat.card {f : D 7 // ∀ g ∈ r73.1, gEl 7 g • f = f} = r73.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r74 : Gens × ℕ := ([([(3,5),(4,6),(5,6)],false), ([(3,4)],true)], 216)
theorem r74_ok : Nat.card {f : D 7 // ∀ g ∈ r74.1, gEl 7 g • f = f} = r74.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r75 : Gens × ℕ := ([([(0,2),(1,3),(2,3)],false), ([(4,5)],true)], 84)
theorem r75_ok : Nat.card {f : D 7 // ∀ g ∈ r75.1, gEl 7 g • f = f} = r75.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r76 : Gens × ℕ := ([([(0,2),(1,3),(2,3)],false), ([(0,1),(4,5)],true)], 84)
theorem r76_ok : Nat.card {f : D 7 // ∀ g ∈ r76.1, gEl 7 g • f = f} = r76.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r77 : Gens × ℕ := ([([(0,1),(4,5)],false), ([(0,1)],true), ([(0,1),(2,3)],false)], 332)
theorem r77_ok : Nat.card {f : D 7 // ∀ g ∈ r77.1, gEl 7 g • f = f} = r77.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r78 : Gens × ℕ := ([([(1,2),(3,4)],false), ([(3,5),(4,6)],true)], 268)
theorem r78_ok : Nat.card {f : D 7 // ∀ g ∈ r78.1, gEl 7 g • f = f} = r78.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r79 : Gens × ℕ := ([([(0,1),(4,5)],false), ([(0,2),(1,3),(2,3)],true)], 198)
theorem r79_ok : Nat.card {f : D 7 // ∀ g ∈ r79.1, gEl 7 g • f = f} = r79.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r80 : Gens × ℕ := ([([(3,4)],true), ([(1,2),(3,5),(4,6)],false)], 132)
theorem r80_ok : Nat.card {f : D 7 // ∀ g ∈ r80.1, gEl 7 g • f = f} = r80.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r81 : Gens × ℕ := ([([(0,1)],true), ([(0,2),(1,3),(2,3),(4,5)],false)], 58)
theorem r81_ok : Nat.card {f : D 7 // ∀ g ∈ r81.1, gEl 7 g • f = f} = r81.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r82 : Gens × ℕ := ([([(1,2),(3,5),(4,6)],false), ([(3,5),(4,6)],true), ([(3,4),(5,6)],false)], 150)
theorem r82_ok : Nat.card {f : D 7 // ∀ g ∈ r82.1, gEl 7 g • f = f} = r82.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r83 : Gens × ℕ := ([([(1,2),(3,5),(4,6)],false), ([(3,5),(4,6),(5,6)],true)], 224)
theorem r83_ok : Nat.card {f : D 7 // ∀ g ∈ r83.1, gEl 7 g • f = f} = r83.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r84 : Gens × ℕ := ([([(3,5),(4,6)],true), ([(1,2),(3,5),(4,6),(5,6)],false)], 132)
theorem r84_ok : Nat.card {f : D 7 // ∀ g ∈ r84.1, gEl 7 g • f = f} = r84.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r85 : Gens × ℕ := ([([(1,2)],true), ([(1,2),(3,5),(4,6),(5,6)],false)], 90)
theorem r85_ok : Nat.card {f : D 7 // ∀ g ∈ r85.1, gEl 7 g • f = f} = r85.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r86 : Gens × ℕ := ([([(3,4)],false), ([(3,5),(4,6)],false), ([(1,2)],false)], 4176)
theorem r86_ok : Nat.card {f : D 7 // ∀ g ∈ r86.1, gEl 7 g • f = f} = r86.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r87 : Gens × ℕ := ([([(3,4)],false), ([(3,5),(4,6)],false), ([],true)], 216)
theorem r87_ok : Nat.card {f : D 7 // ∀ g ∈ r87.1, gEl 7 g • f = f} = r87.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r88 : Gens × ℕ := ([([(0,1)],false), ([(0,2),(1,3)],false), ([(4,5)],true)], 84)
theorem r88_ok : Nat.card {f : D 7 // ∀ g ∈ r88.1, gEl 7 g • f = f} = r88.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r89 : Gens × ℕ := ([([(0,1)],false), ([(4,5)],false), ([],true), ([(2,3)],false)], 332)
theorem r89_ok : Nat.card {f : D 7 // ∀ g ∈ r89.1, gEl 7 g • f = f} = r89.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r90 : Gens × ℕ := ([([(0,1)],false), ([(4,5)],false), ([(0,2),(1,3)],true)], 198)
theorem r90_ok : Nat.card {f : D 7 // ∀ g ∈ r90.1, gEl 7 g • f = f} = r90.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r91 : Gens × ℕ := ([([(0,1)],false), ([],true), ([(0,2),(1,3),(4,5)],false)], 58)
theorem r91_ok : Nat.card {f : D 7 // ∀ g ∈ r91.1, gEl 7 g • f = f} = r91.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r92 : Gens × ℕ := ([([(3,4)],false), ([(1,2),(3,5),(4,6)],false), ([(3,5),(4,6)],true)], 90)
theorem r92_ok : Nat.card {f : D 7 // ∀ g ∈ r92.1, gEl 7 g • f = f} = r92.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r93 : Gens × ℕ := ([([(3,5),(4,6)],false), ([(1,2)],false), ([],true), ([(3,6),(4,5)],false)], 60)
theorem r93_ok : Nat.card {f : D 7 // ∀ g ∈ r93.1, gEl 7 g • f = f} = r93.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r94 : Gens × ℕ := ([([(3,5),(4,6)],false), ([(1,2)],false), ([(3,4)],true)], 94)
theorem r94_ok : Nat.card {f : D 7 // ∀ g ∈ r94.1, gEl 7 g • f = f} = r94.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r95 : Gens × ℕ := ([([(3,5),(4,6)],false), ([],true), ([(1,2),(3,4)],false)], 54)
theorem r95_ok : Nat.card {f : D 7 // ∀ g ∈ r95.1, gEl 7 g • f = f} = r95.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r96 : Gens × ℕ := ([([(3,5),(4,6)],false), ([(1,2),(3,4)],false), ([(3,4)],true)], 36)
theorem r96_ok : Nat.card {f : D 7 // ∀ g ∈ r96.1, gEl 7 g • f = f} = r96.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r97 : Gens × ℕ := ([([(1,2)],false), ([],true), ([(3,5),(4,6),(5,6)],false)], 36)
theorem r97_ok : Nat.card {f : D 7 // ∀ g ∈ r97.1, gEl 7 g • f = f} = r97.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r98 : Gens × ℕ := ([([(1,2)],false), ([(3,5),(4,6),(5,6)],false), ([(3,4)],true)], 36)
theorem r98_ok : Nat.card {f : D 7 // ∀ g ∈ r98.1, gEl 7 g • f = f} = r98.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r99 : Gens × ℕ := ([([],true), ([(3,5),(4,6),(5,6)],false), ([(1,2),(3,4)],false)], 36)
theorem r99_ok : Nat.card {f : D 7 // ∀ g ∈ r99.1, gEl 7 g • f = f} = r99.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

def r100 : Gens × ℕ := ([([(3,5),(4,6),(5,6)],false), ([(1,2),(3,4)],false), ([(3,4)],true)], 36)
theorem r100_ok : Nat.card {f : D 7 // ∀ g ∈ r100.1, gEl 7 g • f = f} = r100.2 :=
  card_fixed (piv := pivHigh) (by native_decide)

end Dedekind.M7mod16
