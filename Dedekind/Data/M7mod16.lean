import Dedekind.Sylow
import Dedekind.Data.M7mod16Cert
import Dedekind.Data.M7mod16Count0

/-! Generated file. -/

namespace Dedekind.M7mod16

set_option maxRecDepth 100000

def reps : Reps := #[r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19, r20, r21, r22, r23, r24, r25, r26, r27, r28, r29, r30, r31, r32, r33, r34, r35, r36, r37, r38, r39, r40, r41, r42, r43, r44, r45, r46, r47, r48, r49, r50, r51, r52, r53, r54, r55, r56, r57, r58, r59, r60, r61, r62, r63, r64, r65, r66, r67, r68, r69, r70, r71, r72, r73, r74, r75, r76, r77, r78, r79, r80, r81, r82, r83, r84, r85, r86, r87, r88, r89, r90, r91, r92, r93, r94, r95, r96, r97, r98, r99, r100]

theorem reps_ok : ∀ r ∈ reps.toList, Nat.card {f : D 7 // ∀ g ∈ r.1, gEl 7 g • f = f} = r.2 := by
  show ∀ r ∈ [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19, r20, r21, r22, r23, r24, r25, r26, r27, r28, r29, r30, r31, r32, r33, r34, r35, r36, r37, r38, r39, r40, r41, r42, r43, r44, r45, r46, r47, r48, r49, r50, r51, r52, r53, r54, r55, r56, r57, r58, r59, r60, r61, r62, r63, r64, r65, r66, r67, r68, r69, r70, r71, r72, r73, r74, r75, r76, r77, r78, r79, r80, r81, r82, r83, r84, r85, r86, r87, r88, r89, r90, r91, r92, r93, r94, r95, r96, r97, r98, r99, r100], _
  exact List.forall_mem_cons.2 ⟨r0_ok, List.forall_mem_cons.2 ⟨r1_ok, List.forall_mem_cons.2 ⟨r2_ok, List.forall_mem_cons.2 ⟨r3_ok, List.forall_mem_cons.2 ⟨r4_ok, List.forall_mem_cons.2 ⟨r5_ok, List.forall_mem_cons.2 ⟨r6_ok, List.forall_mem_cons.2 ⟨r7_ok, List.forall_mem_cons.2 ⟨r8_ok, List.forall_mem_cons.2 ⟨r9_ok, List.forall_mem_cons.2 ⟨r10_ok, List.forall_mem_cons.2 ⟨r11_ok, List.forall_mem_cons.2 ⟨r12_ok, List.forall_mem_cons.2 ⟨r13_ok, List.forall_mem_cons.2 ⟨r14_ok, List.forall_mem_cons.2 ⟨r15_ok, List.forall_mem_cons.2 ⟨r16_ok, List.forall_mem_cons.2 ⟨r17_ok, List.forall_mem_cons.2 ⟨r18_ok, List.forall_mem_cons.2 ⟨r19_ok, List.forall_mem_cons.2 ⟨r20_ok, List.forall_mem_cons.2 ⟨r21_ok, List.forall_mem_cons.2 ⟨r22_ok, List.forall_mem_cons.2 ⟨r23_ok, List.forall_mem_cons.2 ⟨r24_ok, List.forall_mem_cons.2 ⟨r25_ok, List.forall_mem_cons.2 ⟨r26_ok, List.forall_mem_cons.2 ⟨r27_ok, List.forall_mem_cons.2 ⟨r28_ok, List.forall_mem_cons.2 ⟨r29_ok, List.forall_mem_cons.2 ⟨r30_ok, List.forall_mem_cons.2 ⟨r31_ok, List.forall_mem_cons.2 ⟨r32_ok, List.forall_mem_cons.2 ⟨r33_ok, List.forall_mem_cons.2 ⟨r34_ok, List.forall_mem_cons.2 ⟨r35_ok, List.forall_mem_cons.2 ⟨r36_ok, List.forall_mem_cons.2 ⟨r37_ok, List.forall_mem_cons.2 ⟨r38_ok, List.forall_mem_cons.2 ⟨r39_ok, List.forall_mem_cons.2 ⟨r40_ok, List.forall_mem_cons.2 ⟨r41_ok, List.forall_mem_cons.2 ⟨r42_ok, List.forall_mem_cons.2 ⟨r43_ok, List.forall_mem_cons.2 ⟨r44_ok, List.forall_mem_cons.2 ⟨r45_ok, List.forall_mem_cons.2 ⟨r46_ok, List.forall_mem_cons.2 ⟨r47_ok, List.forall_mem_cons.2 ⟨r48_ok, List.forall_mem_cons.2 ⟨r49_ok, List.forall_mem_cons.2 ⟨r50_ok, List.forall_mem_cons.2 ⟨r51_ok, List.forall_mem_cons.2 ⟨r52_ok, List.forall_mem_cons.2 ⟨r53_ok, List.forall_mem_cons.2 ⟨r54_ok, List.forall_mem_cons.2 ⟨r55_ok, List.forall_mem_cons.2 ⟨r56_ok, List.forall_mem_cons.2 ⟨r57_ok, List.forall_mem_cons.2 ⟨r58_ok, List.forall_mem_cons.2 ⟨r59_ok, List.forall_mem_cons.2 ⟨r60_ok, List.forall_mem_cons.2 ⟨r61_ok, List.forall_mem_cons.2 ⟨r62_ok, List.forall_mem_cons.2 ⟨r63_ok, List.forall_mem_cons.2 ⟨r64_ok, List.forall_mem_cons.2 ⟨r65_ok, List.forall_mem_cons.2 ⟨r66_ok, List.forall_mem_cons.2 ⟨r67_ok, List.forall_mem_cons.2 ⟨r68_ok, List.forall_mem_cons.2 ⟨r69_ok, List.forall_mem_cons.2 ⟨r70_ok, List.forall_mem_cons.2 ⟨r71_ok, List.forall_mem_cons.2 ⟨r72_ok, List.forall_mem_cons.2 ⟨r73_ok, List.forall_mem_cons.2 ⟨r74_ok, List.forall_mem_cons.2 ⟨r75_ok, List.forall_mem_cons.2 ⟨r76_ok, List.forall_mem_cons.2 ⟨r77_ok, List.forall_mem_cons.2 ⟨r78_ok, List.forall_mem_cons.2 ⟨r79_ok, List.forall_mem_cons.2 ⟨r80_ok, List.forall_mem_cons.2 ⟨r81_ok, List.forall_mem_cons.2 ⟨r82_ok, List.forall_mem_cons.2 ⟨r83_ok, List.forall_mem_cons.2 ⟨r84_ok, List.forall_mem_cons.2 ⟨r85_ok, List.forall_mem_cons.2 ⟨r86_ok, List.forall_mem_cons.2 ⟨r87_ok, List.forall_mem_cons.2 ⟨r88_ok, List.forall_mem_cons.2 ⟨r89_ok, List.forall_mem_cons.2 ⟨r90_ok, List.forall_mem_cons.2 ⟨r91_ok, List.forall_mem_cons.2 ⟨r92_ok, List.forall_mem_cons.2 ⟨r93_ok, List.forall_mem_cons.2 ⟨r94_ok, List.forall_mem_cons.2 ⟨r95_ok, List.forall_mem_cons.2 ⟨r96_ok, List.forall_mem_cons.2 ⟨r97_ok, List.forall_mem_cons.2 ⟨r98_ok, List.forall_mem_cons.2 ⟨r99_ok, List.forall_mem_cons.2 ⟨r100_ok, (fun _ h => absurd h List.not_mem_nil)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

instance : Fact (Nat.Prime cert.p) := ⟨show Nat.Prime 2 by norm_num⟩

theorem check_ok : cert.check reps 6 = true := by native_decide

theorem main : (M 7 : ℤ) ≡ 6 [ZMOD 16] := by
  have h := Cert.sound cert reps 6 check_ok reps_ok
  have e : ((cert.p : ℤ) ^ cert.k) = 16 := by show (((2 : ℕ) : ℤ) ^ 4) = 16; norm_num
  rw [e] at h
  exact h

end Dedekind.M7mod16
