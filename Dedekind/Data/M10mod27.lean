import Dedekind.Sylow
import Dedekind.Data.M10mod27Cert
import Dedekind.Data.M10mod27Count0
import Dedekind.Data.M10mod27Count1
import Dedekind.Data.M10mod27Count2

/-! Generated file. -/

namespace Dedekind.M10mod27

set_option maxRecDepth 100000

def reps : Reps := #[r0, r1, r1, r3, r4, r5, r6, r7, r8, r9, r10, r11]

theorem reps_ok : ∀ r ∈ reps.toList, Nat.card {f : D 10 // ∀ g ∈ r.1, gEl 10 g • f = f} = r.2 := by
  show ∀ r ∈ [r0, r1, r1, r3, r4, r5, r6, r7, r8, r9, r10, r11], _
  exact List.forall_mem_cons.2 ⟨r0_ok, List.forall_mem_cons.2 ⟨r1_ok, List.forall_mem_cons.2 ⟨r1_ok, List.forall_mem_cons.2 ⟨r3_ok, List.forall_mem_cons.2 ⟨r4_ok, List.forall_mem_cons.2 ⟨r5_ok, List.forall_mem_cons.2 ⟨r6_ok, List.forall_mem_cons.2 ⟨r7_ok, List.forall_mem_cons.2 ⟨r8_ok, List.forall_mem_cons.2 ⟨r9_ok, List.forall_mem_cons.2 ⟨r10_ok, List.forall_mem_cons.2 ⟨r11_ok, (fun _ h => absurd h List.not_mem_nil)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

instance : Fact (Nat.Prime cert.p) := ⟨show Nat.Prime 3 by norm_num⟩

theorem check_ok : cert.check reps 16 = true := by native_decide

theorem main : (M 10 : ℤ) ≡ 16 [ZMOD 27] := by
  have h := Cert.sound cert reps 16 check_ok reps_ok
  have e : ((cert.p : ℤ) ^ cert.k) = 27 := by show (((3 : ℕ) : ℤ) ^ 3) = 27; norm_num
  rw [e] at h
  exact h

end Dedekind.M10mod27
