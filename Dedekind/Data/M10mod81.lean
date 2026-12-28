import Dedekind.Regen
import Dedekind.RotFinal
import Dedekind.SylowMod
import Dedekind.Data.M10mod27
import Dedekind.Data.M10mod81Cert
import Dedekind.Data.M10mod81Three
import Dedekind.Data.M10mod81Two
import Dedekind.Data.M10mod81One

/-!
# `M 10` modulo 81

The Sylow 3-subgroup of `S₁₀` has order 81. The counts for the subgroups of order 9, 27 and 81 are those of the proof modulo 27;
the new ones are for the subgroups of order 3: one, two and three 3-cycles.
The count for one 3-cycle is only needed modulo 27, so the certificate is checked for its three possible residues modulo 81.
-/

namespace Dedekind.M10mod81

open Dedekind.M10mod27 (r0 r1 r3 r4 r5 r6 r7 r8 r9 r10 r11)
open Dedekind.Rot Dedekind.Fold

/-- `r0` and `r1` list `a, a², b, b²`; the certificate needs the generators `a, b` -/
def q0 : Gens × ℕ := ([([(4,5),(5,6)],false), ([(7,8),(8,9)],false)], r0.2)
def q1 : Gens × ℕ := (r1.1.take 1 ++ (r1.1.drop 2).take 1, r1.2)

lemma q0_ok : Nat.card {f : D 10 // ∀ g ∈ q0.1, gEl 10 g • f = f} = q0.2 :=
  card_regen (ls := [[0], [0,0], [1], [1,1]]) (by native_decide) M10mod27.r0_ok

lemma q1_ok : Nat.card {f : D 10 // ∀ g ∈ q1.1, gEl 10 g • f = f} = q1.2 :=
  card_regen (ls := [[0], [0,0], [1], [1,1]]) (by native_decide) M10mod27.r1_ok

def g1 : Gens := [([(6,7),(7,8)],false)]
def g2 : Gens := [([(6,7),(7,8),(0,1),(1,2)],false)]
def g3 : Gens := [([(6,7),(7,8),(0,1),(1,2),(3,4),(4,5)],false)]

/-- the representatives, if there are `v` fixed points for one 3-cycle -/
def reps (v : ℕ) : Reps := #[q0, q1, q1, r3, r4, r5, r6, r7, r8, r9, r10, r11, (g1, v), (g2, 88), (g3, 16)]

lemma card_one : Nat.card {f : D 10 // ∀ g ∈ g1, gEl 10 g • f = f} ≡ 25 [MOD 27] :=
  card_type_one (by norm_num) run_one

lemma card_two : Nat.card {f : D 10 // ∀ g ∈ g2, gEl 10 g • f = f} ≡ 88 [MOD 243] :=
  card_type (s := cy1) (by unfold WOk cy1; decide) run_two

lemma card_three : Nat.card {f : D 10 // ∀ g ∈ g3, gEl 10 g • f = f} ≡ 16 [MOD 243] :=
  card_type (s := cy1 ++ cy2) (by unfold WOk cy1 cy2; decide) run_three

lemma reps_ok {v : ℕ} (hv : Nat.card {f : D 10 // ∀ g ∈ g1, gEl 10 g • f = f} ≡ v [MOD 81]) :
    ∀ r ∈ (reps v).toList, Nat.card {f : D 10 // ∀ g ∈ r.1, gEl 10 g • f = f} ≡ r.2 [MOD 81] := by
  have old : ∀ r ∈ M10mod27.reps.toList, Nat.card {f : D 10 // ∀ g ∈ r.1, gEl 10 g • f = f} ≡ r.2 [MOD 81] := by
    intro r hr; rw [M10mod27.reps_ok r hr]
  have e : (reps v).toList = [q0, q1, q1] ++ (M10mod27.reps.toList.drop 3 ++ [(g1, v), (g2, 88), (g3, 16)]) := rfl
  intro r hr
  rw [e, List.mem_append, List.mem_append] at hr
  rcases hr with hr | hr | hr
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · rw [q0_ok]
    · rw [q1_ok]
    · rw [q1_ok]
  · exact old r (List.mem_of_mem_drop hr)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact hv
    · exact card_two.of_dvd (by norm_num)
    · exact card_three.of_dvd (by norm_num)

instance : Fact (Nat.Prime cert.p) := ⟨show Nat.Prime 3 by norm_num⟩

theorem check_ok : ∀ j < 3, cert.check (reps (25 + 27 * j)) 16 = true := by native_decide

theorem main : (M 10 : ℤ) ≡ 16 [ZMOD 81] := by
  obtain ⟨j, hj, h⟩ : ∃ j < 3, Nat.card {f : D 10 // ∀ g ∈ g1, gEl 10 g • f = f} ≡ 25 + 27 * j [MOD 81] := by
    have h := card_one
    generalize Nat.card {f : D 10 // ∀ g ∈ g1, gEl 10 g • f = f} = m at h
    refine ⟨m % 81 / 27, by omega, ?_⟩
    unfold Nat.ModEq at h ⊢; omega
  have h := Cert.sound_mod cert (reps (25 + 27 * j)) 16 (check_ok j hj) (reps_ok h)
  have e : ((cert.p : ℤ) ^ cert.k) = 81 := by show (((3 : ℕ) : ℤ) ^ 4) = 81; norm_num
  rw [e] at h
  exact h

end Dedekind.M10mod81
