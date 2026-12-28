import Dedekind.RotOne
import Dedekind.RotLink
import Dedekind.Data.M7exact
import DedekindRot

/-! # From the values of the programs to the fixed points of the three types of 3-cycles on `D 10` -/

namespace Dedekind.Rot

open Finset Dedekind.Fold Dedekind.Gram Dedekind.Grid Dedekind.Collapse

lemma card_E6' : Fintype.card (E 6) = 7828354 := card_E6.trans M6_exact

lemma card_gens (w : Word) : Nat.card {f : Dedekind.D 10 // ∀ g ∈ ([(w, false)] : Gens), gEl 10 g • f = f} =
    Nat.card {f : Dedekind.D 10 // gEl 10 (w, false) • f = f} :=
  Nat.card_congr (Equiv.subtypeEquivRight fun f => by simp)

theorem card_type {s : Word} {Gc Gn : Array Word} {v : ℕ} (hs : WOk 6 s) (h : rotTwo s Gc Gn 7828354 = some v) :
    Nat.card {f : Dedekind.D 10 // ∀ g ∈ ([((6, 7) :: (7, 8) :: s, false)] : Gens), gEl 10 g • f = f} ≡ v [MOD 243] := by
  obtain ⟨σ, rfl, hσ⟩ := card_rotTwo h card_E6'
  rw [card_gens, card_rot10 hs]; exact hσ

lemma sumSome_spec {f : ℕ → Option ℕ} : ∀ {n r : ℕ}, sumSome f n = some r →
    ∃ v : ℕ → ℕ, (∀ i < n, f i = some (v i)) ∧ r = ∑ i ∈ range n, v i
  | 0, r, h => ⟨fun _ => 0, by simp, by simpa [sumSome, eq_comm] using h⟩
  | n+1, r, h => by
    unfold sumSome at h
    split at h
    · cases h
    · rename_i a ha
      split at h
      · cases h
      · rename_i b hb
        obtain ⟨v, hv, rfl⟩ := sumSome_spec ha
        refine ⟨fun i => (f i).getD 0, fun i hi => ?_, ?_⟩
        · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
          · simp [hv i hi]
          · simp [hb]
        · rw [sum_range_succ, hb]
          have e : ∑ i ∈ range n, (f i).getD 0 = ∑ i ∈ range n, v i :=
            sum_congr rfl fun i hi => by simp [hv i (mem_range.1 hi)]
          rw [e]; simpa [eq_comm] using h

theorem card_type_one {nP v : ℕ} (hP : 0 < nP) (h : rotOneAll nP = some v) :
    Nat.card {f : Dedekind.D 10 // ∀ g ∈ ([([(6, 7), (7, 8)], false)] : Gens), gEl 10 g • f = f} ≡ v [MOD 27] := by
  unfold rotOneAll at h
  obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨w, hw, rfl⟩ := sumSome_spec hr
  rw [card_gens, card_rot10 (s := []) (fun _ h => absurd h List.not_mem_nil)]
  exact ((card_rotOne hP hw card_E6').of_dvd (by norm_num)).trans (Nat.mod_modEq _ _).symm

end Dedekind.Rot
