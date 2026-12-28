import Dedekind.Split
import DedekindPar

/-!
# Soundness of the count in pieces
-/

namespace Dedekind

open Dedekind

variable {n : ℕ} {gens : Gens}

lemma InvD_empty (hok : gensOk n gens = true) (T : DTab) : InvD hok T emptyMemo := by
  intro S v h
  simp [emptyMemo] at h

lemma countPieces_inv (hok : gensOk n gens = true) {T : DTab} (hT : T.Good n gens) {nf : W6 → W6}
    (hts : ∀ s, (sys n gens hok).N (T.set n (nf s)) = (sys n gens hok).N (T.set n s)) (k lim : ℕ) :
    ∀ (l : List W6) (m M : MemoV), InvD hok T m → InvD hok T M → InvD hok T (countPieces nf T k lim l m M) := by
  intro l
  induction l with
  | nil => intro m M _ hM; exact hM
  | cons s l ih =>
    intro m M hm hM
    unfold countPieces
    have hm0 : InvD hok T (if m.size > lim then emptyMemo else m) := by
      split_ifs
      · exact InvD_empty hok T
      · exact hm
    split
    · exact ih _ M (InvD_empty hok T) hM
    · next v m' h =>
      have hs := cntD_sound hok hT hts _ _ _ _ hm0 h
      refine ih _ _ hs.2 fun S' v' h' => ?_
      rw [Std.HashMap.getElem?_insert] at h'
      split_ifs at h' with hS
      · simp only [beq_iff_eq] at hS
        subst hS
        simp only [Option.some.injEq] at h'
        rw [← h']
        exact hs.1
      · exact hM S' v' h'

/-- **Certified fixed-point count modulo `2 ^ 30`, computed in pieces.** -/
theorem card_fixed_pieces {sy : List SymStep} {S0 : UInt64} {lim v : ℕ} (h : countP n gens sy S0 lim = some v) :
    Nat.card {f : D n // ∀ g ∈ gens, gEl n g • f = f} ≡ v [MOD modV] := by
  unfold countP at h
  simp only at h
  generalize mkDTab n gens = T at h
  split_ifs at h with h1
  simp only [Bool.and_eq_true, List.all_eq_true] at h1
  obtain ⟨⟨hok, hT⟩, hsy⟩ := h1
  have hT := DTab.good hT
  rw [Option.map_eq_some_iff] at h
  obtain ⟨⟨v', m'⟩, h, rfl⟩ := h
  have hts := N_normS hok fun s => N_walk6 hok hT s sy hsy s s rfl rfl
  have := (cntD_sound hok hT hts _ _ _ _ (countPieces_inv hok hT hts _ _ _ _ _ (InvD_empty hok T) (InvD_empty hok T)) h).1
  simp only at this ⊢
  rw [← N_univ hok]
  refine Nat.ModEq.trans ?_ this.symm
  have e : T.set n (W6.ofNat (classMask T.V fun _ => true)) = Finset.univ := by
    ext x
    have hc := hT.hcls x x.2
    have hV := hT.hV
    simp only [DTab.set, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [W6.bit_ofNat _ _ (by omega), testBit_classMask]
    simp [hc]
  rw [show fullC T = W6.ofNat (classMask T.V fun _ => true) from rfl, e]

/-- the same modulo `128` -/
theorem card_fixed_pieces128 {sy : List SymStep} {S0 : UInt64} {lim v : ℕ}
    (h : (countP n gens sy S0 lim).map (· % 128) = some v) :
    Nat.card {f : D n // ∀ g ∈ gens, gEl n g • f = f} ≡ v [MOD 128] := by
  rw [Option.map_eq_some_iff] at h
  obtain ⟨w, hw, rfl⟩ := h
  exact ((card_fixed_pieces hw).of_dvd (by decide)).trans (Nat.mod_modEq _ _).symm

end Dedekind
