import Dedekind.Reach

/-!
# A verified memoised counter

`cnt` counts the functions on the `n`-cube that respect monotonicity and a list of generators.
Soundness (`count_sound`) needs no trust in the order in which points are chosen.
-/

namespace Dedekind

/-- set of points of a mask -/
def toSet (n S : ℕ) : Finset (Fin (2^n)) := Finset.univ.filter fun x => S.testBit x.1

lemma testBit_diffM (S R x : ℕ) : (diffM S R).testBit x = (S.testBit x && !R.testBit x) := by
  unfold diffM
  rw [Nat.testBit_xor, Nat.testBit_and]
  cases S.testBit x <;> cases R.testBit x <;> rfl

variable {n : ℕ} {gens : Gens} (hok : gensOk n gens = true)

lemma toSet_diffM (S R : ℕ) (x : Fin (2^n)) (a : Bool)
    (hR : ∀ y : Fin (2^n), R.testBit y.1 = true ↔ ∃ b, (sys n gens hok).imp (x, a) (y, b)) :
    toSet n (diffM S R) = toSet n S \ (sys n gens hok).R x a := by
  classical
  ext y
  simp only [toSet, ImpSys.R, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
    testBit_diffM, Bool.and_eq_true, Bool.not_eq_true', ← hR, Bool.not_eq_true]

lemma mkRow_spec {x : ℕ} (hx : x < 2^n) {r : Row} (h : mkRow n (acts n gens) x = some r) :
    (∀ y : Fin (2^n), r.r1.testBit y.1 = true ↔ ∃ b, (sys n gens hok).imp (⟨x, hx⟩, true) (y, b)) ∧
    (∀ y : Fin (2^n), r.r0.testBit y.1 = true ↔ ∃ b, (sys n gens hok).imp (⟨x, hx⟩, false) (y, b)) ∧
    (r.bad1 = true ↔ (sys n gens hok).imp (⟨x, hx⟩, true) (⟨x, hx⟩, false)) ∧
    (r.bad0 = true ↔ (sys n gens hok).imp (⟨x, hx⟩, false) (⟨x, hx⟩, true)) := by
  unfold mkRow at h
  simp only at h
  split_ifs at h with hc
  rw [Bool.and_eq_true] at hc
  have h1 := reach_iff hok (l := (⟨x, hx⟩, true)) rfl hc.1
  have h0 := reach_iff hok (l := (⟨x, hx⟩, false)) rfl hc.2
  simp only [Option.some.injEq] at h
  subst h
  refine ⟨fun y => ?_, fun y => ?_, ?_, ?_⟩
  · rw [Bool.exists_bool, ← h1 y y.2, ← h1 y y.2]; simp [LSet.mem, or_comm]
  · rw [Bool.exists_bool, ← h0 y y.2, ← h0 y y.2]; simp [LSet.mem, or_comm]
  · rw [← h1 x hx]; simp [LSet.mem]
  · rw [← h0 x hx]; simp [LSet.mem]

def Inv (m : Memo) : Prop := ∀ S v, m[S]? = some v → v = (sys n gens hok).N (toSet n S)

lemma cnt_sound (piv : ℕ → ℕ) (k S : ℕ) (m : Memo) (hm : Inv hok m) {v m'}
    (h : cnt n (mkTab n gens) piv k S m = some (v, m')) :
    v = (sys n gens hok).N (toSet n S) ∧ Inv hok m' := by
  classical
  induction k generalizing S m v m' with
  | zero => simp [cnt] at h
  | succ k ih =>
    unfold cnt at h
    split_ifs at h with h0
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨?_, hm⟩
      have : toSet n S = ∅ := by subst h0; simp [toSet]
      rw [this, ImpSys.N_empty]
    · split at h
      · next v0 hv =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨hm S _ hv, hm⟩
      · simp only at h
        split_ifs at h with hp
        split at h
        · next r hr =>
          obtain ⟨hx, hr'⟩ : ∃ hx : piv S < 2^n, mkRow n (acts n gens) (piv S) = some r := by
            simp only [mkTab, Array.getElem?_map, Option.map_eq_some_iff] at hr
            obtain ⟨a, ha, hr⟩ := hr
            obtain ⟨hlt, ha⟩ := Array.getElem?_eq_some_iff.1 ha
            simp only [Array.size_range] at hlt
            simp only [Array.getElem_range] at ha
            subst ha
            exact ⟨hlt, hr⟩
          obtain ⟨s1, s0, b1, b0⟩ := mkRow_spec hok hx hr'
          have hmem : (⟨piv S, hx⟩ : Fin (2^n)) ∈ toSet n S := by simp [toSet, hp]
          have hbr := ImpSys.card_branch (I := sys n gens hok) hmem
          split at h
          · simp at h
          · next v1 m1 h1 =>
            split at h
            · simp at h
            · next v0 m0 h2 =>
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              have e1 : v1 = (if (sys n gens hok).imp (⟨piv S, hx⟩, true) (⟨piv S, hx⟩, false) then 0
                  else (sys n gens hok).N (toSet n S \ (sys n gens hok).R ⟨piv S, hx⟩ true)) ∧ Inv hok m1 := by
                by_cases hb : r.bad1 = true
                · rw [if_pos hb] at h1
                  simp only [Option.some.injEq, Prod.mk.injEq] at h1
                  rw [if_pos (b1.1 hb)]
                  exact ⟨h1.1.symm, h1.2 ▸ hm⟩
                · rw [if_neg hb] at h1
                  rw [if_neg (fun h => hb (b1.2 h)), ← toSet_diffM hok S r.r1 _ _ s1]
                  exact ih _ _ hm h1
              have e0 : v0 = (if (sys n gens hok).imp (⟨piv S, hx⟩, false) (⟨piv S, hx⟩, true) then 0
                  else (sys n gens hok).N (toSet n S \ (sys n gens hok).R ⟨piv S, hx⟩ false)) ∧ Inv hok m0 := by
                by_cases hb : r.bad0 = true
                · rw [if_pos hb] at h2
                  simp only [Option.some.injEq, Prod.mk.injEq] at h2
                  rw [if_pos (b0.1 hb)]
                  exact ⟨h2.1.symm, h2.2 ▸ e1.2⟩
                · rw [if_neg hb] at h2
                  rw [if_neg (fun h => hb (b0.2 h)), ← toSet_diffM hok S r.r0 _ _ s0]
                  exact ih _ _ e1.2 h2
              have hv : v1 + v0 = (sys n gens hok).N (toSet n S) := by rw [hbr, ← e1.1, ← e0.1]
              refine ⟨hv, fun S' v' h' => ?_⟩
              rw [Std.HashMap.getElem?_insert] at h'
              split_ifs at h' with hS
              · simp only [beq_iff_eq] at hS
                subst hS
                simp only [Option.some.injEq] at h'
                rw [← h', hv]
              · exact e0.2 S' v' h'
        · simp at h

/-- number of signed-invariant monotone functions, as a function on `Fin (2^n)` -/
theorem count_sound {piv : ℕ → ℕ} {v : ℕ} (h : countWith n gens piv = some v) :
    v = (sys n gens hok).N Finset.univ := by
  unfold countWith at h
  rw [if_pos hok, Option.map_eq_some_iff] at h
  obtain ⟨⟨v', m'⟩, h, rfl⟩ := h
  have := (cnt_sound hok piv _ _ _ (fun S v h => by simp at h) h).1
  simp only at this ⊢
  rw [this]
  congr 1
  ext x
  simp [toSet, testBit_fullM]

end Dedekind
