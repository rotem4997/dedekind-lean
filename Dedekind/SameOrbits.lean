import Dedekind.FoldLink

/-!
# Groups with the same orbits on the points of the cube have the same fixed functions
-/

namespace Dedekind.Collapse

/-- points that the words of `G` reach from `x` in at most `k` steps -/
def orbL (G : List Word) (x : ℕ) : ℕ → List ℕ
  | 0 => [x]
  | k + 1 => (orbL G x k).flatMap fun y => y :: G.map fun w => wP w y

/-- each word of `B` moves each point inside its `G`-orbit -/
def covers (n : ℕ) (G B : List Word) (k : ℕ) : Bool :=
  G.all (wordOk n) && B.all (wordOk n) && (List.range (2^n)).all fun x =>
    let o := orbL G x k
    B.all fun b => o.contains (wP b x)

lemma orbL_fix {n : ℕ} {G : List Word} (hG : ∀ w ∈ G, WOk n w) {f : D n} (h : ∀ g ∈ wg G, gEl n g • f = f) {x : ℕ}
    (k : ℕ) : ∀ y ∈ orbL G x k, f.1 (dec n y) = f.1 (dec n x) := by
  induction k with
  | zero => intro y hy; rw [List.mem_singleton.1 hy]
  | succ k ih =>
    intro y hy
    obtain ⟨z, hz, hy⟩ := List.mem_flatMap.1 hy
    rcases List.mem_cons.1 hy with rfl | hy
    · exact ih _ hz
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hy
      have := (fix_word (hG w hw) f).1 (h _ (List.mem_map.2 ⟨w, hw, rfl⟩)) (dec n z)
      rw [dec_wP (hG w hw), this]; exact ih _ hz

lemma covers_fix {n k : ℕ} {G B : List Word} (hc : covers n G B k = true) (f : D n)
    (h : ∀ g ∈ wg G, gEl n g • f = f) : ∀ g ∈ wg B, gEl n g • f = f := by
  simp only [covers, Bool.and_eq_true, List.all_eq_true, wordOk_iff, List.mem_range, List.contains_iff_mem] at hc
  obtain ⟨⟨hG, hB⟩, hc⟩ := hc
  intro g hg
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hg
  refine (fix_word (hB b hb) f).2 fun v => ?_
  obtain ⟨x, rfl⟩ := (decEquiv n).surjective v
  show f.1 (dec n x.1 ∘ wPerm n b) = f.1 (dec n x.1)
  rw [← dec_wP (hB b hb)]
  exact orbL_fix hG h k _ (hc x.1 x.2 b hb)

/-- **Groups with the same orbits.** -/
theorem card_covers {n k v m : ℕ} {G B : List Word} (h : (covers n G B k && covers n B G k) = true)
    (hB : Nat.card {f : D n // ∀ g ∈ wg B, gEl n g • f = f} ≡ v [MOD m]) :
    Nat.card {f : D n // ∀ g ∈ wg G, gEl n g • f = f} ≡ v [MOD m] := by
  rw [Bool.and_eq_true] at h
  rwa [Nat.card_congr (Equiv.subtypeEquivRight fun f => ⟨covers_fix h.1 f, covers_fix h.2 f⟩)]

end Dedekind.Collapse
