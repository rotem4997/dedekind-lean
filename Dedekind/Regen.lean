import Dedekind.Sylow
import DedekindCompute.Cert

/-!
# Fixed-point counts depend only on the generated group
-/

namespace Dedekind

/-- the product of the generators with the indices `l` -/
def prodW (B : Gens) (l : List ℕ) : List (ℕ × ℕ) × Bool :=
  l.foldr (fun i w => ((B.getD i ([], false)).1 ++ w.1, (B.getD i ([], false)).2 ^^ w.2)) ([], false)

/-- the elements of `G` are the products of elements of `B` listed in `ls` -/
def prodsOk (n : ℕ) (B G : Gens) (ls : List (List ℕ)) : Bool :=
  gensOk n B && gensOk n G && decide (ls.length = G.length) &&
  (G.zip ls).all fun p => p.2.all (fun i => decide (i < B.length)) && (p.1.2 == (prodW B p.2).2) &&
    (List.range n).all fun x => wIdx p.1.1 x == wIdx (prodW B p.2).1 x

/-- all of `B` is in `G`, and the elements of `G` are the products of elements of `B` listed in `ls` -/
def regenOk (n : ℕ) (B G : Gens) (ls : List (List ℕ)) : Bool :=
  prodsOk n B G ls && B.all fun b => G.contains b

lemma gEl_append {n : ℕ} (v w : List (ℕ × ℕ)) (a b : Bool) :
    gEl n (v ++ w, a ^^ b) = gEl n (v, a) * gEl n (w, b) := by
  apply Prod.ext
  · simp [gEl, wPerm]
  · cases a <;> cases b <;> simp [gEl]

lemma gEl_prodW_smul {n : ℕ} {B : Gens} (f : D n) (h : ∀ b ∈ B, gEl n b • f = f) (l : List ℕ)
    (hl : ∀ i ∈ l, i < B.length) : gEl n (prodW B l) • f = f := by
  induction l with
  | nil =>
    have : gEl n (prodW B []) = 1 := by apply Prod.ext <;> simp [gEl, wPerm, prodW]
    rw [this, one_smul]
  | cons i l ih =>
    have e : gEl n (prodW B (i :: l)) = gEl n (B.getD i ([], false)) * gEl n (prodW B l) := by
      rw [← gEl_append]; rfl
    have hi := hl i (by simp)
    rw [e, mul_smul, ih fun j hj => hl j (by simp [hj])]
    apply h
    simp [List.getD, hi]

lemma wok_of_gensOk {n : ℕ} {K : Gens} (hK : gensOk n K = true) : ∀ g ∈ K, WOk n g.1 := by
  intro g hg t ht
  simp only [gensOk, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hK
  exact hK g hg t ht

lemma prodW_wok {n : ℕ} {B : Gens} (hB : gensOk n B = true) (l : List ℕ) (hl : ∀ i ∈ l, i < B.length) :
    WOk n (prodW B l).1 := by
  induction l with
  | nil => intro t ht; simp [prodW] at ht
  | cons j l ih =>
    intro t ht
    have hj := hl j (by simp)
    simp only [prodW, List.foldr_cons, List.mem_append] at ht
    rcases ht with ht | ht
    · refine wok_of_gensOk hB (B.getD j ([], false)) ?_ t ht
      simp [List.getD, hj]
    · exact ih (fun k hk => hl k (by simp [hk])) t ht

lemma fix_of_prods {n : ℕ} {B G : Gens} {ls : List (List ℕ)} (h : prodsOk n B G ls = true) (f : D n)
    (hf : ∀ g ∈ B, gEl n g • f = f) : ∀ g ∈ G, gEl n g • f = f := by
  intro g hg
  simp only [prodsOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.mem_range, beq_iff_eq] at h
  obtain ⟨⟨⟨hB, hGo⟩, hlen⟩, hz⟩ := h
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hg
  have hi' : i < ls.length := hlen ▸ hi
  have hm : (G[i], ls[i]) ∈ G.zip ls := by
    rw [← List.getElem_zip (h := by simp [hi, hi'])]; exact List.getElem_mem _
  obtain ⟨⟨h1, h2⟩, h3⟩ := hz _ hm
  simp only at h1 h2 h3
  have e : gEl n G[i] = gEl n (prodW B ls[i]) := by
    apply Prod.ext
    · apply Equiv.ext; intro x; apply Fin.ext
      show ((wPerm _ _ x : Fin n) : ℕ) = ((wPerm _ _ x : Fin n) : ℕ)
      rw [wPerm_val (wok_of_gensOk hGo _ (List.getElem_mem hi)), wPerm_val (prodW_wok hB _ h1)]
      exact h3 x x.2
    · simp [gEl, h2]
  rw [e]
  exact gEl_prodW_smul f hf _ h1

theorem card_regen {n v : ℕ} {B G : Gens} {ls : List (List ℕ)} (h : regenOk n B G ls = true)
    (hG : Nat.card {f : D n // ∀ g ∈ G, gEl n g • f = f} = v) :
    Nat.card {f : D n // ∀ g ∈ B, gEl n g • f = f} = v := by
  rw [← hG]
  simp only [regenOk, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at h
  exact Nat.card_congr (Equiv.subtypeEquivRight fun f => ⟨fix_of_prods h.1 f, fun hf g hg => hf g (h.2 g hg)⟩)

end Dedekind
