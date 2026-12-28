import Dedekind.TwoSym
import DedekindPair.Steps

/-!
# Sums over everything below, one point at a time

The program adds entries of a table to each other, in a fixed order.  This is linear in the table, so it is enough to know
what it does to the unit vectors, and that is checked by computation (`stepsOk`).
-/

namespace Dedekind.Collapse

open Finset Dedekind.Gram Dedekind.Grid Dedekind.Fold

/-- one step -/
def stL (e : ℕ) : (ℕ → ℕ) →ₗ[ℕ] (ℕ → ℕ) where
  toFun v := fun x => v x + if x = stA e then v (stB e) else 0
  map_add' v w := by funext x; simp only [Pi.add_apply]; split_ifs <;> ring
  map_smul' c v := by funext x; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring

/-- all steps, the first one first -/
def runL : List ℕ → (ℕ → ℕ) →ₗ[ℕ] (ℕ → ℕ)
  | [] => LinearMap.id
  | e :: l => (runL l).comp (stL e)

lemma runL_congr {n : ℕ} : ∀ (l : List ℕ), (∀ e ∈ l, stA e < n ∧ stB e < n) → ∀ {v v' : ℕ → ℕ},
    (∀ x < n, v x ≡ v' x [MOD 256]) → ∀ x < n, runL l v x ≡ runL l v' x [MOD 256]
  | [], _, _, _, h => h
  | e :: l, hl, v, v', h => by
    refine runL_congr l (fun e' he' => hl e' (List.mem_cons_of_mem _ he')) fun x hx => ?_
    show v x + (if x = stA e then v (stB e) else 0) ≡ v' x + (if x = stA e then v' (stB e) else 0) [MOD 256]
    refine (h x hx).add ?_
    split_ifs
    · exact h _ (hl e (by simp)).2
    · rfl

/-- steps from outside a set that is closed upwards do nothing to a table that is zero outside it -/
lemma runL_filter {u : ℕ → Bool} : ∀ (l : List ℕ), (∀ e ∈ l, u (stB e) = true → u (stA e) = true) → ∀ {v : ℕ → ℕ},
    (∀ x, u x = false → v x = 0) → runL (l.filter fun e => u (stB e)) v = runL l v
  | [], _, _, _ => rfl
  | e :: l, hl, v, h => by
    have hl' : ∀ e ∈ l, u (stB e) = true → u (stA e) = true := fun e' he' => hl e' (List.mem_cons_of_mem _ he')
    cases he : u (stB e)
    · rw [List.filter_cons_of_neg (by simp [he]), runL_filter l hl' h]
      show runL l v = runL l (stL e v)
      congr 1
      funext x
      show v x = v x + if x = stA e then v (stB e) else 0
      rw [h _ he]; simp
    · rw [List.filter_cons_of_pos (by simp [he])]
      show runL _ (stL e v) = runL l (stL e v)
      refine runL_filter l hl' fun x hx => ?_
      show v x + (if x = stA e then v (stB e) else 0) = 0
      rw [h x hx, if_neg]
      rintro rfl
      rw [hl e (by simp) he] at hx
      simp at hx

lemma runL_sum (l : List ℕ) {n : ℕ} {v : ℕ → ℕ} (hv : ∀ x, ¬ x < n → v x = 0) (x : ℕ) :
    runL l v x = ∑ k ∈ range n, v k * runL l (Pi.single k 1) x := by
  have : v = ∑ k ∈ range n, v k • (Pi.single k 1 : ℕ → ℕ) := by
    funext y
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [sum_ite_eq]
    split_ifs with h
    · rfl
    · exact hv y (by simpa using h)
  conv_lhs => rw [this]
  rw [map_sum, Finset.sum_apply]
  refine sum_congr rfl fun k _ => ?_
  rw [map_smul]; rfl

/-! ### The program -/

lemma bget_set {v : ByteArray} {i x : ℕ} (hi : i < v.size) (b : UInt8) :
    bget (v.set! i b) x = if x = i then b.toNat else bget v x := by
  obtain ⟨a⟩ := v
  show ((a.set! i b)[x]! : UInt8).toNat = if x = i then b.toNat else (a[x]! : UInt8).toNat
  have hi : i < a.size := hi
  rw [Array.set!_eq_setIfInBounds]
  split_ifs with h
  · subst h
    rw [getElem!_pos _ _ (by simpa using hi)]
    simp
  · by_cases hx : x < a.size
    · rw [getElem!_pos (a.setIfInBounds i b) x (by simpa using hx), getElem!_pos a x hx, Array.getElem_setIfInBounds_ne _ (Ne.symm h)]
    · rw [getElem!_neg (a.setIfInBounds i b) x (by simpa using hx), getElem!_neg a x hx]

lemma size_set {v : ByteArray} {i : ℕ} (b : UInt8) : (v.set! i b).size = v.size := by
  obtain ⟨a⟩ := v
  show (a.set! i b).size = a.size
  simp

lemma runSt_spec (s : Array ℕ) {n : ℕ} (hs : ∀ e ∈ s.toList, stA e < n ∧ stB e < n) : ∀ (k i : ℕ), i + k = s.size →
    ∀ v : ByteArray, v.size = n → ∀ x < n, bget (runSt s k i v) x ≡ runL (s.toList.drop i) (bget v) x [MOD 256]
  | 0, i, h, v, _, x, _ => by
    rw [List.drop_eq_nil_of_le (by simp; omega)]; rfl
  | k + 1, i, h, v, hv, x, hx => by
    have hi : i < s.toList.length := by simp; omega
    have e1 : s[i]! = s.toList[i] := by rw [getElem!_pos s i (by omega)]; simp
    obtain ⟨h1, h2⟩ := hs _ (List.getElem_mem hi)
    rw [List.drop_eq_getElem_cons hi, runSt]
    simp only [e1]
    generalize s.toList[i] = e at h1 h2
    refine (runSt_spec s hs k (i + 1) (by omega) _ ((size_set _).trans hv) x hx).trans ?_
    refine runL_congr _ (fun e' he' => hs e' (List.mem_of_mem_drop he')) (fun y hy => ?_) x hx
    rw [bget_set (hv ▸ h1)]
    show _ ≡ bget v y + (if y = stA e then bget v (stB e) else 0) [MOD 256]
    split_ifs with h3
    · subst h3
      rw [UInt8.toNat_add]
      exact Nat.mod_modEq _ _
    · rfl

section
variable {b : Bool} {D : Array UInt64}

lemma size_brow {n : ℕ} (f : ℕ → ℕ) : (brow n f).size = n := by
  show (Array.ofFn _).size = n
  simp

lemma stepsOk_spec {s : Array ℕ} (h : stepsOk b D s = true) :
    (∀ e ∈ s.toList, stA e < D.size ∧ stB e < D.size ∧ leB b D[stB e]! D[stA e]! = true) ∧
    ∀ k < D.size, ∀ x < D.size, runL s.toList (Pi.single k 1) x ≡ (if leB b D[k]! D[x]! = true then 1 else 0) [MOD 256] := by
  simp only [stepsOk, Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  have h1' : ∀ e ∈ s.toList, stA e < D.size ∧ stB e < D.size ∧ leB b D[stB e]! D[stA e]! = true := by
    intro e he
    have := (Array.all_eq_true_iff_forall_mem.1 h1) e (by simpa using he)
    simpa [and_assoc] using this
  refine ⟨h1', fun k hk x hx => ?_⟩
  have h3 := (Array.all_eq_true_iff_forall_mem.1 h2) ((parr D.size fun k =>
      (List.range D.size).all fun x => bget (runSt s s.size 0 (brow D.size fun x => if x == k then 1 else 0)) x ==
        if leB b D[k]! D[x]! then 1 else 0)[k]!) (by
      have hz : ∀ f : ℕ → Bool, (parr D.size f).size = D.size := by intro f; unfold parr; simp
      rw [getElem!_pos _ _ (by rw [hz]; exact hk)]
      exact Array.getElem_mem _)
  rw [parr_get _ hk] at h3
  simp only [id, List.all_eq_true, List.mem_range, beq_iff_eq] at h3
  rw [← h3 x hx]
  refine ((runSt_spec s (fun e he => ⟨(h1' e he).1, (h1' e he).2.1⟩) s.size 0 (by omega) _ (size_brow _) x hx).trans ?_).symm
  rw [List.drop_zero]
  refine runL_congr _ (fun e he => ⟨(h1' e he).1, (h1' e he).2.1⟩) (fun y hy => ?_) x hx
  rw [bget_brow _ hy, Pi.single_apply]
  by_cases h : y = k <;> simp [h] <;> rfl

lemma rowS_get {s : Array ℕ} (h : stepsOk b D s = true) {G : Array ByteArray} {g : ℕ → ℕ} {r c : ℕ} (hr : r < D.size)
    (hc : c < D.size) (hG : ∀ k < D.size, bget G[r]! k ≡ g k [MOD 256]) : bget (rowS D.size s G)[r]! c ≡
      ∑ k ∈ range D.size, (if leB b D[k]! D[c]! = true then g k else 0) [MOD 256] := by
  obtain ⟨h1, h2⟩ := stepsOk_spec h
  have h1' : ∀ e ∈ s.toList, stA e < D.size ∧ stB e < D.size := fun e he => ⟨(h1 e he).1, (h1 e he).2.1⟩
  unfold rowS
  rw [parr_get _ hr]
  refine (runSt_spec s h1' s.size 0 (by omega) _ (size_brow _) c hc).trans ?_
  rw [List.drop_zero]
  refine (runL_congr (v' := fun k => if k < D.size then g k else 0) _ h1' (fun k hk => ?_) c hc).trans ?_
  · rw [bget_brow _ hk]
    simp only [hk, if_true]
    exact (Nat.mod_modEq _ _).trans (hG k hk)
  rw [runL_sum _ (n := D.size) (fun k hk => by simp [hk])]
  refine sum_modEq fun k hk => ?_
  have hk := mem_range.1 hk
  refine ((h2 k hk c hc).mul_left _).trans ?_
  by_cases a : leB b D[k]! D[c]! = true <;> simp [a, hk] <;> rfl

lemma transp_get {n : ℕ} {G : Array ByteArray} {r c : ℕ} (hr : r < n) (hc : c < n) :
    bget (transp n G)[r]! c ≡ bget G[c]! r [MOD 256] := by
  unfold transp
  rw [parr_get _ hr, bget_brow _ hc]
  exact Nat.mod_modEq _ _

lemma zetaS_get {s : Array ℕ} (h : stepsOk b D s = true) {G : Array ByteArray} {g : ℕ → ℕ → ℕ}
    (hG : ∀ j < D.size, ∀ i < D.size, bget G[j]! i ≡ g i j [MOD 256])
    {i j : ℕ} (hi : i < D.size) (hj : j < D.size) : bget (zetaS D.size s G)[j]! i ≡
      ∑ j' ∈ range D.size, (if leB b D[j']! D[j]! = true then
        ∑ i' ∈ range D.size, (if leB b D[i']! D[i]! = true then g i' j' else 0) else 0) [MOD 256] := by
  unfold zetaS
  refine (transp_get hj hi).trans ?_
  exact rowS_get h hi hj fun k hk => (transp_get hi hk).trans (rowS_get h hk hi fun k' hk' => hG k hk k' hk')

end

end Dedekind.Collapse
