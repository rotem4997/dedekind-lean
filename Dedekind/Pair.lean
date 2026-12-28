import Dedekind.Steps
import DedekindPair.Pair

/-!
# Sums over all monotone functions of six variables, as pairs of functions of five variables
-/

namespace Dedekind.Collapse

open Finset Dedekind.Gram Dedekind.Grid Dedekind.Fold

/-- the pairs `(i, j)` with `D i ⊆ D j` describe the lattice, in the order chosen by `b` -/
structure PRep {L : Type*} [Lattice L] [Fintype L] (b : Bool) (D : Array UInt64) (H : Array ℕ) (ψ : ℕ → ℕ → L) : Prop where
  sum : ∀ F : L → ℕ, ∑ z, F z = ∑ j ∈ range D.size, ∑ i ∈ range D.size, if val6 D i j = true then F (ψ i j) else 0
  hle : ∀ i < D.size, ∀ j < D.size, ∀ i' < D.size, ∀ j' < D.size, val6 D i j = true → val6 D i' j' = true →
    (ψ i j ≤ ψ i' j' ↔ leB b D[i]! D[i']! = true ∧ leB b D[j]! D[j']! = true)
  op : ∀ i < D.size, ∀ j < D.size, ∀ i' < D.size, ∀ j' < D.size, val6 D i j = true → val6 D i' j' = true →
    posOf H (opB b D[i]! D[i']!) < D.size ∧ posOf H (opB b D[j]! D[j']!) < D.size ∧
    val6 D (posOf H (opB b D[i]! D[i']!)) (posOf H (opB b D[j]! D[j']!)) = true ∧
    ψ (posOf H (opB b D[i]! D[i']!)) (posOf H (opB b D[j]! D[j']!)) = ψ i j ⊓ ψ i' j'

/-! ### The loops and tables -/

lemma rowSum_eq (P : ByteArray) (l : Array ℕ) (k i acc : ℕ) :
    rowSum P l k i acc = acc + ∑ t ∈ range k, bget P l[i + t]! := by
  induction k generalizing i acc with
  | zero => simp [rowSum]
  | succ k ih =>
    rw [rowSum, ih, sum_range_succ']
    simp only [add_zero, add_assoc, add_comm 1]
    ring_nf

lemma triLoop_eq (P Q : ByteArray) (m j l : Array ℕ) (k i acc : ℕ) :
    triLoop P Q m j l k i acc = acc + ∑ t ∈ range k, bget P m[l[i + t]!]! * bget Q j[l[i + t]!]! := by
  induction k generalizing i acc with
  | zero => simp [triLoop]
  | succ k ih =>
    rw [triLoop, ih, sum_range_succ']
    simp only [add_zero, add_assoc, add_comm 1]
    ring_nf

section tables
variable {b : Bool} {D : Array UInt64}

lemma lst_sum (c : ℕ) (F : ℕ → ℕ) :
    ∑ t ∈ range (lst b D c).size, F (lst b D c)[t]! = ∑ k ∈ range D.size, if leB b D[k]! D[c]! = true then F k else 0 :=
  filter_sum D.size (fun x => leB b D[x]! D[c]!) F

lemma maskT_get {G : Array ByteArray} {g : ℕ → ℕ → ℕ}
    (hG : ∀ j < D.size, ∀ i < D.size, val6 D i j = true → bget G[j]! i ≡ g i j [MOD 256]) :
    ∀ j < D.size, ∀ i < D.size, bget (maskT D G)[j]! i ≡ (if val6 D i j = true then g i j else 0) [MOD 256] := by
  intro j hj i hi
  unfold maskT
  rw [parr_get _ hj]
  simp only
  rw [bget_brow _ hi]
  refine (Nat.mod_modEq _ _).trans ?_
  split_ifs with h
  · exact hG j hj i hi h
  · rfl

end tables

section
variable {L : Type*} [Lattice L] [Fintype L] {b : Bool} {D : Array UInt64} {H : Array ℕ} {ψ : ℕ → ℕ → L}

open Classical in
lemma PRep.below (R : PRep b D H ψ) (f : L → ℕ) {i j : ℕ} (hi : i < D.size) (hj : j < D.size) (hv : val6 D i j = true) :
    ∑ j' ∈ range D.size, (if leB b D[j']! D[j]! = true then
      ∑ i' ∈ range D.size, (if leB b D[i']! D[i]! = true then (if val6 D i' j' = true then f (ψ i' j') else 0) else 0) else 0) =
    ∑ z : L, if z ≤ ψ i j then f z else 0 := by
  rw [R.sum]
  refine sum_congr rfl fun j' hj' => ?_
  rw [show (if leB b D[j']! D[j]! = true then
      ∑ i' ∈ range D.size, (if leB b D[i']! D[i]! = true then (if val6 D i' j' = true then f (ψ i' j') else 0) else 0) else 0) =
      ∑ i' ∈ range D.size, (if leB b D[j']! D[j]! = true then
        (if leB b D[i']! D[i]! = true then (if val6 D i' j' = true then f (ψ i' j') else 0) else 0) else 0) by
    split_ifs <;> simp]
  refine sum_congr rfl fun i' hi' => ?_
  by_cases h : val6 D i' j' = true
  · have := R.hle i' (mem_range.1 hi') j' (mem_range.1 hj') i hi j hj h hv
    simp only [h, if_true, this]
    by_cases a1 : leB b D[i']! D[i]! = true <;> by_cases a2 : leB b D[j']! D[j]! = true <;> simp [a1, a2]
  · simp [h]

/-- twice summed: the table of `HH` -/
lemma HH_eq {σ : L → L} (hm : Monotone σ) (u : L) : HH σ u =
    ∑ p : L, @ite _ (p ≤ u) (Classical.propDecidable _)
      (∑ x : L, @ite _ (x ≤ p) (Classical.propDecidable _) (@ite _ (σ x = x) (Classical.propDecidable _) 1 0) 0) 0 := by
  classical
  unfold HH
  refine sum_congr rfl fun p _ => if_congr Iff.rfl (sum_congr rfl fun x _ => ?_) rfl
  by_cases h : σ x = x
  · have : x ≤ p ⊓ σ p ↔ x ≤ p := by
      rw [le_inf_iff]
      exact ⟨fun h1 => h1.1, fun h1 => ⟨h1, by have := hm h1; rwa [h] at this⟩⟩
    simp [h, this]
  · simp [h]

lemma tabHH (R : PRep b D H ψ) {s : Array ℕ} (hst : stepsOk b D s = true) {σ : L → L} (hm : Monotone σ) {Fx : Array ByteArray} {fx : ℕ → ℕ → Prop}
    (hF : ∀ j < D.size, ∀ i < D.size, bget Fx[j]! i = @ite _ (val6 D i j = true ∧ fx i j) (Classical.propDecidable _) 1 0)
    (hf : ∀ i < D.size, ∀ j < D.size, val6 D i j = true → (fx i j ↔ σ (ψ i j) = ψ i j))
    {i j : ℕ} (hi : i < D.size) (hj : j < D.size) (hv : val6 D i j = true) :
    bget (zetaS D.size s (maskT D (zetaS D.size s Fx)))[j]! i ≡
      HH σ (ψ i j) [MOD 256] := by
  classical
  have h1 : ∀ j < D.size, ∀ i < D.size, bget Fx[j]! i ≡
      (if val6 D i j = true then (fun z => if σ z = z then 1 else 0) (ψ i j) else 0) [MOD 256] := by
    intro j hj i hi
    rw [hF j hj i hi]
    by_cases h : val6 D i j = true
    · simp only [h, true_and, if_true, hf i hi j hj h]; congr
    · simp only [h]; simp; rfl
  have h2 := maskT_get (g := fun i j => (fun p => ∑ x : L, if x ≤ p then (if σ x = x then 1 else 0) else 0) (ψ i j))
    fun j hj i hi hv => (zetaS_get hst h1 hi hj).trans (congrArg (· % 256) (R.below (fun z => if σ z = z then 1 else 0) hi hj hv))
  refine (zetaS_get hst h2 hi hj).trans (congrArg (· % 256) ?_)
  refine (R.below (fun p => ∑ x : L, if x ≤ p then (if σ x = x then 1 else 0) else 0) hi hj hv).trans ?_
  rw [HH_eq hm]

/-- the term of the middle value `c` -/
noncomputable def TT (σ : L → L) (c : L) : ℕ := ∑ a : L, HH σ (a ⊓ c) *
  HH (L := Lᵒᵈ) (fun x => OrderDual.toDual (σ (OrderDual.ofDual x))) (OrderDual.toDual (a ⊔ c))

lemma bigIn_modEq (R : PRep true D H ψ) (R' : PRep (L := Lᵒᵈ) false D H fun i j => OrderDual.toDual (ψ i j)) {σ : L → L}
    {U V : Array ByteArray} (hU : ∀ i < D.size, ∀ j < D.size, val6 D i j = true → bget U[j]! i ≡ HH σ (ψ i j) [MOD 256])
    (hV : ∀ i < D.size, ∀ j < D.size, val6 D i j = true → bget V[j]! i ≡
      HH (L := Lᵒᵈ) (fun x => OrderDual.toDual (σ (OrderDual.ofDual x))) (OrderDual.toDual (ψ i j)) [MOD 256])
    {ci cj : ℕ} (hi : ci < D.size) (hj : cj < D.size) (hv : val6 D ci cj = true) :
    bigIn D H (parr D.size (lst true D)) U V ci cj ≡ TT σ (ψ ci cj) [MOD 256] := by
  unfold bigIn TT
  simp only
  rw [sumTo_eq, R.sum]
  refine sum_modEq fun j hj' => ?_
  have hj' := mem_range.1 hj'
  rw [triLoop_eq, zero_add, parr_get _ hj', ofFn_get _ hj', ofFn_get _ hj']
  simp only [zero_add]
  rw [lst_sum (b := true) j fun i => bget U[posOf H (D[j]! &&& D[cj]!)]!
      (Array.ofFn (n := D.size) fun t => posOf H (D[t.1]! &&& D[ci]!))[i]! *
    bget V[posOf H (D[j]! ||| D[cj]!)]! (Array.ofFn (n := D.size) fun t => posOf H (D[t.1]! ||| D[ci]!))[i]!]
  refine sum_modEq fun i hi' => ?_
  have hi' := mem_range.1 hi'
  show (if val6 D i j = true then _ else 0) ≡ _ [MOD 256]
  split_ifs with h
  · rw [ofFn_get _ hi', ofFn_get _ hi']
    obtain ⟨a1, a2, a3, a4⟩ := R.op i hi' j hj' ci hi cj hj h hv
    obtain ⟨b1, b2, b3, b4⟩ := R'.op i hi' j hj' ci hi cj hj h hv
    have e1 := hU _ a1 _ a2 a3
    have e2 := hV _ b1 _ b2 b3
    rw [a4] at e1
    rw [b4] at e2
    exact e1.mul e2
  · rfl

lemma redOkF_spec {n : ℕ} {T : List (Array ℕ)} {R d : Array ℕ} (h : redOkF n T R d = true) {F : ℕ → ℕ}
    (hT : ∀ s ∈ T, ∀ i < n * n, pmap n s i < n * n ∧ F (pmap n s i) = F i) :
    ∀ i < n * n, R[i]! < n * n ∧ R[R[i]!]! = R[i]! ∧ F R[i]! = F i := by
  simp only [redOkF, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq, List.any_eq_true, Bool.and_eq_true,
    decide_eq_true_eq] at h
  have key : ∀ k, ∀ i < n * n, d[i]! ≤ k → R[i]! < n * n ∧ R[R[i]!]! = R[i]! ∧ F R[i]! = F i := by
    intro k
    induction k with
    | zero =>
      intro i hi hd
      rcases h i hi with h1 | ⟨s, _, _, h3⟩
      · rw [h1]; exact ⟨hi, h1, rfl⟩
      · omega
    | succ k ih =>
      intro i hi hd
      rcases h i hi with h1 | ⟨s, hs, h2, h3⟩
      · rw [h1]; exact ⟨hi, h1, rfl⟩
      · obtain ⟨h4, h5⟩ := hT s hs i hi
        have := ih (pmap n s i) h4 (by omega)
        rwa [h2, h5] at this
  exact fun i hi => key _ i hi le_rfl

open Classical in
lemma pairSum_modEq {n : ℕ} {T : List (Array ℕ)} {R d : Array ℕ} (h : redOkF n T R d = true) {Fx : Array ByteArray}
    {P : ℕ → ℕ → Prop} (hF : ∀ j < n, ∀ i < n, bget Fx[j]! i = if P i j then 1 else 0) {F G : ℕ → ℕ → ℕ}
    (hT : ∀ s ∈ T, ∀ i < n, s[i]! < n) (hT' : ∀ s ∈ T, ∀ i < n, ∀ j < n, (P s[i]! s[j]! ↔ P i j) ∧ (P i j → G s[i]! s[j]! = G i j))
    (hG : ∀ i < n, ∀ j < n, P i j → F i j ≡ G i j [MOD 256]) :
    pairSum n Fx R F ≡ ∑ j ∈ range n, ∑ i ∈ range n, (if P i j then G i j else 0) [MOD 256] := by
  have hd : ∀ {i j : ℕ}, i < n → (j * n + i) / n = j ∧ (j * n + i) % n = i := by
    intro i j hi
    have hn : 0 < n := by omega
    rw [mul_comm]
    exact ⟨by rw [Nat.mul_add_div hn, Nat.div_eq_of_lt hi, add_zero], by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hi]⟩
  have hlt : ∀ {i j : ℕ}, i < n → j < n → j * n + i < n * n := by
    intro i j hi hj
    calc j * n + i < j * n + n := by omega
      _ = (j + 1) * n := by ring
      _ ≤ n * n := Nat.mul_le_mul_right n hj
  have key := redOkF_spec (F := fun e => if P (e % n) (e / n) then G (e % n) (e / n) else 0) h (by
    intro s hs e he
    have hn : 0 < n := by rcases Nat.eq_zero_or_pos n with h0 | h0; · subst h0; omega
                          · exact h0
    have h1 : e / n < n := Nat.div_lt_of_lt_mul he
    have h2 : e % n < n := Nat.mod_lt _ hn
    have h3 := hT s hs _ h1
    have h4 := hT s hs _ h2
    refine ⟨hlt h4 h3, ?_⟩
    unfold pmap
    simp only [(hd (j := s[e / n]!) h4).1, (hd (j := s[e / n]!) h4).2]
    obtain ⟨h5, h6⟩ := hT' s hs _ h2 _ h1
    by_cases h7 : P (e % n) (e / n)
    · rw [if_pos (h5.2 h7), if_pos h7, h6 h7]
    · rw [if_neg (mt h5.1 h7), if_neg h7])
  unfold pairSum
  simp only [sumTo_eq]
  refine sum_modEq fun j hj => sum_modEq fun i hi => ?_
  have hj := mem_range.1 hj
  have hi := mem_range.1 hi
  have hn : 0 < n := by omega
  by_cases hp : P i j
  · have e1 : bget Fx[j]! i = 1 := by rw [hF j hj i hi, if_pos hp]
    simp only [e1, beq_self_eq_true, if_true, if_pos hp]
    obtain ⟨k1, k2, k3⟩ := key _ (hlt hi hj)
    simp only [(hd (j := j) hi).1, (hd (j := j) hi).2, if_pos hp] at k3
    generalize R[j * n + i]! = r at k1 k2 k3 ⊢
    have h1 : r / n < n := Nat.div_lt_of_lt_mul k1
    have h2 : r % n < n := Nat.mod_lt _ hn
    have h3 : r / n * n + r % n = r := by rw [mul_comm]; exact Nat.div_add_mod r n
    rw [parr_get _ h1]
    rw [bget_brow _ h2, h3, k2]
    refine (Nat.mod_modEq _ _).trans ?_
    rw [hF _ h1 _ h2, ← k3]
    by_cases hq : P (r % n) (r / n)
    · simp only [if_pos hq, beq_self_eq_true, Bool.and_self, if_true]
      exact hG _ h2 _ h1 hq
    · simp [if_neg hq]; rfl
  · have e1 : bget Fx[j]! i = 0 := by rw [hF j hj i hi, if_neg hp]
    simp [e1, hp]; rfl

end

end Dedekind.Collapse
