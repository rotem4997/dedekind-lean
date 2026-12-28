import Dedekind.RotLat

/-!
# Sums over everything below, modulo 243

The program adds entries of a row to each other, in a fixed order.  This is linear in the row, so it is enough to know what it does
to the unit vectors, and that is checked by computation (`stOkC`).
-/

namespace Dedekind.Rot

open Finset Dedekind.Gram Dedekind.Grid Dedekind.Collapse Dedekind.Fold

/-! ### Rows of bytes -/

lemma bget_push (v : ByteArray) (b : UInt8) (x : ℕ) : bget (v.push b) x = if x = v.size then b.toNat else bget v x := by
  obtain ⟨a⟩ := v
  show ((a.push b)[x]! : UInt8).toNat = if x = a.size then b.toNat else (a[x]! : UInt8).toNat
  split_ifs with h
  · subst h; simp
  · by_cases hx : x < a.size
    · rw [getElem!_pos (a.push b) x (by simp; omega), getElem!_pos a x hx, Array.getElem_push_lt]
    · rw [getElem!_neg (a.push b) x (by simp; omega), getElem!_neg a x hx]

lemma bget_setC {v : ByteArray} {i x : ℕ} (hi : i < v.size) (b : UInt8) :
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

lemma size_setC {v : ByteArray} {i : ℕ} (b : UInt8) : (v.set! i b).size = v.size := by
  obtain ⟨a⟩ := v
  show (a.set! i b).size = a.size
  simp

lemma byte243 (x : ℕ) : ((x % 243).toUInt8).toNat = x % 243 := by
  show (UInt8.ofNat (x % 243)).toNat = _
  rw [UInt8.toNat_ofNat']; omega

lemma crowGo_get (f : ℕ → ℕ) : ∀ (k i : ℕ) (a : ByteArray), a.size = i → (crowGo f k i a).size = i + k ∧
    ∀ x < i + k, bget (crowGo f k i a) x = if x < i then bget a x else f x % 243
  | 0, i, a, h => ⟨h, fun x hx => by rw [if_pos (by simpa using hx)]; rfl⟩
  | k + 1, i, a, h => by
    have hs : (a.push (f i % 243).toUInt8).size = i + 1 := by
      obtain ⟨a⟩ := a
      show (a.push _).size = _
      rw [Array.size_push]; exact congrArg (· + 1) h
    obtain ⟨h1, h2⟩ := crowGo_get f k (i + 1) _ hs
    refine ⟨by rw [crowGo, h1]; omega, fun x hx => ?_⟩
    rw [crowGo, h2 x (by omega), bget_push, h, byte243]
    by_cases h3 : x = i
    · subst h3; simp
    · by_cases h4 : x < i
      · simp [h3, h4, Nat.lt_succ_of_lt h4]
      · rw [if_neg (by omega), if_neg h4]

lemma size_crow {n : ℕ} (f : ℕ → ℕ) : (crow n f).size = n := by
  have := (crowGo_get f n 0 (ByteArray.emptyWithCapacity n) rfl).1
  rw [zero_add] at this; exact this

lemma bget_crow {n : ℕ} (f : ℕ → ℕ) {x : ℕ} (h : x < n) : bget (crow n f) x = f x % 243 := by
  have := (crowGo_get f n 0 (ByteArray.emptyWithCapacity n) rfl).2 x (by omega)
  rw [if_neg (Nat.not_lt_zero x)] at this; exact this

lemma add243_modEq : ∀ a b : UInt8, (add243 a b).toNat ≡ a.toNat + b.toNat [MOD 243] := by
  have h : ∀ x < 256, ∀ y < 256, (add243 (UInt8.ofNat x) (UInt8.ofNat y)).toNat % 243 = (x + y) % 243 := by decide +kernel
  intro a b
  have := h a.toNat a.toNat_lt b.toNat b.toNat_lt
  rw [UInt8.ofNat_toNat, UInt8.ofNat_toNat] at this
  exact this

/-! ### Steps -/

/-- one step -/
def stL (e : ℕ) : (ℕ → ℕ) →ₗ[ℕ] (ℕ → ℕ) where
  toFun v := fun x => v x + if x = packA e then v (packB e) else 0
  map_add' v w := by funext x; simp only [Pi.add_apply]; split_ifs <;> ring
  map_smul' c v := by funext x; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring

/-- all steps, the first one first -/
def runL : List ℕ → (ℕ → ℕ) →ₗ[ℕ] (ℕ → ℕ)
  | [] => LinearMap.id
  | e :: l => (runL l).comp (stL e)

lemma runL_congr {n : ℕ} : ∀ (l : List ℕ), (∀ e ∈ l, packA e < n ∧ packB e < n) → ∀ {v v' : ℕ → ℕ},
    (∀ x < n, v x ≡ v' x [MOD 243]) → ∀ x < n, runL l v x ≡ runL l v' x [MOD 243]
  | [], _, _, _, h => h
  | e :: l, hl, v, v', h => by
    refine runL_congr l (fun e' he' => hl e' (List.mem_cons_of_mem _ he')) fun x hx => ?_
    show v x + (if x = packA e then v (packB e) else 0) ≡ v' x + (if x = packA e then v' (packB e) else 0) [MOD 243]
    refine (h x hx).add ?_
    split_ifs
    · exact h _ (hl e (by simp)).2
    · rfl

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

lemma runC_spec (s : Array ℕ) {n : ℕ} (hs : ∀ e ∈ s.toList, packA e < n ∧ packB e < n) : ∀ (k i : ℕ), i + k = s.size →
    ∀ v : ByteArray, v.size = n → ∀ x < n, bget (runC s k i v) x ≡ runL (s.toList.drop i) (bget v) x [MOD 243]
  | 0, i, h, v, _, x, _ => by
    rw [List.drop_eq_nil_of_le (by simp; omega)]; rfl
  | k + 1, i, h, v, hv, x, hx => by
    have hi : i < s.toList.length := by simp; omega
    have e1 : s[i]! = s.toList[i] := by rw [getElem!_pos s i (by omega)]; simp
    obtain ⟨h1, h2⟩ := hs _ (List.getElem_mem hi)
    rw [List.drop_eq_getElem_cons hi, runC]
    simp only [e1]
    generalize s.toList[i] = e at h1 h2
    refine (runC_spec s hs k (i + 1) (by omega) _ ((size_setC _).trans hv) x hx).trans ?_
    refine runL_congr _ (fun e' he' => hs e' (List.mem_of_mem_drop he')) (fun y hy => ?_) x hx
    rw [bget_setC (hv ▸ h1)]
    show _ ≡ bget v y + (if y = packA e then bget v (packB e) else 0) [MOD 243]
    split_ifs with h3
    · subst h3; exact add243_modEq _ _
    · rfl

/-- the steps `s` send each unit vector to the elements above it, in the list `X` of masks -/
structure SOk (b : Bool) (X : Array UInt64) (s : Array ℕ) : Prop where
  lt : ∀ e ∈ s.toList, packA e < X.size ∧ packB e < X.size
  up : ∀ e ∈ s.toList, leB b X[packB e]! X[packA e]! = true
  un : ∀ k < X.size, ∀ x < X.size, runL s.toList (Pi.single k 1) x ≡ (if leB b X[k]! X[x]! = true then 1 else 0) [MOD 243]

section
variable {b : Bool} {X : Array UInt64}

lemma sOk {s : Array ℕ} (h : stOkC b X s = true) : SOk b X s := by
  simp only [stOkC, Bool.and_eq_true, pall_iff] at h
  obtain ⟨h1, h2⟩ := h
  have h1' : ∀ e ∈ s.toList, (packA e < X.size ∧ packB e < X.size) ∧ leB b X[packB e]! X[packA e]! = true := by
    intro e he
    have := (Array.all_eq_true_iff_forall_mem.1 h1) e (by simpa using he)
    simpa using this
  refine ⟨fun e he => (h1' e he).1, fun e he => (h1' e he).2, fun k hk x hx => ?_⟩
  have h3 := h2 k hk
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at h3
  rw [← h3 x hx]
  refine ((runC_spec s (fun e he => (h1' e he).1) s.size 0 (by omega) _ (size_crow _) x hx).trans ?_).symm
  rw [List.drop_zero]
  refine runL_congr _ (fun e he => (h1' e he).1) (fun y hy => ?_) x hx
  rw [bget_crow _ hy, Pi.single_apply]
  by_cases h : y = k <;> simp [h] <;> rfl

lemma SOk.row {s : Array ℕ} (h : SOk b X s) {v : ByteArray} {g : ℕ → ℕ} (hv : v.size = X.size)
    (hG : ∀ k < X.size, bget v k ≡ g k [MOD 243]) {c : ℕ} (hc : c < X.size) : bget (runC s s.size 0 v) c ≡
      ∑ k ∈ range X.size, (if leB b X[k]! X[c]! = true then g k else 0) [MOD 243] := by
  refine (runC_spec s h.lt s.size 0 (by omega) _ hv c hc).trans ?_
  rw [List.drop_zero]
  refine (runL_congr (v' := fun k => if k < X.size then g k else 0) _ h.lt (fun k hk => ?_) c hc).trans ?_
  · simp only [hk, if_true]; exact hG k hk
  rw [runL_sum _ (n := X.size) (fun k hk => by simp [hk])]
  refine sum_modEq fun k hk => ?_
  have hk := mem_range.1 hk
  refine ((h.un k hk c hc).mul_left _).trans ?_
  by_cases a : leB b X[k]! X[c]! = true <;> simp [a, hk] <;> rfl

lemma trC_get {r n : ℕ} {G : Array ByteArray} {j c : ℕ} (hj : j < r) (hc : c < n) :
    bget (trC r n G)[j]! c ≡ bget G[c]! j [MOD 243] := by
  unfold trC
  rw [ofFn_get _ hj, bget_crow _ hc]
  exact Nat.mod_modEq _ _

variable {Q : Array UInt64}

lemma rowC_get {s : Array ℕ} (h : SOk b X s) {r : ℕ} {G : Array ByteArray} {g : ℕ → ℕ} {j c : ℕ} (hj : j < r) (hc : c < X.size)
    (hG : ∀ k < X.size, bget G[j]! k ≡ g k [MOD 243]) :
    bget (rowC r X.size s G)[j]! c ≡ ∑ k ∈ range X.size, (if leB b X[k]! X[c]! = true then g k else 0) [MOD 243] := by
  unfold rowC
  rw [ofFn_get _ hj]
  exact h.row (size_crow _) (fun k hk => by rw [bget_crow _ hk]; exact (Nat.mod_modEq _ _).trans (hG k hk)) hc

/-- **The table of sums over everything below, in both places.** -/
lemma zetaC_get {t s : Array ℕ} (ht : SOk b Q t) (hs : SOk b X s) {G : Array ByteArray} {g : ℕ → ℕ → ℕ}
    (hG : ∀ j < Q.size, ∀ i < X.size, bget G[j]! i ≡ g i j [MOD 243])
    {i j : ℕ} (hi : i < X.size) (hj : j < Q.size) : bget (zetaC Q.size X.size t s G)[j]! i ≡
      ∑ j' ∈ range Q.size, (if leB b Q[j']! Q[j]! = true then
        ∑ i' ∈ range X.size, (if leB b X[i']! X[i]! = true then g i' j' else 0) else 0) [MOD 243] := by
  unfold zetaC
  refine (trC_get hj hi).trans ?_
  exact rowC_get ht hi hj fun k hk => (trC_get hi hk).trans (rowC_get hs hk hi fun k' hk' => hG k hk k' hk')

end

/-! ### Steps between the elements below `p` -/

lemma stAB (a b : ℕ) (hb : b < 8192) : packA (a * 8192 + b) = a ∧ packB (a * 8192 + b) = b := by
  constructor
  · show (a * 8192 + b) >>> 13 = a
    rw [Nat.shiftRight_eq_div_pow]; omega
  · show (a * 8192 + b) &&& (2 ^ 13 - 1) = b
    rw [Nat.and_two_pow_sub_one_eq_mod]; omega

section
variable {D : Array UInt64} {l rk : Array ℕ} {U : ℕ → Prop}

/-- renumbered steps, compared with all steps -/
lemma runL_low {q : ℕ → Bool} (hq : ∀ e, q e = true ↔ U (packA e) ∧ U (packB e)) (hr : ∀ a, U a → rk[a]! < l.size ∧ l[rk[a]!]! = a)
    (hl : ∀ i < l.size, U l[i]! ∧ rk[l[i]!]! = i) (hs : l.size ≤ 8192) :
    ∀ (s : List ℕ), (∀ e ∈ s, (U (packA e) → U (packB e)) ∨ (U (packB e) → U (packA e))) → ∀ (v V : ℕ → ℕ),
    (∀ i < l.size, v i = V l[i]!) → (∀ e ∈ s, ¬ (U (packA e) → U (packB e)) → ∀ x, ¬ U x → V x = 0) →
    (∀ e ∈ s, ¬ (U (packA e) → U (packB e)) → ∀ e ∈ s, U (packB e) → U (packA e)) →
    ∀ i < l.size, runL ((s.filter q).map fun e => rk[packA e]! * 8192 + rk[packB e]!) v i = runL s V l[i]!
  | [], _, v, V, h, _, _, i, hi => h i hi
  | e :: s, he, v, V, h, h0, h1, i, hi => by
    have he' : ∀ e ∈ s, (U (packA e) → U (packB e)) ∨ (U (packB e) → U (packA e)) := fun e' h' => he e' (List.mem_cons_of_mem _ h')
    have h1' : ∀ e ∈ s, ¬ (U (packA e) → U (packB e)) → ∀ e ∈ s, U (packB e) → U (packA e) := fun e' h' a e'' h'' =>
      h1 e' (List.mem_cons_of_mem _ h') a e'' (List.mem_cons_of_mem _ h'')
    -- the invariant "zero outside" is kept when it is needed
    have h0' : ∀ e' ∈ s, ¬ (U (packA e') → U (packB e')) → ∀ x, ¬ U x → stL e V x = 0 := by
      intro e' h' a x hx
      have hz := h0 e' (List.mem_cons_of_mem _ h') a
      show V x + (if x = packA e then V (packB e) else 0) = 0
      rw [hz x hx]
      split_ifs with h3
      · subst h3
        rw [hz _ fun h4 => hx (h1 e' (List.mem_cons_of_mem _ h') a e (by simp) h4)]
      · rfl
    by_cases hc : q e = true
    · obtain ⟨u1, u2⟩ := (hq e).1 hc
      rw [List.filter_cons_of_pos hc, List.map_cons]
      show runL _ (stL _ v) i = runL s (stL e V) l[i]!
      refine runL_low hq hr hl hs s he' _ _ (fun j hj => ?_) h0' h1' i hi
      obtain ⟨a1, a2⟩ := hr _ u1
      obtain ⟨b1, b2⟩ := hr _ u2
      obtain ⟨c1, c2⟩ := stAB rk[packA e]! rk[packB e]! (by omega)
      show v j + (if j = packA _ then v (packB _) else 0) = V l[j]! + (if l[j]! = packA e then V (packB e) else 0)
      rw [c1, c2, h j hj, h _ b1, b2]
      congr 1
      refine if_congr ⟨fun h5 => by rw [h5, a2], fun h5 => ?_⟩ rfl rfl
      rw [← h5, (hl j hj).2]
    · rw [List.filter_cons_of_neg hc]
      show runL _ v i = runL s (stL e V) l[i]!
      refine runL_low hq hr hl hs s he' _ _ (fun j hj => ?_) h0' h1' i hi
      show v j = V l[j]! + (if l[j]! = packA e then V (packB e) else 0)
      rw [h j hj]
      split_ifs with h5
      · have u1 : U (packA e) := h5 ▸ (hl j hj).1
        have u2 : ¬ U (packB e) := fun u2 => hc ((hq e).2 ⟨u1, u2⟩)
        rw [h0 e (by simp) (fun h6 => u2 (h6 u1)) _ u2]; rfl
      · rfl

end

lemma rot_leB_trans {b : Bool} {x y z : UInt64} (h1 : leB b x y = true) (h2 : leB b y z = true) : leB b x z = true := by
  cases b
  · simp only [leB, Bool.false_eq_true, if_false, beq_iff_eq] at *
    rw [← h2, ← h1]
    refine mask_ext fun p hp => ?_
    simp only [pt_and _ _ hp]
    cases pt x p <;> cases pt y p <;> cases pt z p <;> rfl
  · simp only [leB, if_true, beq_iff_eq] at *
    rw [← h1, ← h2]
    refine mask_ext fun p hp => ?_
    simp only [pt_and _ _ hp]
    cases pt x p <;> cases pt y p <;> cases pt z p <;> rfl

lemma leB_flip (x y : UInt64) : leB false x y = leB true y x := by
  simp only [leB, Bool.false_eq_true, if_false, if_true]
  rw [UInt64.and_comm]

lemma mem_lst {D : Array UInt64} {p i : ℕ} (hi : i < (lst true D p).size) :
    (lst true D p)[i]! < D.size ∧ leB true D[(lst true D p)[i]!]! D[p]! = true := by
  have h : (lst true D p)[i]! ∈ (lst true D p).toList := by
    rw [getElem!_pos _ i hi]; exact Array.getElem_mem_toList _
  generalize (lst true D p)[i]! = y at h
  unfold lst at h
  simpa using h

lemma get_map {α β : Type} [Inhabited α] [Inhabited β] (f : α → β) (a : Array α) {i : ℕ} (hi : i < a.size) : (a.map f)[i]! = f a[i]! := by
  rw [getElem!_pos _ i (by simpa using hi), getElem!_pos a i hi, Array.getElem_map]

/-- the steps below `p` are right if all steps are -/
lemma SOk.low {b : Bool} {D : Array UInt64} {S : Array ℕ} (h : SOk b D S) {p : ℕ} {rk : Array ℕ} (hD : D.size ≤ 8192)
    (h1 : ∀ i < (lst true D p).size, rk[(lst true D p)[i]!]! = i)
    (h2 : ∀ a < D.size, leB true D[a]! D[p]! = true → rk[a]! < (lst true D p).size ∧ (lst true D p)[rk[a]!]! = a) :
    SOk b ((lst true D p).map (D[·]!)) (lowSt D p rk S) := by
  set l := lst true D p with hl
  let U : ℕ → Prop := fun a => a < D.size ∧ leB true D[a]! D[p]! = true
  let q : ℕ → Bool := fun e => leB true D[packA e]! D[p]! && leB true D[packB e]! D[p]! && decide (packA e < D.size) && decide (packB e < D.size)
  have hq : ∀ e, q e = true ↔ U (packA e) ∧ U (packB e) := by
    intro e; simp only [q, U, Bool.and_eq_true, decide_eq_true_eq]; tauto
  have hsz : l.size ≤ 8192 := by
    refine le_trans ?_ hD
    rw [hl]; unfold lst
    simpa using List.length_filter_le _ (List.range D.size)
  have hS : (lowSt D p rk S).toList = (S.toList.filter q).map fun e => rk[packA e]! * 8192 + rk[packB e]! := by
    unfold lowSt
    simp only [Array.toList_map, Array.toList_filter]
    congr 1
    refine List.filter_congr fun e he => ?_
    obtain ⟨a1, a2⟩ := h.lt e he
    simp [q, a1, a2]
  have hz : (l.map (D[·]!)).size = l.size := by simp
  have hr : ∀ a, U a → rk[a]! < l.size ∧ l[rk[a]!]! = a := fun a ha => h2 a ha.1 ha.2
  have hl' : ∀ i < l.size, U l[i]! ∧ rk[l[i]!]! = i := fun i hi => ⟨mem_lst hi, h1 i hi⟩
  have hX : ∀ a, U a → (l.map (D[·]!))[rk[a]!]! = D[a]! := fun a ha => by rw [get_map _ _ (hr a ha).1, (hr a ha).2]
  have hmem : ∀ e' ∈ (lowSt D p rk S).toList, ∃ e ∈ S.toList, U (packA e) ∧ U (packB e) ∧ packA e' = rk[packA e]! ∧ packB e' = rk[packB e]! := by
    intro e' he'
    rw [hS] at he'
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 he'
    obtain ⟨he, hqe⟩ := List.mem_filter.1 he
    obtain ⟨u1, u2⟩ := (hq e).1 hqe
    obtain ⟨c1, c2⟩ := stAB rk[packA e]! rk[packB e]! (lt_of_lt_of_le (hr _ u2).1 hsz)
    exact ⟨e, he, u1, u2, c1, c2⟩
  refine ⟨fun e' he' => ?_, fun e' he' => ?_, fun k hk x hx => ?_⟩
  · obtain ⟨e, -, u1, u2, c1, c2⟩ := hmem e' he'
    rw [c1, c2, hz]; exact ⟨(hr _ u1).1, (hr _ u2).1⟩
  · obtain ⟨e, he, u1, u2, c1, c2⟩ := hmem e' he'
    rw [c1, c2, hX _ u1, hX _ u2]; exact h.up e he
  · rw [hz] at hk hx
    have hdir : (∀ e ∈ S.toList, U (packA e) → U (packB e)) ∨ (∀ e ∈ S.toList, U (packB e) → U (packA e)) := by
      cases b
      · exact Or.inr fun e he u => ⟨(h.lt e he).1, rot_leB_trans (by rw [← leB_flip]; exact h.up e he) u.2⟩
      · exact Or.inl fun e he u => ⟨(h.lt e he).2, rot_leB_trans (h.up e he) u.2⟩
    obtain ⟨uk, -⟩ := hl' k hk
    have key := runL_low (U := U) hq hr hl' hsz S.toList (fun e he => hdir.imp (fun a => a e he) fun a => a e he)
      (Pi.single k 1) (Pi.single l[k]! 1) (fun i hi => ?_) (fun e he a y hy => ?_) (fun e he a => ?_) x hx
    · rw [hS, key, get_map _ _ hk, get_map _ _ hx]
      exact h.un _ uk.1 _ (hl' x hx).1.1
    · rw [Pi.single_apply, Pi.single_apply]
      refine if_congr ⟨fun e => by rw [e], fun e => ?_⟩ rfl rfl
      rw [← (hl' i hi).2, e, (hl' k hk).2]
    · rw [Pi.single_apply, if_neg]; rintro rfl; exact hy uk
    · exact hdir.resolve_left fun h' => a (h' e he)

end Dedekind.Rot
