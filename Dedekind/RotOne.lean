import Dedekind.RotTwo

/-!
# The program for one 3-cycle computes the sum of `count_rot`
-/

namespace Dedekind.Rot

open Finset Dedekind.Gram Dedekind.Grid Dedekind.Collapse Dedekind.Fold

lemma pw_nil (z : E 6) : pw [] z = z := rfl

lemma SW_nil : SW [] := ⟨fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil, fun _ _ => rfl⟩

section
variable {A : Lt6} {N : ℕ} (h : LOk A N)
include h

open Classical in
/-- sums over pairs with conditions on both halves -/
lemma LOk.pairs2 (α β : ℕ → Prop) (F : E 6 → ℕ) :
    ∑ j ∈ range A.D.size, (if α j then ∑ i ∈ range A.D.size, (if β i then
      (if leB true A.D[i]! A.D[j]! = true then F (Ψ A A.T[j * A.D.size + i]!) else 0) else 0) else 0) =
    ∑ t ∈ range N, if β A.lo[t]! ∧ α A.hi[t]! then F (Ψ A t) else 0 := by
  have e := h.pairs fun i j => if β i ∧ α j then F (Ψ A A.T[j * A.D.size + i]!) else 0
  refine Eq.trans (sum_congr rfl fun j _ => ?_) (e.trans (sum_congr rfl fun t' ht' => ?_))
  · by_cases c : α j
    · rw [if_pos c]
      refine sum_congr rfl fun i _ => ?_
      by_cases c1 : β i <;> by_cases c2 : leB true A.D[i]! A.D[j]! = true <;> simp [c, c1, c2]
    · rw [if_neg c]
      exact (sum_eq_zero fun i _ => by simp [c]).symm
  · rw [h.T_get (mem_range.1 ht')]

lemma leB_refl (x : UInt64) : leB true x x = true := by simp [leB]

/-- an element is known by its halves -/
lemma LOk.byHalves {t : ℕ} (ht : t < N) {m : UInt64} {z : E 6} (hm : IsM m z) (h1 : A.D[A.lo[t]!]! = m &&& 0xffffffff)
    (h2 : A.D[A.hi[t]!]! = m >>> (32 : UInt64)) : Ψ A t = z := by
  obtain ⟨a1, a2, a3⟩ := h.get hm
  have b1 := h.Dlo _ a1
  have b2 := h.Dhi _ a1
  rw [a3, ← h1] at b1
  rw [a3, ← h2] at b2
  rw [← a2]
  exact le_antisymm ((h.le ht a1).2 ⟨by rw [b1]; exact leB_refl h _, by rw [b2]; exact leB_refl h _⟩)
    ((h.le a1 ht).2 ⟨by rw [b1]; exact leB_refl h _, by rw [b2]; exact leB_refl h _⟩)

end

/-! ### The lists of elements below -/

structure WLow (D : Array UInt64) (p : ℕ) (L : Low) : Prop where
  X : L.X = (lst true D p).map (D[·]!)
  S : SOk true L.X L.S
  S' : SOk false L.X L.S'
  R : ∀ a < D.size, L.R[a]! < L.X.size ∧ L.X[L.R[a]!]! = D[a]! &&& D[p]!

lemma wLow {D : Array UInt64} {S S' : Array ℕ} {p : ℕ} {L : Low} (hD : D.size ≤ 8192) (hS : SOk true D S) (hS' : SOk false D S')
    (h : lowOk D S S' p L = true) : WLow D p L := by
  unfold lowOk at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  have hz : L.X.size = (lst true D p).size := by rw [h1]; simp
  have h6 : ∀ a < D.size, leB true D[a]! D[p]! = true → L.R[a]! < (lst true D p).size ∧ (lst true D p)[L.R[a]!]! = a := by
    intro a ha hl
    obtain ⟨⟨a1, a2⟩, a3⟩ := h5 a ha
    refine ⟨hz ▸ a1, ?_⟩
    rcases a3 with a3 | a3
    · rw [hl] at a3; simp at a3
    · exact a3
  refine ⟨h1, ?_, ?_, fun a ha => (h5 a ha).1⟩
  · rw [h1, h2]; exact hS.low hD h4 h6
  · rw [h1, h3]; exact hS'.low hD h4 h6

lemma WLow.sz {D : Array UInt64} {p : ℕ} {L : Low} (h : WLow D p L) : L.X.size = (lst true D p).size := by rw [h.X]; simp

lemma WLow.get {D : Array UInt64} {p : ℕ} {L : Low} (h : WLow D p L) {i : ℕ} (hi : i < L.X.size) :
    L.X[i]! = D[(lst true D p)[i]!]! := by
  have := h.sz ▸ hi
  rw [h.X, get_map _ _ this]

lemma lst_sum' {D : Array UInt64} (c : ℕ) (F : ℕ → ℕ) :
    ∑ t ∈ range (lst true D c).size, F (lst true D c)[t]! = ∑ k ∈ range D.size, if leB true D[k]! D[c]! = true then F k else 0 :=
  filter_sum D.size (fun x => leB true D[x]! D[c]!) F

lemma mskC_get {P Q : Array UInt64} {G : Array ByteArray} {i j : ℕ} (hi : i < P.size) (hj : j < Q.size) :
    bget (mskC P Q G)[j]! i ≡ (if leB true P[i]! Q[j]! = true then bget G[j]! i else 0) [MOD 243] := by
  unfold mskC
  rw [ofFn_get _ hj, bget_crow _ hi]
  exact Nat.mod_modEq _ _

section
variable {A : Lt6} {N : ℕ} (h : LOk A N) {u : ℕ} (hu : u < N) {p q : Low} (hp : WLow A.D A.lo[u]! p) (hq : WLow A.D A.hi[u]! q)
include h hu hp hq

/-- the element at place `(i, j)` -/
lemma LOk.place {i j : ℕ} (hi : i < p.X.size) (hj : j < q.X.size) (hv : leB true p.X[i]! q.X[j]! = true) :
    ∃ t < N, A.T[(lst true A.D A.hi[u]!)[j]! * A.D.size + (lst true A.D A.lo[u]!)[i]!]! = t ∧ A.lo[t]! = (lst true A.D A.lo[u]!)[i]! ∧
      A.hi[t]! = (lst true A.D A.hi[u]!)[j]! ∧ A.D[A.lo[t]!]! = p.X[i]! ∧ A.D[A.hi[t]!]! = q.X[j]! ∧ Ψ A t ≤ Ψ A u := by
  have hi' := hp.sz ▸ hi
  have hj' := hq.sz ▸ hj
  obtain ⟨a1, a2⟩ := mem_lst hi'
  obtain ⟨b1, b2⟩ := mem_lst hj'
  rw [hp.get hi, hq.get hj] at hv
  obtain ⟨t, ht, e1, e2⟩ := h.valid a1 b1 hv
  refine ⟨t, ht, ?_, e1, e2, ?_, ?_, (h.le ht hu).2 ⟨by rw [e1]; exact a2, by rw [e2]; exact b2⟩⟩
  · rw [← e1, ← e2]; exact h.T_get ht
  · rw [e1, hp.get hi]
  · rw [e2, hq.get hj]

open Classical in
/-- one step of the tables: from the values of `F` to its sums over everything below (above) and inside `[0, u]` -/
lemma LOk.rect {b : Bool} {t s : Array ℕ} (ht : SOk b q.X t) (hs : SOk b p.X s) {G : Array ByteArray} {F : E 6 → ℕ}
    (hG : ∀ j < q.X.size, ∀ i < p.X.size, bget G[j]! i ≡ (if leB true p.X[i]! q.X[j]! = true then
      F (Ψ A A.T[(lst true A.D A.hi[u]!)[j]! * A.D.size + (lst true A.D A.lo[u]!)[i]!]!) else 0) [MOD 243])
    {i j : ℕ} (hi : i < p.X.size) (hj : j < q.X.size) (hv : leB true p.X[i]! q.X[j]! = true) :
    bget (zetaC q.X.size p.X.size t s G)[j]! i ≡ ∑ z : E 6,
      (if (if b = true then z ≤ Ψ A A.T[(lst true A.D A.hi[u]!)[j]! * A.D.size + (lst true A.D A.lo[u]!)[i]!]!
        else Ψ A A.T[(lst true A.D A.hi[u]!)[j]! * A.D.size + (lst true A.D A.lo[u]!)[i]!]! ≤ z ∧ z ≤ Ψ A u) then F z else 0) [MOD 243] := by
  refine (zetaC_get ht hs hG hi hj).trans (congrArg (· % 243) ?_)
  obtain ⟨t0, ht0, e0, e1, e2, e3, e4, e5⟩ := h.place hu hp hq hi hj hv
  rw [e0, ← e3, ← e4]
  have key := h.pairs2 (fun j' => leB true A.D[j']! A.D[A.hi[u]!]! = true ∧ leB b A.D[j']! A.D[A.hi[t0]!]! = true)
    (fun i' => leB true A.D[i']! A.D[A.lo[u]!]! = true ∧ leB b A.D[i']! A.D[A.lo[t0]!]! = true) F
  refine Eq.trans ?_ (key.trans ?_)
  · rw [hq.sz, hp.sz]
    have s1 := lst_sum' (D := A.D) A.hi[u]! fun j' => if leB b A.D[j']! A.D[A.hi[t0]!]! = true then
      ∑ i' ∈ range (lst true A.D A.lo[u]!).size, (if leB b A.D[(lst true A.D A.lo[u]!)[i']!]! A.D[A.lo[t0]!]! = true then
        (if leB true A.D[(lst true A.D A.lo[u]!)[i']!]! A.D[j']! = true then
          F (Ψ A A.T[j' * A.D.size + (lst true A.D A.lo[u]!)[i']!]!) else 0) else 0) else 0
    refine Eq.trans (sum_congr rfl fun j' hj' => ?_) (s1.trans (sum_congr rfl fun j' _ => ?_))
    · have hj' := hq.sz.symm ▸ mem_range.1 hj'
      rw [hq.get hj']
      refine if_congr Iff.rfl (sum_congr rfl fun i' hi' => ?_) rfl
      rw [hp.get (hp.sz.symm ▸ mem_range.1 hi')]
    · have s2 := lst_sum' (D := A.D) A.lo[u]! fun i' => if leB b A.D[i']! A.D[A.lo[t0]!]! = true then
        (if leB true A.D[i']! A.D[j']! = true then F (Ψ A A.T[j' * A.D.size + i']!) else 0) else 0
      rw [s2]
      by_cases c1 : leB true A.D[j']! A.D[A.hi[u]!]! = true <;> by_cases c2 : leB b A.D[j']! A.D[A.hi[t0]!]! = true
      · simp only [c1, c2, and_self, if_true]
        refine sum_congr rfl fun i' _ => ?_
        by_cases d1 : leB true A.D[i']! A.D[A.lo[u]!]! = true <;> by_cases d2 : leB b A.D[i']! A.D[A.lo[t0]!]! = true <;> simp [d1, d2]
      all_goals simp [c1, c2]
  · rw [h.sum]
    refine sum_congr rfl fun t' ht' => ?_
    have ht' := mem_range.1 ht'
    have l1 := h.le ht' hu
    have key : ((leB true A.D[A.lo[t']!]! A.D[A.lo[u]!]! = true ∧ leB b A.D[A.lo[t']!]! A.D[A.lo[t0]!]! = true) ∧
        leB true A.D[A.hi[t']!]! A.D[A.hi[u]!]! = true ∧ leB b A.D[A.hi[t']!]! A.D[A.hi[t0]!]! = true) ↔
        if b = true then Ψ A t' ≤ Ψ A t0 else Ψ A t0 ≤ Ψ A t' ∧ Ψ A t' ≤ Ψ A u := by
      cases b
      · have l2 := h.le ht0 ht'
        rw [leB_flip, leB_flip]
        simp only [Bool.false_eq_true, if_false]
        rw [l1, l2]; tauto
      · have l2 := h.le ht' ht0
        simp only [if_true]
        constructor
        · rintro ⟨⟨-, x2⟩, -, x4⟩; exact l2.2 ⟨x2, x4⟩
        · intro x
          have y := l1.1 (x.trans e5)
          have z := l2.1 x
          exact ⟨⟨y.1, z.1⟩, y.2, z.2⟩
    by_cases c : if b = true then Ψ A t' ≤ Ψ A t0 else Ψ A t0 ≤ Ψ A t' ∧ Ψ A t' ≤ Ψ A u
    · rw [if_pos c, if_pos (key.2 c)]
    · rw [if_neg c, if_neg (mt key.1 c)]

open Classical in
/-- **The table of a representative.** -/
lemma LOk.tabO {m : UInt64} {z : E 6} (hm : IsM m z) {i j : ℕ} (hi : i < p.X.size) (hj : j < q.X.size)
    (e1 : p.X[i]! = m &&& 0xffffffff) (e2 : q.X[j]! = m >>> (32 : UInt64)) :
    bget (Fold.tabO p q) (j * p.X.size + i) ≡ Rot.A (pw []) (Ψ A u) z [MOD 243] := by
  have hv : leB true p.X[i]! q.X[j]! = true := by
    obtain ⟨a1, a2, a3⟩ := h.get hm
    have := h.ord _ a1
    rwa [h.Dlo _ a1, h.Dhi _ a1, a3, ← e1, ← e2] at this
  have hd : ∀ {i j : ℕ}, i < p.X.size → (j * p.X.size + i) / p.X.size = j ∧ (j * p.X.size + i) % p.X.size = i := by
    intro i j hi
    have hn : 0 < p.X.size := by omega
    rw [mul_comm]
    exact ⟨by rw [Nat.mul_add_div hn, Nat.div_eq_of_lt hi, add_zero], by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hi]⟩
  have hlt : j * p.X.size + i < q.X.size * p.X.size := by
    calc j * p.X.size + i < j * p.X.size + p.X.size := by omega
      _ = (j + 1) * p.X.size := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hj
  obtain ⟨t0, ht0, e0, c1, c2, c3, c4, c5⟩ := h.place hu hp hq hi hj hv
  have hz : Ψ A t0 = z := h.byHalves ht0 hm (c3.trans e1) (c4.trans e2)
  unfold Fold.tabO
  simp only
  rw [bget_crow _ hlt, (hd hi).1, (hd hi).2]
  refine (Nat.mod_modEq _ _).trans ?_
  let up : E 6 → ℕ := fun e => ∑ e' : E 6, if e ≤ e' ∧ e' ≤ Ψ A u then 1 else 0
  let mid : E 6 → ℕ := fun w => ∑ e : E 6, if e ≤ w then up e else 0
  have h1 := h.rect hu hp hq (b := true) hq.S hp.S (F := mid) (G := mskC p.X q.X (zetaC q.X.size p.X.size q.S p.S
    (mskC p.X q.X (zetaC q.X.size p.X.size q.S' p.S' (Array.ofFn (n := q.X.size) fun j => crow p.X.size fun i =>
      if leB true p.X[i]! q.X[j.1]! then 1 else 0))))) (fun j hj i hi => ?_) hi hj hv
  · refine h1.trans (congrArg (· % 243) ?_)
    rw [e0, hz, A_sum]
    refine sum_congr rfl fun w _ => if_congr (by simp) ?_ rfl
    refine sum_congr rfl fun e _ => if_congr Iff.rfl ?_ rfl
    rw [if_pos (pw_nil e)]
    refine sum_congr rfl fun e' _ => ?_
    by_cases d1 : e ≤ e' <;> by_cases d2 : e' ≤ Ψ A u <;> simp [d1, d2, pw_nil]
  · refine (mskC_get hi hj).trans ?_
    split_ifs with hv
    · refine (h.rect hu hp hq (b := true) hq.S hp.S (F := up) (fun j hj i hi => ?_) hi hj hv).trans (congrArg (· % 243) ?_)
      · refine (mskC_get hi hj).trans ?_
        split_ifs with hv
        · refine (h.rect hu hp hq (b := false) hq.S' hp.S' (F := fun _ => 1) (fun j hj i hi => ?_) hi hj hv).trans (congrArg (· % 243) ?_)
          · rw [ofFn_get _ hj, bget_crow _ hi]
            exact Nat.mod_modEq _ _
          · exact sum_congr rfl fun e' _ => if_congr (by simp) rfl rfl
        · rfl
      · exact sum_congr rfl fun e' _ => if_congr (by simp) rfl rfl
    · rfl

end

/-! ### Loops -/

lemma oneL_eq (P Q : ByteArray) (np : ℕ) (Rl Rh lx hx : Array ℕ) (nq : ℕ) (Ql Qh ag bg gx : Array ℕ) (k t a : ℕ) :
    oneL P Q np Rl Rh lx hx nq Ql Qh ag bg gx k t a = a + ∑ j ∈ range k, bget P (Rh[hx[t + j]!]! * np + Rl[lx[t + j]!]!) *
      bget Q (Qh[bg[gx[t + j]!]!]! * nq + Ql[ag[gx[t + j]!]!]!) := by
  induction k generalizing t a with
  | zero => simp [oneL]
  | succ k ih =>
    rw [oneL, ih, sum_range_succ']
    simp only [add_zero, add_assoc, add_comm 1]
    ring

lemma oneB_eq (d : One) (Tb : Array ByteArray) (k0 : ℕ) (P : ByteArray) (np : ℕ) (Rl Rh lx hx ag bg : Array ℕ) (m k a : ℕ) :
    oneB d Tb k0 P np Rl Rh lx hx ag bg m k a = a + ∑ i ∈ range m, ∑ j ∈ range (d.st[k + i + 1]! - d.st[k + i]!),
      bget P (Rh[hx[d.st[k + i]! + j]!]! * np + Rl[lx[d.st[k + i]! + j]!]!) *
      bget Tb[k + i - k0]! ((d.q (k + i)).R[bg[d.gx[d.st[k + i]! + j]!]!]! * (d.p (k + i)).X.size + (d.p (k + i)).R[ag[d.gx[d.st[k + i]! + j]!]!]!) := by
  induction m generalizing k a with
  | zero => simp [oneB]
  | succ m ih =>
    rw [oneB]
    rw [ih, oneL_eq, sum_range_succ']
    simp only [add_zero, add_assoc, add_comm 1]
    ring

/-- the accepted data -/
structure ODk (N : ℕ) (G : Array Word) (nP : ℕ) (d : One) : Prop where
  L : LOk d.A N
  wd : ∀ i < G.size, WOk 6 G[i]! ∧ Up G[i]!
  bd0 : d.bd[0]! = 0
  bdN : d.bd[nP]! = d.Rk.size
  bd : ∀ i < nP, d.bd[i]! ≤ d.bd[i + 1]!
  st0 : d.st[0]! = 0
  stN : d.st[d.Rk.size]! = N
  st : ∀ k < d.Rk.size, d.st[k]! ≤ d.st[k + 1]!
  rk : ∀ k < d.Rk.size, d.Rk[k]! < N ∧ WLow d.A.D d.A.lo[d.Rk[k]!]! (d.p k) ∧ WLow d.A.D d.A.hi[d.Rk[k]!]! (d.q k)
  gx : ∀ k < d.Rk.size, ∀ i < d.st[k + 1]! - d.st[k]!, d.gx[d.st[k]! + i]! < G.size ∧
    (d.st[k]! + i < N → pw G[d.gx[d.st[k]! + i]!]! (Ψ d.A (d.st[k]! + i)) = Ψ d.A d.Rk[k]!)

lemma oDk {N nP : ℕ} {G : Array Word} {d : One} (h : oneOk N G nP d = true) (hN : Fintype.card (E 6) = N) : ODk N G nP d := by
  unfold oneOk at h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true, List.mem_range, pall_iff, Bool.or_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩ := h
  have L := lok h2 hN
  have hG : ∀ i < G.size, WOk 6 G[i]! ∧ Up G[i]! := fun i hi => by
    have := all_get h1 hi
    rw [Bool.and_eq_true] at this
    exact ⟨wordOk_iff.1 this.1, fun t ht => of_decide_eq_true (List.all_eq_true.1 this.2 t ht)⟩
  have lw : ∀ p < d.A.D.size, d.lw[p]! < d.Lw.size → WLow d.A.D p d.Lw[d.lw[p]!]! := fun p hp hl =>
    wLow L.dsz (sOk h3) (sOk h4) ((h12 p hp).resolve_left (by simpa using hl))
  refine ⟨L, hG, h5, h6, h7, h8, h9, fun k hk => (h10 k hk).1.1.2, fun k hk => ?_, fun k hk i hi => ?_⟩
  · obtain ⟨⟨⟨a1, a2⟩, a3⟩, a4⟩ := h10 k hk
    exact ⟨a1, lw _ (L.lo _ a1) a3, lw _ (L.hi _ a1) a4⟩
  · obtain ⟨a1, a2⟩ := h11 k hk i hi
    refine ⟨a1, fun ht => ?_⟩
    obtain ⟨g1, g2⟩ := hG _ a1
    rw [← a2]; exact (L.get ((L.isM _ ht).perm g1 g2)).2.1.symm

/-- a term of the double sum -/
noncomputable def FF (u x : E 6) : ℕ := Rot.A (pw []) u (u ⊓ neg x) * Rot.A (pw []) x (x ⊓ neg u)

lemma hh_FF (u : E 6) : hh (pw []) neg u = ∑ x, FF u x := by
  unfold hh FF
  refine sum_congr rfl fun x _ => ?_
  have e1 : (pw []).symm (neg x) = neg x := rfl
  rw [e1, pw_nil, inf_idem, sup_idem]

section
variable {N nP : ℕ} {G : Array Word} {d : One} (O : ODk N G nP d)
include O

lemma ODk.stlt {k i : ℕ} (hk : k < d.Rk.size) (hi : i < d.st[k + 1]! - d.st[k]!) : d.st[k]! + i < N := by
  have h1 : ∀ m ≤ d.Rk.size, ∀ j < m, d.st[j + 1]! ≤ d.st[m]! := by
    intro m
    induction m with
    | zero => intro _ j hj; omega
    | succ m ih =>
      intro hm j hj
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | h
      · exact (ih (by omega) j h).trans (O.st m (by omega))
      · rw [h]
  have := h1 _ le_rfl k hk
  rw [O.stN] at this
  omega

/-- one lookup in the table of a representative -/
lemma ODk.look {r : ℕ} (hr : r < d.Rk.size) {m : UInt64} {z : E 6} (hm : IsM m z) :
    bget (tabO (d.p r) (d.q r)) ((d.q r).R[hiP d.A m]! * (d.p r).X.size + (d.p r).R[loP d.A m]!) ≡
      Rot.A (pw []) (Ψ d.A d.Rk[r]!) (Ψ d.A d.Rk[r]! ⊓ z) [MOD 243] := by
  obtain ⟨a1, hp, hq⟩ := O.rk r hr
  obtain ⟨b1, b2, b3, b4⟩ := O.L.halves hm
  obtain ⟨c1, c2⟩ := hp.R _ b1
  obtain ⟨d1, d2⟩ := hq.R _ b2
  have mu := O.L.isM _ a1
  refine O.L.tabO a1 hp hq (mu.inf hm) c1 d1 ?_ ?_
  · rw [c2, b3, O.L.Dlo _ a1]
    refine mask_ext fun x hx => ?_
    simp only [pt_and _ _ hx]
    cases pt m x <;> cases pt (d.A.msk d.Rk[r]!) x <;> cases pt 0xffffffff x <;> rfl
  · rw [d2, b4, O.L.Dhi _ a1]
    refine mask_ext fun x hx => ?_
    have h32 : (32 : UInt64) = (32 : ℕ).toUInt64 := rfl
    rw [h32, pt_and _ _ hx, pt_shr _ (by norm_num) hx, pt_shr _ (by norm_num) hx, pt_shr _ (by norm_num) hx]
    by_cases h5 : x + 32 < 64
    · rw [pt_and _ _ h5]; simp [h5, Bool.and_comm]
    · simp [h5]

/-- the part of the inner sum over the classes from `k0` to `k0 + m` -/
lemma ODk.val {r k0 m : ℕ} (hr : r < d.Rk.size) (hm : k0 + m ≤ d.Rk.size) {Tb : Array ByteArray} {lx hx : Array ℕ}
    (hT : ∀ i < m, Tb[i]! = tabO (d.p (k0 + i)) (d.q (k0 + i)))
    (hl : ∀ t < N, lx[t]! = loP d.A (dualM (d.A.msk t))) (hh' : ∀ t < N, hx[t]! = hiP d.A (dualM (d.A.msk t))) :
    oneV d G Tb lx hx k0 m r ≡ ∑ i ∈ range m, ∑ j ∈ range (d.st[k0 + i + 1]! - d.st[k0 + i]!),
      FF (Ψ d.A d.Rk[r]!) (Ψ d.A (d.st[k0 + i]! + j)) [MOD 243] := by
  have mu := (O.L.isM _ (O.rk r hr).1).dual
  unfold oneV
  simp only
  rw [oneB_eq, zero_add]
  refine sum_modEq fun i hi => sum_modEq fun j hj => ?_
  have hi := mem_range.1 hi
  have hj := mem_range.1 hj
  have hk : k0 + i < d.Rk.size := by omega
  have ht := O.stlt hk hj
  obtain ⟨g1, g2⟩ := O.gx _ hk j hj
  have g2 := g2 ht
  obtain ⟨w1, w2⟩ := O.wd _ g1
  generalize d.st[k0 + i]! + j = t at ht g1 g2 w1 w2
  rw [hl t ht, hh' t ht, get_map _ _ g1, get_map _ _ g1, Nat.add_sub_cancel_left, hT i hi]
  unfold FF
  refine (O.look hr (O.L.isM _ ht).dual).mul ((O.look hk (mu.perm w1 w2)).trans ?_)
  rw [← g2, ← map_inf, A_iso _ (fun x => by simp [pw_nil])]

/-- the whole sum, over representatives and parts -/
lemma ODk.total : ∑ u : E 6, hh (pw []) neg u = ∑ i ∈ range nP, ∑ r ∈ range d.Rk.size, (d.st[r + 1]! - d.st[r]!) *
    ∑ k ∈ range (d.bd[i + 1]! - d.bd[i]!), ∑ j ∈ range (d.st[d.bd[i]! + k + 1]! - d.st[d.bd[i]! + k]!),
      FF (Ψ d.A d.Rk[r]!) (Ψ d.A (d.st[d.bd[i]! + k]! + j)) := by
  rw [sum_comm]
  have e1 := sum_blocks (st := fun k => d.st[k]!) (fun t => hh (pw []) neg (Ψ d.A t)) O.st0 d.Rk.size O.st
  simp only [O.stN] at e1
  rw [O.L.sum, ← e1]
  refine sum_congr rfl fun r hr => ?_
  have hr := mem_range.1 hr
  rw [← mul_sum]
  have e2 := sum_blocks (st := fun i => d.bd[i]!) (fun k => ∑ j ∈ range (d.st[k + 1]! - d.st[k]!),
    FF (Ψ d.A d.Rk[r]!) (Ψ d.A (d.st[k]! + j))) O.bd0 nP O.bd
  simp only [O.bdN] at e2
  have e3 := sum_blocks (st := fun k => d.st[k]!) (fun t => FF (Ψ d.A d.Rk[r]!) (Ψ d.A t)) O.st0 d.Rk.size O.st
  simp only [O.stN] at e3
  rw [e2, e3, ← O.L.sum fun x => FF (Ψ d.A d.Rk[r]!) x, ← hh_FF]
  rw [sum_congr rfl fun j hj => ?_, sum_const, card_range, smul_eq_mul]
  have hj := mem_range.1 hj
  obtain ⟨g1, g2⟩ := O.gx r hr j hj
  rw [← g2 (O.stlt hr hj), hh_iso]
  · exact fun _ => rfl
  · exact fun _ => rfl

end

/-- **One 3-cycle: the number of maps modulo 243 from its parts.** -/
theorem card_rotOne {G : Array Word} {N nP : ℕ} {v : ℕ → ℕ} (hP : 0 < nP) (h : ∀ i < nP, rotOne G N nP i = some (v i))
    (hN : Fintype.card (E 6) = N) :
    Nat.card {g : (Fin 4 → Bool) →o E 6 // Eqv (pw []) g} ≡ ∑ i ∈ range nP, v i [MOD 243] := by
  unfold rotOne at h
  simp only at h
  generalize mkOne G nP = d at h
  have hok : oneOk N G nP d = true := by
    have := h 0 hP
    split_ifs at this with hl
    exact hl
  have O := oDk hok hN
  rw [count_rot (pw []) SW_nil.three (δ := neg) neg_neg' (fun _ _ h => neg_le h) (fun _ => rfl)]
  show ∑ u : E 6, hh (pw []) neg u ≡ _ [MOD 243]
  rw [O.total]
  refine sum_modEq fun i hi => ?_
  have hi := mem_range.1 hi
  have hv := h i hi
  rw [if_pos hok] at hv
  rw [← Option.some.inj hv]
  refine Nat.ModEq.trans (Nat.ModEq.symm ?_) (Nat.mod_modEq _ _).symm
  rw [psum_eq]
  refine sum_modEq fun r hr => ?_
  have hr := mem_range.1 hr
  refine Nat.ModEq.mul_left _ ((Nat.mod_modEq _ _).trans ?_)
  have hb : d.bd[i + 1]! ≤ d.Rk.size := by
    have h1 : ∀ m ≤ nP, ∀ j < m, d.bd[j + 1]! ≤ d.bd[m]! := by
      intro m
      induction m with
      | zero => intro _ j hj; omega
      | succ m ih =>
        intro hm j hj
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | h
        · exact (ih (by omega) j h).trans (O.bd m (by omega))
        · rw [h]
    have := h1 _ le_rfl i hi
    rwa [O.bdN] at this
  have := O.bd i hi
  exact O.val hr (by omega) (fun k hk => parr_get _ hk) (fun t ht => ofFn_get _ ht) (fun t ht => ofFn_get _ ht)

end Dedekind.Rot
