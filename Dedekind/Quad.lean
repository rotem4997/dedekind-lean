import Dedekind.PairS
import Dedekind.Klein
import DedekindPair.Quad

/-!
# Two swaps and duality: a sum over pairs of functions of six variables
-/

namespace Dedekind.Collapse

open Finset Dedekind.Gram Dedekind.Grid Dedekind.Fold

/-! ### The identity -/

section
variable {L : Type*} [Lattice L]

/-- negation of the four variables acts as `τ` on the values -/
def TwN (τ : L → L) (g : (Fin 4 → Bool) →o L) : Prop := ∀ p q r s, g (vt (!p) (!q) (!r) (!s)) = τ (g (vt p q r s))

def TwNV (τ : L → L) (v : V9 L) : Prop :=
  v.b = τ v.a ∧ τ v.c = v.c ∧ v.t.1 = τ v.p.1 ∧ v.s.1 = τ v.q.1 ∧ v.y.1 = τ v.x.1

lemma twN_iff {τ : L → L} (hτ : ∀ x, τ (τ x) = x) (g : {g : (Fin 4 → Bool) →o L // Inv4 g}) :
    TwN τ g.1 ↔ TwNV τ (gridEquiv g) := by
  constructor
  · intro h
    exact ⟨h true true false false, (h true false true false).symm.trans
        ((g.2.1 false true false true).trans (g.2.2 true false false true)),
      (g.2.1 true false true true).trans (h true false false false), (g.2.2 true true true false).trans (h false false true false),
      h false false false false⟩
  · intro h
    obtain ⟨v, rfl⟩ := gridEquiv.symm.surjective g
    rw [Equiv.apply_symm_apply] at h
    obtain ⟨h1, h2, h3, h4, h5⟩ := h
    intro p q r s
    show v.val (!p) (!q) (!r) (!s) = τ (v.val p q r s)
    cases p <;> cases q <;> cases r <;> cases s <;> simp only [V9.val, Bool.not_true, Bool.not_false, h1, h2, h3, h4, h5, hτ]

/-- the free data -/
def twNSig (τ : L → L) (hτ : ∀ x, τ (τ x) = x) (ha : ∀ x y, x ≤ y → τ y ≤ τ x) :
    {v : V9 L // TwNV τ v} ≃ Σ p : L, Σ q : L,
      ({a : L // p ≤ a ∧ a ≤ τ q} × {x : L // x ≤ p ⊓ q}) × {c : L // p ⊔ q ≤ c ∧ τ c = c} where
  toFun v := ⟨v.1.p, v.1.q, (⟨v.1.a, (le_inf_iff.1 v.1.p.2).1, by
      have h := ha _ _ ((le_inf_iff.1 v.1.q.2).1)
      exact ((congrArg τ v.2.1).trans (hτ _)).ge.trans h⟩, ⟨v.1.x, v.1.x.2⟩),
    ⟨v.1.c, sup_le (le_inf_iff.1 v.1.p.2).2 (le_inf_iff.1 v.1.q.2).2, v.2.2.1⟩⟩
  invFun z := match z with
    | ⟨p, q, (a, x), c⟩ => ⟨{
        a := a.1, b := τ a.1, c := c.1
        p := ⟨p, le_inf a.2.1 (le_sup_left.trans c.2.1)⟩
        q := ⟨q, le_inf (by have := ha _ _ a.2.2; rwa [hτ] at this) (le_sup_right.trans c.2.1)⟩
        x := ⟨x.1, x.2⟩
        s := ⟨τ q, sup_le a.2.2 (by have := ha _ _ (le_sup_right.trans c.2.1); rwa [c.2.2] at this)⟩
        t := ⟨τ p, sup_le (ha _ _ a.2.1) (by have := ha _ _ (le_sup_left.trans c.2.1); rwa [c.2.2] at this)⟩
        y := ⟨τ x.1, sup_le (ha _ _ (x.2.trans inf_le_right)) (ha _ _ (x.2.trans inf_le_left))⟩ }, rfl, c.2.2, rfl, rfl, rfl⟩
  left_inv v := by
    obtain ⟨⟨a, b, c, p, q, x, ⟨s, hs⟩, ⟨t, ht⟩, ⟨y, hy⟩⟩, h1, h2, h3, h4, h5⟩ := v
    simp only at h1 h2 h3 h4 h5
    subst h1 h3 h4 h5
    rfl
  right_inv z := rfl

variable [Fintype L]

/-- the term of the pair `(p, q)` -/
noncomputable def QT (τ : L → L) (p q : L) : ℕ := iv p (τ q) * (dn (p ⊓ q) * SS τ (p ⊔ q))

theorem count_neg (τ : L → L) (hτ : ∀ x, τ (τ x) = x) (ha : ∀ x y, x ≤ y → τ y ≤ τ x) :
    Nat.card {g : (Fin 4 → Bool) →o L // Inv4 g ∧ TwN τ g} = ∑ p : L, ∑ q : L, QT τ p q := by
  classical
  have e1 : {g : (Fin 4 → Bool) →o L // Inv4 g ∧ TwN τ g} ≃ {v : V9 L // TwNV τ v} :=
    (Equiv.subtypeSubtypeEquivSubtypeInter _ _).symm.trans (gridEquiv.subtypeEquiv fun g => twN_iff hτ g)
  rw [Nat.card_congr (e1.trans (twNSig τ hτ ha)), Nat.card_sigma]
  refine sum_congr rfl fun p _ => ?_
  rw [Nat.card_sigma]
  refine sum_congr rfl fun q _ => ?_
  have h1 : Nat.card {x : L // x ≤ p ⊓ q} = dn (p ⊓ q) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, card_filter]; unfold dn; congr
  have h2 : Nat.card {c : L // p ⊔ q ≤ c ∧ τ c = c} = SS τ (p ⊔ q) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, card_filter]
    unfold SS
    refine sum_congr rfl fun a _ => ?_
    by_cases h1 : τ a = a <;> by_cases h2 : p ⊔ q ≤ a <;> simp only [h1, h2, and_true, and_false, if_true, if_false]
  rw [Nat.card_prod, Nat.card_prod, card_sub, h1, h2]
  unfold QT; ring

lemma QT_symm {τ : L → L} (hτ : ∀ x, τ (τ x) = x) (ha : ∀ x y, x ≤ y → τ y ≤ τ x) (p q : L) : QT τ p q = QT τ q p := by
  classical
  have : iv p (τ q) = iv q (τ p) := by
    unfold iv
    refine card_bij (fun a _ => τ a) ?_ ?_ ?_
    · intro a h
      simp only [mem_filter, mem_univ, true_and] at h ⊢
      exact ⟨by have := ha _ _ h.2; rwa [hτ] at this, ha _ _ h.1⟩
    · intro a _ b _ h; rw [← hτ a, h, hτ]
    · intro b h
      simp only [mem_filter, mem_univ, true_and] at h
      exact ⟨τ b, by simp only [mem_filter, mem_univ, true_and]; exact ⟨by have := ha _ _ h.2; rwa [hτ] at this, ha _ _ h.1⟩, hτ b⟩
  unfold QT
  rw [this, inf_comm, sup_comm]

lemma wt_sum {ι : Type*} [Fintype ι] (k : ι → ℕ) (t : ι → ι → ℕ) (h : ∀ p q, t p q = t q p) :
    ∑ p, ∑ q, t p q = ∑ p, ∑ q, wt (k p) (k q) * t p q := by
  have e1 : ∀ p q, t p q = (if k q < k p then t p q else 0) + ((if k p = k q then t p q else 0) + if k p < k q then t p q else 0) := by
    intro p q
    rcases lt_trichotomy (k p) (k q) with h | h | h
    · simp [h, h.ne, h.le.not_gt]
    · simp [h]
    · simp [h, h.ne', h.le.not_gt]
  have e2 : ∀ p q, wt (k p) (k q) * t p q =
      (if k q < k p then t p q else 0) + ((if k p = k q then t p q else 0) + if k q < k p then t p q else 0) := by
    intro p q
    unfold wt
    rcases lt_trichotomy (k p) (k q) with h | h | h
    · simp [h.ne, h.le.not_gt]
    · simp [h]
    · simp [h, h.ne']; ring
  rw [sum_congr rfl fun p _ => sum_congr rfl fun q _ => e1 p q, sum_congr rfl fun p _ => sum_congr rfl fun q _ => e2 p q]
  simp only [sum_add_distrib]
  congr 2
  rw [sum_comm]
  exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => by rw [h]

/-- the sum over `q`, weighted by the comparison of `k p` and `k q` -/
noncomputable def QG (τ : L → L) (k : L → ℕ) (p : L) : ℕ := ∑ q : L, wt (k p) (k q) * QT τ p q

lemma QG_iso (ρ : L ≃o L) {τ : L → L} {k : L → ℕ} (hc : ∀ x, τ (ρ x) = ρ (τ x)) (hk : ∀ x, k (ρ x) = k x) (p : L) :
    QG τ k (ρ p) = QG τ k p := by
  classical
  have hdn : ∀ u, dn (ρ u) = dn u := by
    intro u; unfold dn; rw [← ρ.toEquiv.sum_comp]; exact sum_congr rfl fun x _ => if_congr ρ.le_iff_le rfl rfl
  unfold QG
  rw [← ρ.toEquiv.sum_comp]
  refine sum_congr rfl fun q _ => ?_
  show wt (k (ρ p)) (k (ρ q)) * QT τ (ρ p) (ρ q) = _
  unfold QT
  rw [hk, hk, hc, iv_iso, ← map_inf, ← map_sup, hdn, SS_iso ρ hc]

end

/-! ### The program -/

section
variable {D : Array UInt64}

lemma fillL_spec (c : ByteArray) (m l : Array ℕ) {n : ℕ} (hl : ∀ x ∈ l.toList, x < n) : ∀ (k i : ℕ), i + k = l.size →
    ∀ v : ByteArray, v.size = n → (fillL c m l k i v).size = n ∧
      ∀ x < n, bget (fillL c m l k i v) x = if x ∈ l.toList.drop i then bget c m[x]! else bget v x
  | 0, i, h, v, hv => ⟨hv, fun x _ => by rw [List.drop_eq_nil_of_le (by simp; omega)]; simp [fillL]⟩
  | k + 1, i, h, v, hv => by
    have hi : i < l.toList.length := by simp; omega
    have e1 : l[i]! = l.toList[i] := by rw [getElem!_pos l i (by omega)]; simp
    have h1 := hl _ (List.getElem_mem hi)
    rw [List.drop_eq_getElem_cons hi, fillL]
    simp only [e1]
    generalize l.toList[i] = y at h1
    obtain ⟨h2, h3⟩ := fillL_spec c m l hl k (i + 1) (by omega) (v.set! y (c.get! m[y]!)) ((size_set _).trans hv)
    refine ⟨h2, fun x hx => ?_⟩
    rw [h3 x hx, bget_set (hv ▸ h1)]
    simp only [List.mem_cons]
    by_cases a : x ∈ l.toList.drop (i + 1) <;> by_cases b : x = y
    · simp [a]
    · simp [a]
    · subst b; simp [a]; rfl
    · simp [a, b]

/-- the table that the program computes for `p1` -/
lemma stepsUp {s : Array ℕ} (h : stepsOk true D s = true) (y : UInt64) (hy : ∀ a b : ℕ, leB true y D[a]! = true →
      leB true D[a]! D[b]! = true → leB true y D[b]! = true) (c : ByteArray) (m : Array ℕ) {x : ℕ} (hx : x < D.size) :
    bget (runSt (s.filter fun e => leB true y D[stB e]!) (s.filter fun e => leB true y D[stB e]!).size 0
      (fillL c m ((List.range D.size).filter fun k => leB true y D[k]!).toArray
        ((List.range D.size).filter fun k => leB true y D[k]!).toArray.size 0 (brow D.size fun _ => 0))) x ≡
      ∑ k ∈ range D.size, (if leB true D[k]! D[x]! = true then (if leB true y D[k]! = true then bget c m[k]! else 0) else 0)
      [MOD 256] := by
  obtain ⟨h1, h2⟩ := stepsOk_spec h
  obtain ⟨f1, f2⟩ := fillL_spec c m ((List.range D.size).filter fun k => leB true y D[k]!).toArray (n := D.size)
    (by intro x hx; simp at hx; exact hx.1) _ 0 (Nat.zero_add _) (brow D.size fun _ => 0) (size_brow _)
  refine (runSt_spec _ (n := D.size) (fun e he => ?_) _ 0 (Nat.zero_add _) _ f1 x hx).trans ?_
  · simp only [Array.toList_filter, List.mem_filter] at he
    exact ⟨(h1 e he.1).1, (h1 e he.1).2.1⟩
  rw [List.drop_zero, Array.toList_filter]
  let v : ℕ → ℕ := fun k => if k < D.size ∧ leB true y D[k]! = true then bget c m[k]! else 0
  refine (runL_congr (v' := v) _ (fun e he => ?_) (fun k hk => ?_) x hx).trans ?_
  · simp only [List.mem_filter] at he
    exact ⟨(h1 e he.1).1, (h1 e he.1).2.1⟩
  · rw [f2 k hk, bget_brow _ hk]
    simp only [List.drop_zero, List.mem_filter, List.mem_range, v]
    split_ifs <;> rfl
  rw [show (s.toList.filter fun e => leB true y D[stB e]!) =
      s.toList.filter fun e => (fun k => decide (k < D.size) && leB true y D[k]!) (stB e) from
    List.filter_congr fun e he => by simp [(h1 e he).2.1]]
  rw [runL_filter (u := fun k => decide (k < D.size) && leB true y D[k]!) (v := v) _ (fun e he => ?_) (fun k hk => ?_),
    runL_sum _ (n := D.size) (v := v) (fun k hk => by simp [v, hk])]
  · refine sum_modEq fun k hk => ?_
    have hk := mem_range.1 hk
    refine ((h2 k hk x hx).mul_left (v k)).trans ?_
    simp only [v, hk, true_and]
    by_cases a : leB true D[k]! D[x]! = true <;> simp [a] <;> rfl
  · simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact fun h3 => ⟨(h1 e he).1, hy _ _ h3.2 (h1 e he).2.2⟩
  · simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not] at hk
    simp only [v]
    rw [if_neg]
    rintro ⟨a, b⟩
    rcases hk with hk | hk
    · exact hk a
    · rw [b] at hk; simp at hk

end

section
variable {D : Array UInt64} {H : Array ℕ} {L : Type*} [Lattice L] [Fintype L] {ψ : ℕ → ℕ → L}

lemma leB_trans {a b c : UInt64} (h1 : leB true a b = true) (h2 : leB true b c = true) : leB true a c = true := by
  rw [leB_iff] at *
  exact fun x hx => (h1 x hx).trans (h2 x hx)

lemma iv_pair (R : PRep true D H ψ) {st : Array ℕ} (hst : stepsOk true D st = true) (hH : ∀ i < D.size, ∀ j < D.size, posOf H (D[i]! &&& D[j]!) < D.size ∧
      D[posOf H (D[i]! &&& D[j]!)]! = D[i]! &&& D[j]!) {u0 u1 v0 v1 : ℕ} (h0 : u0 < D.size) (h1 : u1 < D.size)
    (hu : val6 D u0 u1 = true) (hv0 : v0 < D.size) (hv1 : v1 < D.size) (h : val6 D v0 v1 = true) :
    ∑ k ∈ range D.size, (if leB true D[k]! D[v1]! = true then (if leB true D[u1]! D[k]! = true then
      bget (ivT D st)[u0]! ((meetT D H)[v0]!)[k]! else 0) else 0) ≡ iv (ψ u0 u1) (ψ v0 v1) [MOD 256] := by
  classical
  unfold iv
  rw [card_filter, R.sum]
  refine sum_modEq fun k hk => ?_
  have hk := mem_range.1 hk
  obtain ⟨m1, m2⟩ := hH k hk v0 hv0
  have e : ((meetT D H)[v0]!)[k]! = posOf H (D[k]! &&& D[v0]!) := by
    unfold meetT; rw [parr_get _ hv0, ofFn_get _ hk]
  rw [e]
  by_cases a1 : leB true D[k]! D[v1]! = true
  swap
  · rw [if_neg a1, sum_eq_zero]
    intro w hw
    by_cases h' : val6 D w k = true
    · rw [if_pos h', if_neg]
      rintro ⟨-, h2⟩
      exact a1 ((R.hle w (mem_range.1 hw) k hk v0 hv0 v1 hv1 h' h).1 h2).2
    · rw [if_neg h']
  by_cases a2 : leB true D[u1]! D[k]! = true
  swap
  · rw [if_pos a1, if_neg a2, sum_eq_zero]
    intro w hw
    by_cases h' : val6 D w k = true
    · rw [if_pos h', if_neg]
      rintro ⟨h2, -⟩
      exact a2 ((R.hle u0 h0 u1 h1 w (mem_range.1 hw) k hk hu h').1 h2).2
    · rw [if_neg h']
  rw [if_pos a1, if_pos a2]
  refine (ivT_get hst h0 m1).trans (congrArg (· % 256) (sum_congr rfl fun w hw => ?_))
  have hw := mem_range.1 hw
  rw [m2]
  by_cases h' : val6 D w k = true
  · rw [if_pos h']
    simp only [leB_and, R.hle u0 h0 u1 h1 w hw k hk hu h', R.hle w hw k hk v0 hv0 v1 hv1 h' h, a1, a2, and_true]
    have h2 : leB true D[w]! D[k]! = true := h'
    simp only [h2, true_and]
    by_cases b1 : leB true D[w]! D[v0]! = true <;> by_cases b2 : leB true D[u0]! D[w]! = true <;> simp [b1, b2]
  · rw [if_neg h', if_neg]
    rw [leB_and]
    exact fun h2 => h' h2.1

lemma quadRow_eq (ok : Array Bool) (T m j l : Array ℕ) (v U S : ByteArray) (r i acc : ℕ) :
    quadRow ok T m j l v U S r i acc = acc + ∑ t ∈ range r, (fun k => if ok[k]! = true then
      bget v T[k]! * (bget U m[k]! * bget S j[k]!) else 0) l[i + t]! := by
  induction r generalizing i acc with
  | zero => simp [quadRow]
  | succ r ih =>
    rw [quadRow, ih, sum_range_succ']
    simp only [add_zero, add_assoc, add_comm 1]
    split_ifs <;> ring

lemma quadIn_modEq (R : PRep true D H ψ) (R' : PRep (L := Lᵒᵈ) false D H fun i j => OrderDual.toDual (ψ i j))
    (hH : ∀ i < D.size, ∀ j < D.size, posOf H (D[i]! &&& D[j]!) < D.size ∧
      D[posOf H (D[i]! &&& D[j]!)]! = D[i]! &&& D[j]!) {τ : L → L} (hτ : ∀ x, τ (τ x) = x) (ha : ∀ x y, x ≤ y → τ y ≤ τ x)
    {T kp st : Array ℕ} (hT : ∀ i < D.size, T[i]! < D.size)
    (hTv : ∀ i < D.size, ∀ j < D.size, val6 D i j = true → val6 D T[j]! T[i]! = true ∧ τ (ψ i j) = ψ T[j]! T[i]!)
    {k : L → ℕ} (hk : ∀ i < D.size, ∀ j < D.size, val6 D i j = true → k (ψ i j) = kp[j]!)
    (hst : stepsOk true D st = true) {U S : Array ByteArray}
    (hU : ∀ i < D.size, ∀ j < D.size, val6 D i j = true → bget U[j]! i ≡ dn (ψ i j) [MOD 256])
    (hS : ∀ i < D.size, ∀ j < D.size, val6 D i j = true → bget S[j]! i ≡ SS τ (ψ i j) [MOD 256])
    {p0 p1 : ℕ} (h0 : p0 < D.size) (h1 : p1 < D.size) (hp : val6 D p0 p1 = true) :
    quadIn D H T kp st (parr D.size (lst true D)) (meetT D H) (ivT D st) U S
      (brow D.size fun _ => 0) p0 p1 ≡ QG τ k (ψ p0 p1) [MOD 256] := by
  classical
  unfold quadIn QG
  simp only
  by_cases hx : leB true D[p0]! D[T[p1]!]! = true
  swap
  · rw [if_neg hx, sum_eq_zero]
    intro q _
    have : SS τ (ψ p0 p1 ⊔ q) = 0 := by
      unfold SS
      refine sum_eq_zero fun c _ => ?_
      split_ifs with a1 a2
      · exfalso
        have b1 : ψ p0 p1 ≤ c := le_sup_left.trans a1
        have b2 : ψ p0 p1 ≤ τ (ψ p0 p1) := b1.trans (a2.ge.trans (ha _ _ b1))
        rw [(hTv p0 h0 p1 h1 hp).2] at b2
        exact hx ((R.hle p0 h0 p1 h1 _ (hT p1 h1) _ (hT p0 h0) hp (hTv p0 h0 p1 h1 hp).1).1 b2).1
      · rfl
      · rfl
    unfold QT; rw [this]; simp
  rw [if_pos hx, sumTo_eq, R.sum]
  refine sum_modEq fun q1 hq1 => ?_
  have hq1 := mem_range.1 hq1
  have hzero : ∀ q0 < D.size, val6 D q0 q1 = true → ¬ (leB true D[p0]! D[T[q1]!]! = true ∧ leB true D[p1]! D[T[q0]!]! = true) →
      QT τ (ψ p0 p1) (ψ q0 q1) = 0 := by
    intro q0 hq0 hq hn
    have : iv (ψ p0 p1) (τ (ψ q0 q1)) = 0 := by
      by_contra h
      have h2 := iv_ne h
      rw [(hTv q0 hq0 q1 hq1 hq).2] at h2
      exact hn ((R.hle p0 h0 p1 h1 _ (hT q1 hq1) _ (hT q0 hq0) hp (hTv q0 hq0 q1 hq1 hq).1).1 h2)
    unfold QT; rw [this, zero_mul]
  by_cases hy : leB true D[p0]! D[T[q1]!]! = true
  swap
  · rw [if_neg (by simp [hy]), sum_eq_zero]
    intro q0 hq0
    split_ifs with hq
    · rw [hzero q0 (mem_range.1 hq0) hq fun h => hy h.1, mul_zero]
    · rfl
  by_cases hw : kp[q1]! ≤ kp[p1]!
  swap
  · rw [if_neg (by simp [hw]), sum_eq_zero]
    intro q0 hq0
    split_ifs with hq
    · rw [hk p0 h0 p1 h1 hp, hk q0 (mem_range.1 hq0) q1 hq1 hq]
      have : wt kp[p1]! kp[q1]! = 0 := by unfold wt; rw [if_neg (by omega), if_neg (by omega)]
      rw [this, zero_mul]
    · rfl
  rw [if_pos (by simp [hy, hw]), quadRow_eq, zero_add]
  simp only [zero_add]
  rw [parr_get _ hq1]
  rw [lst_sum (b := true) q1 fun k => if (Array.ofFn (n := D.size) fun k => leB true D[p1]! D[T[k.1]!]!)[k]! = true then
      bget (runSt (st.filter fun e => leB true D[p1]! D[stB e]!) (st.filter fun e => leB true D[p1]! D[stB e]!).size 0
        (fillL (ivT D st)[p0]! (meetT D H)[T[q1]!]!
          ((List.range D.size).filter fun k => leB true D[p1]! D[k]!).toArray
          ((List.range D.size).filter fun k => leB true D[p1]! D[k]!).toArray.size 0 (brow D.size fun _ => 0))) T[k]! *
      (bget U[posOf H (D[p1]! &&& D[q1]!)]! (Array.ofFn (n := D.size) fun k => posOf H (D[p0]! &&& D[k.1]!))[k]! *
        bget S[posOf H (D[p1]! ||| D[q1]!)]! (Array.ofFn (n := D.size) fun k => posOf H (D[p0]! ||| D[k.1]!))[k]!) else 0]
  rw [mul_sum]
  refine sum_modEq fun q0 hq0 => ?_
  have hq0 := mem_range.1 hq0
  show _ * (if val6 D q0 q1 = true then _ else 0) ≡ _ [MOD 256]
  by_cases hq : val6 D q0 q1 = true
  swap
  · rw [if_neg hq, if_neg hq, mul_zero]
  rw [if_pos hq, if_pos hq, hk p0 h0 p1 h1 hp, hk q0 hq0 q1 hq1 hq, ofFn_get _ hq0]
  refine Nat.ModEq.mul_left _ ?_
  by_cases hz : leB true D[p1]! D[T[q0]!]! = true
  swap
  · rw [if_neg hz, hzero q0 hq0 hq fun h => hz h.2]
  rw [if_pos hz, ofFn_get _ hq0, ofFn_get _ hq0]
  unfold QT
  obtain ⟨t1, t2⟩ := hTv q0 hq0 q1 hq1 hq
  obtain ⟨a1, a2, a3, a4⟩ := R.op p0 h0 p1 h1 q0 hq0 q1 hq1 hp hq
  obtain ⟨b1, b2, b3, b4⟩ := R'.op p0 h0 p1 h1 q0 hq0 q1 hq1 hp hq
  have e1 := hU _ a1 _ a2 a3
  have e2 := hS _ b1 _ b2 b3
  rw [a4] at e1
  have b5 : ψ (posOf H (opB false D[p0]! D[q0]!)) (posOf H (opB false D[p1]! D[q1]!)) = ψ p0 p1 ⊔ ψ q0 q1 := b4
  rw [b5] at e2
  refine Nat.ModEq.mul ?_ (e1.mul e2)
  rw [t2]
  exact (stepsUp hst D[p1]! (fun _ _ => leB_trans) _ _ (hT q0 hq0)).trans
    (iv_pair R hst hH h0 h1 hp (hT q1 hq1) (hT q0 hq0) t1)

/-- a function of the second index as a function on the lattice -/
lemma PRep.label (R : PRep true D H ψ) (hpos : ∀ i < D.size, posOf H D[i]! = i) (κ : ℕ → ℕ) :
    ∃ k : L → ℕ, ∀ i < D.size, ∀ j < D.size, val6 D i j = true → k (ψ i j) = κ j := by
  classical
  refine ⟨fun z => if h : ∃ p : ℕ × ℕ, p.1 < D.size ∧ p.2 < D.size ∧ val6 D p.1 p.2 = true ∧ ψ p.1 p.2 = z then κ h.choose.2 else 0,
    fun i hi j hj hv => ?_⟩
  have h : ∃ p : ℕ × ℕ, p.1 < D.size ∧ p.2 < D.size ∧ val6 D p.1 p.2 = true ∧ ψ p.1 p.2 = ψ i j := ⟨(i, j), hi, hj, hv, rfl⟩
  simp only
  rw [dif_pos h]
  obtain ⟨a1, a2, a3, a4⟩ := h.choose_spec
  have l1 := ((R.hle _ a1 _ a2 i hi j hj a3 hv).1 a4.le).2
  have l2 := ((R.hle i hi j hj _ a1 _ a2 hv a3).1 a4.ge).2
  have : D[h.choose.2]! = D[j]! := by
    simp only [leB, if_true, beq_iff_eq] at l1 l2
    rw [← l1, UInt64.and_comm, l2]
  rw [← hpos _ a2, this, hpos j hj]

lemma PRep.surj (R : PRep true D H ψ) (z : L) : ∃ i < D.size, ∃ j < D.size, val6 D i j = true ∧ ψ i j = z := by
  classical
  by_contra hn
  push Not at hn
  have := R.sum fun x => if x = z then 1 else 0
  rw [sum_ite_eq' univ z, if_pos (mem_univ _), sum_eq_zero] at this
  · exact absurd this one_ne_zero
  · intro j hj
    refine sum_eq_zero fun i hi => ?_
    split_ifs with a b
    · exact absurd b (hn i (mem_range.1 hi) j (mem_range.1 hj) a)
    · rfl
    · rfl

end

/-! ### Duality on the pairs, and the group -/

lemma x31 : ∀ y < 32, (y ^^^ 63) - 32 = y ^^^ 31 ∧ ¬ y ^^^ 63 < 32 ∧ y ^^^ 31 < 32 ∧ (y + 32) ^^^ 63 = y ^^^ 31 := by decide

lemma enc_not {w : Word} (hw : WOk 6 w) (v : Fin 6 → Bool) : enc (fun i => !v (wPerm 6 w i)) = wP w (enc v) ^^^ 63 := by
  have h1 : (fun i => !v (wPerm 6 w i)) = dec 6 (negP 6 true (wP w (enc v))) := by
    rw [dec_neg, dec_wP hw, dec_enc]; funext i; simp
  rw [h1]
  exact enc_dec (negP_lt (n := 6) (wP_lt (n := 6) hw (enc_lt v)))

lemma dualOk_spec {N N6 : ℕ} {D : Array UInt64} {H T : Array ℕ} {w : Word} (hp : pairOk N N6 D H = true)
    (h : dualOk D w T = true) : WOk 6 w ∧ (∀ x < 64, wP w (wP w x) = x) ∧ (∀ i < D.size, T[i]! < D.size) ∧
    ∀ i < D.size, ∀ j < D.size, val6 D i j = true → val6 D T[j]! T[i]! = true ∧ tD w (ψ6 D i j) = ψ6 D T[j]! T[i]! := by
  simp only [dualOk, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq, beq_iff_eq, wordOk_iff] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  obtain ⟨hs, k2, -, -⟩ := pairOk_spec hp
  refine ⟨h1, h2, fun i hi => (h4 i hi).1, fun i hi j hj hv => ?_⟩
  have hv' : val6 D T[j]! T[i]! = true := by rw [h5 i hi j hj, hv]
  refine ⟨hv', Subtype.ext (OrderHom.ext _ _ (funext fun v => ?_))⟩
  have hi' := hs ▸ hi
  have hj' := hs ▸ hj
  have ti := hs ▸ (h4 i hi).1
  have tj := hs ▸ (h4 j hj).1
  rw [tD_apply, ψ6_apply hp hi' hj' hv, ψ6_apply hp tj ti hv', enc_not h1]
  have hx := enc_lt v
  generalize enc v = x at hx
  have hy : wP w x ^^^ 63 < 64 := negP_lt (n := 6) (d := true) (wP_lt (n := 6) h1 hx)
  rw [pt_mask6 (k2 _ tj).2.1 hx, pt_mask6 (k2 i hi').2.1 hy]
  by_cases hx' : x < 32
  · obtain ⟨a1, a2, a3, a4⟩ := x31 _ (h3 x hx').1
    have := (h4 j hj).2 x hx'
    rw [if_pos hx', this]
    show (!if wP w x ^^^ 63 < 32 then _ else _) = !pt D[j]! (wP w x ^^^ 31)
    have a2 : ¬ wP w x ^^^ 63 < 32 := a2
    have a1 : (wP w x ^^^ 63) - 32 = wP w x ^^^ 31 := a1
    rw [if_neg a2, a1]
  · obtain ⟨y, rfl⟩ : ∃ y, x = y + 32 := ⟨x - 32, by omega⟩
    obtain ⟨b1, b2⟩ := h3 y (by omega)
    obtain ⟨a1, a2, a3, a4⟩ := x31 _ b1
    have := (h4 i hi).2 y (by omega)
    have b2 : wP w (y + 32) = wP w y + 32 := b2
    rw [if_neg hx', Nat.add_sub_cancel, this, b2]
    show (!if (wP w y + 32) ^^^ 63 < 32 then _ else _) = !pt D[i]! (wP w y ^^^ 31)
    have a4 : (wP w y + 32) ^^^ 63 = wP w y ^^^ 31 := a4
    have a3 : wP w y ^^^ 31 < 32 := a3
    rw [a4, if_pos a3]

/-- two swaps, and duality together with the word `w` on the other six variables -/
def negGens (w : Word) : Gens := (w, true) :: gridGens []

lemma card_negGens {w : Word} (hw : WOk 6 w) (hi : ∀ v : Fin 6 → Bool, (v ∘ wPerm 6 w) ∘ wPerm 6 w = v) :
    Nat.card {f : Dedekind.D 10 // ∀ g ∈ negGens w, gEl 10 g • f = f} =
      Nat.card {g : (Fin 4 → Bool) →o Lw [] // Inv4 g ∧ TwN (tD w) g} := by
  have flip : ∀ a b : Lw [], (∀ v : Fin 6 → Bool, a.1 (fun i => !v (wPerm 6 w i)) = !b.1 v) ↔ a = tD w b := by
    intro a b
    constructor
    · refine fun h => Subtype.ext (OrderHom.ext _ _ (funext fun v => ?_))
      rw [tD_apply, ← h]
      simp only [Bool.not_not]
      exact (congrArg a.1 (hi v)).symm
    · rintro rfl v
      rw [tD_apply]
      simp only [Bool.not_not]
      exact congrArg (fun k => !b.1 k) (hi v)
  have h1 : ∀ f : Dedekind.D 10, gEl 10 (w, true) • f = f ↔
      ∀ p q r s v, splitEquiv 6 f (vt (!p) (!q) (!r) (!s)) (fun i => !v (wPerm 6 w i)) = !splitEquiv 6 f (vt p q r s) v := by
    intro f
    rw [fix_wordD (wok10 hw), app_all]
    have e : ∀ v p q r s, (fun i => !(Fin.append v (vt p q r s) : Fin 10 → Bool) (wPerm 10 w i)) =
        Fin.append (fun i => !v (wPerm 6 w i)) (vt (!p) (!q) (!r) (!s)) := by
      intro v p q r s
      exact (funext fun i => congrArg (!·) (congrFun (app_perm hw v (vt p q r s)) i)).trans (app_not _ _ _ _ _)
    simp only [e]
    exact ⟨fun h p q r s v => h v p q r s, fun h v p q r s => h p q r s v⟩
  have hfix : ∀ f : Dedekind.D 10, (∀ g ∈ negGens w, gEl 10 g • f = f) ↔
      ∃ hg : ∀ u, splitEquiv 6 f u ∈ Lw [], Inv4 (liftA (Lw []) ⟨splitEquiv 6 f, hg⟩) ∧ TwN (tD w) (liftA (Lw []) ⟨splitEquiv 6 f, hg⟩) := by
    intro f
    unfold negGens
    rw [List.forall_mem_cons, fix_grid (by simp), h1]
    constructor
    · rintro ⟨h3, h5, h4, h6⟩
      exact ⟨h5, ⟨fun p q r s => Subtype.ext (h4 p q r s), fun p q r s => Subtype.ext (h6 p q r s)⟩,
        fun p q r s => (flip ⟨_, h5 _⟩ ⟨_, h5 _⟩).1 (h3 p q r s)⟩
    · rintro ⟨h5, ⟨h4, h6⟩, h3⟩
      exact ⟨fun p q r s => (flip ⟨_, h5 _⟩ ⟨_, h5 _⟩).2 (h3 p q r s), h5,
        fun p q r s => congrArg Subtype.val (h4 p q r s), fun p q r s => congrArg Subtype.val (h6 p q r s)⟩
  exact Nat.card_congr
    (((splitEquiv 6).subtypeEquiv (q := fun k => ∃ hg : ∀ u, k u ∈ Lw [], Inv4 (liftA (Lw []) ⟨k, hg⟩) ∧
        TwN (tD w) (liftA (Lw []) ⟨k, hg⟩)) hfix).trans
      ((Equiv.subtypeSubtypeEquivSubtypeExists _ (fun k => Inv4 (liftA (Lw []) k) ∧ TwN (tD w) (liftA (Lw []) k))).symm.trans
        ((liftA (Lw [])).subtypeEquiv fun _ => Iff.rfl)))

/-- **Two swaps and duality with a word, modulo 256.** -/
theorem card_quad {w : Word} {sy : List Word} {N N6 v : ℕ} (h : Fold.quad w sy N N6 = some v)
    (hN : Nat.card {f : Dedekind.D 6 // ∀ g ∈ wg [], gEl 6 g • f = f} = N6) :
    Nat.card {f : Dedekind.D 10 // ∀ g ∈ negGens w, gEl 10 g • f = f} ≡ v [MOD 256] := by
  classical
  unfold Fold.quad at h
  simp only at h
  generalize mkD5 = D at h
  generalize mkH D = H at h
  generalize mkRedF D.size (sy.map (act5 D H)) = Rd at h
  generalize dualT D H w = T at h
  generalize D.map popc = kp at h
  generalize revSt (mkSteps D H) = su at h
  generalize mkSteps D H = st at h
  split_ifs at h with hl
  simp only [Bool.and_eq_true] at hl
  obtain ⟨⟨⟨⟨⟨⟨hp, hT⟩, hy⟩, hR⟩, hkp⟩, hst⟩, hsu⟩ := hl
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at hy hkp
  simp only [Option.some.injEq] at h
  obtain ⟨hw, hi, hT1, hT2⟩ := dualOk_spec hp hT
  have hinv := invol hw hi
  obtain ⟨hs, k2, k3, -⟩ := pairOk_spec hp
  have R := prep hp hN
  have R' := prep' hp hN
  obtain ⟨k, hk⟩ := R.label (fun i hi => (k2 i (hs ▸ hi)).1) fun j => kp[j]!
  rw [card_negGens hw hinv, count_neg (tD w) (tD_invol hinv) (tD_anti w),
    wt_sum k _ (QT_symm (tD_invol hinv) (tD_anti w)), ← h]
  have hF : ∀ j < D.size, ∀ i < D.size, bget (allT D)[j]! i = @ite _ (val6 D i j = true) (Classical.propDecidable _) 1 0 := by
    intro j hj i hi
    unfold allT
    rw [parr_get _ hj, bget_brow _ hi]
    split_ifs <;> rfl
  have h1 : ∀ j < D.size, ∀ i < D.size, bget (allT D)[j]! i ≡ (if val6 D i j = true then (fun _ => 1) (ψ6 D i j) else 0) [MOD 256] := by
    intro j hj i hi
    rw [hF j hj i hi]
    split_ifs <;> rfl
  have hU : ∀ i < D.size, ∀ j < D.size, val6 D i j = true →
      bget (zetaS D.size st (allT D))[j]! i ≡ dn (ψ6 D i j) [MOD 256] := by
    intro i hi j hj hv
    refine (zetaS_get hst h1 hi hj).trans (congrArg (· % 256) ((R.below (fun _ => 1) hi hj hv).trans ?_))
    unfold dn; exact sum_congr rfl fun z _ => by congr
  have h2 : ∀ j < D.size, ∀ i < D.size, bget (fixDT D w)[j]! i ≡
      (if val6 D i j = true then (fun z => @ite ℕ (tD w z = z) (Classical.propDecidable _) 1 0) (ψ6 D i j) else 0) [MOD 256] := by
    intro j hj i hi
    unfold fixDT
    rw [parr_get _ hj, bget_brow _ hi]
    by_cases hv : val6 D i j = true
    · have := fixD_iff hp hw hinv (hs ▸ hi) (hs ▸ hj) hv
      by_cases a : fixD D w i j = true
      · simp [hv, a, this.1 a]; rfl
      · simp [hv, a, mt this.2 a]; rfl
    · simp [hv]; rfl
  have hS : ∀ i < D.size, ∀ j < D.size, val6 D i j = true →
      bget (zetaS D.size su (fixDT D w))[j]! i ≡ SS (tD w) (ψ6 D i j) [MOD 256] := by
    intro i hi j hj hv
    exact (zetaS_get hsu h2 hi hj).trans (congrArg (· % 256) ((R'.below (fun z => @ite ℕ (tD w (OrderDual.ofDual z) = OrderDual.ofDual z)
      (Classical.propDecidable _) 1 0) hi hj hv).trans rfl))
  refine Nat.ModEq.trans (Nat.ModEq.symm ?_) (Nat.mod_modEq _ _).symm
  refine (pairSum_modEq (P := fun i j => val6 D i j = true) (G := fun i j => QG (tD w) k (ψ6 D i j)) hR hF ?_ ?_ ?_).trans
    (congrArg (· % 256) ?_)
  · intro s hs' i hi
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hs'
    rw [hs] at hi ⊢
    exact (act5_spec hp (hy u hu) hinv hw).1 i hi
  · intro s hs' i hi j hj
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hs'
    have hkp := hkp _ hs'
    obtain ⟨k1, k2, ρ, k3, k4, k5⟩ := act5_spec hp (hy u hu) hinv hw
    have k6 : ∀ x, tD w (ρ x) = ρ (tD w x) := by
      intro x
      refine Subtype.ext (OrderHom.ext _ _ (funext fun v => ?_))
      have := congrArg (fun z : Lw [] => z.1 (fun i => !v i)) (k3 x)
      simp only [k5] at this
      rw [k5, tD_apply, k5]
      refine (congrArg (!·) (?_ : _ = _)).trans (tD_apply w x (v ∘ wPerm 6 u)).symm
      have e : (isoW w hinv (ρ x)).1 (fun i => !v i) = (ρ x).1 (fun i => !v (wPerm 6 w i)) := rfl
      rw [e, k5] at this
      exact this
    have k7 : ∀ x, k (ρ x) = k x := by
      intro x
      obtain ⟨a, ha, b, hb, hv, rfl⟩ := R.surj x
      rw [← k4 a (hs ▸ ha) b (hs ▸ hb) hv, hk a ha b hb hv,
        hk _ (hs ▸ k1 a (hs ▸ ha)) _ (hs ▸ k1 b (hs ▸ hb)) (by rw [k2 a (hs ▸ ha) b (hs ▸ hb), hv]), hkp b hb]
    rw [hs] at hi hj
    constructor
    · rw [k2 i hi j hj]
    · intro hv
      show QG _ k (ψ6 D _ _) = QG _ k (ψ6 D i j)
      rw [k4 i hi j hj hv, QG_iso ρ k6 k7]
  · intro i hi j hj hv
    exact quadIn_modEq R R' (fun i hi j hj => (k3 i (hs ▸ hi) j (hs ▸ hj)).1.imp (fun h => hs ▸ h) id) (tD_invol hinv) (tD_anti w)
      hT1 hT2 hk hst hU hS hi hj hv
  · rw [R.sum]
    exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by congr

theorem card_quad128 {w : Word} {sy : List Word} {N N6 v : ℕ} (h : (Fold.quad w sy N N6).map (· % 128) = some v)
    (hN : Nat.card {f : Dedekind.D 6 // ∀ g ∈ wg [], gEl 6 g • f = f} = N6) :
    Nat.card {f : Dedekind.D 10 // ∀ g ∈ negGens w, gEl 10 g • f = f} ≡ v [MOD 128] := by
  obtain ⟨u, h1, rfl⟩ := Option.map_eq_some_iff.1 h
  exact ((card_quad h1 hN).of_dvd (by norm_num)).trans (Nat.mod_modEq _ _).symm

end Dedekind.Collapse
