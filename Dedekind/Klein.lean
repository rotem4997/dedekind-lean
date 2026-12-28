import Dedekind.PairLink
import Dedekind.TwoSym
import DedekindPair.Klein

/-!
# Four variables permuted by the regular Klein four-group

A map from the 4-cube to a lattice `L` that is invariant under this group is a chain `x ≤ u ≤ v ≤ y` together with three
elements between `u` and `v`.
-/

namespace Dedekind.Collapse

open Finset Dedekind.Gram Dedekind.Grid Dedekind.Fold

section
variable {L : Type*} [Lattice L]

/-- invariance under the Klein four-group -/
def InvK (g : (Fin 4 → Bool) →o L) : Prop :=
  (∀ p q r s, g (vt p q r s) = g (vt q p s r)) ∧ ∀ p q r s, g (vt p q r s) = g (vt r s p q)

/-- the values at the orbits -/
def kv (x u a b c v y : L) : Bool → Bool → Bool → Bool → L
  | false, false, false, false => x
  | true, false, false, false => u
  | false, true, false, false => u
  | false, false, true, false => u
  | false, false, false, true => u
  | true, true, false, false => a
  | false, false, true, true => a
  | true, false, true, false => b
  | false, true, false, true => b
  | true, false, false, true => c
  | false, true, true, false => c
  | true, true, true, false => v
  | true, true, false, true => v
  | true, false, true, true => v
  | false, true, true, true => v
  | true, true, true, true => y

lemma kv_mono {x u a b c v y : L} (h1 : x ≤ u) (h2 : u ≤ a ∧ a ≤ v) (h3 : u ≤ b ∧ b ≤ v) (h4 : u ≤ c ∧ c ≤ v) (h5 : v ≤ y)
    (p q r s p' q' r' s' : Bool) (hp : p ≤ p') (hq : q ≤ q') (hr : r ≤ r') (hs : s ≤ s') :
    kv x u a b c v y p q r s ≤ kv x u a b c v y p' q' r' s' := by
  have e1 := h1.trans h2.1
  have e2 := h1.trans h3.1
  have e3 := h1.trans h4.1
  have e4 := h2.1.trans h2.2
  have e5 := h1.trans e4
  have e6 := e5.trans h5
  have e7 := e4.trans h5
  have e8 := h2.2.trans h5
  have e9 := h3.2.trans h5
  have e10 := h4.2.trans h5
  obtain ⟨h21, h22⟩ := h2
  obtain ⟨h31, h32⟩ := h3
  obtain ⟨h41, h42⟩ := h4
  cases p <;> cases p' <;> first | exact absurd hp (by decide) | skip
  all_goals cases q <;> cases q' <;> first | exact absurd hq (by decide) | skip
  all_goals cases r <;> cases r' <;> first | exact absurd hr (by decide) | skip
  all_goals cases s <;> cases s' <;> first | exact absurd hs (by decide) | skip
  all_goals first | exact le_rfl | assumption

lemma vt_le' {p q r s p' q' r' s' : Bool} (hp : p ≤ p') (hq : q ≤ q') (hr : r ≤ r') (hs : s ≤ s') : vt p q r s ≤ vt p' q' r' s' := by
  intro i; fin_cases i <;> assumption

/-- the free data -/
def kSig : {g : (Fin 4 → Bool) →o L // InvK g} ≃ Σ u : L, Σ v : L, ({x : L // x ≤ u} × {y : L // v ≤ y}) ×
    ({a : L // u ≤ a ∧ a ≤ v} × {b : L // u ≤ b ∧ b ≤ v} × {c : L // u ≤ c ∧ c ≤ v}) where
  toFun g := ⟨g.1 (vt true false false false), g.1 (vt true true true false),
    (⟨g.1 (vt false false false false), g.1.monotone (vt_le' (by decide) (by decide) (by decide) (by decide))⟩,
     ⟨g.1 (vt true true true true), g.1.monotone (vt_le' (by decide) (by decide) (by decide) (by decide))⟩),
    (⟨g.1 (vt true true false false), g.1.monotone (vt_le' (by decide) (by decide) (by decide) (by decide)),
      g.1.monotone (vt_le' (by decide) (by decide) (by decide) (by decide))⟩,
     ⟨g.1 (vt true false true false), g.1.monotone (vt_le' (by decide) (by decide) (by decide) (by decide)),
      g.1.monotone (vt_le' (by decide) (by decide) (by decide) (by decide))⟩,
     ⟨g.1 (vt true false false true), g.1.monotone (vt_le' (by decide) (by decide) (by decide) (by decide)), by
      have h : g.1 (vt true true true false) = g.1 (vt true true false true) := g.2.1 _ _ _ _
      rw [h]
      exact g.1.monotone (vt_le' (by decide) (by decide) (by decide) (by decide))⟩)⟩
  invFun z := match z with
    | ⟨u, v, (x, y), (a, b, c)⟩ => ⟨⟨fun t => kv x.1 u a.1 b.1 c.1 v y.1 (t 0) (t 1) (t 2) (t 3),
        fun t t' h => kv_mono x.2 a.2 b.2 c.2 y.2 _ _ _ _ _ _ _ _ (h 0) (h 1) (h 2) (h 3)⟩, by
        constructor <;> intro p q r s <;> cases p <;> cases q <;> cases r <;> cases s <;> rfl⟩
  left_inv g := by
    obtain ⟨g, h1, h2⟩ := g
    apply Subtype.ext
    ext t
    show kv _ _ _ _ _ _ _ (t 0) (t 1) (t 2) (t 3) = g t
    conv_rhs => rw [← vt_eta t]
    cases t 0 <;> cases t 1 <;> cases t 2 <;> cases t 3 <;>
      first
      | rfl
      | exact h1 _ _ _ _
      | exact h2 _ _ _ _
      | exact (h1 _ _ _ _).trans (h2 _ _ _ _)
  right_inv z := rfl

variable [Fintype L]

/-- the term of `u` -/
noncomputable def KK (u : L) : ℕ := ∑ v : L, dn u * upn v * (iv u v * iv u v * iv u v)

theorem count_klein : Nat.card {g : (Fin 4 → Bool) →o L // InvK g} = ∑ u : L, KK u := by
  classical
  rw [Nat.card_congr kSig, Nat.card_sigma]
  refine sum_congr rfl fun u _ => ?_
  rw [Nat.card_sigma]
  refine sum_congr rfl fun v _ => ?_
  have h1 : Nat.card {x : L // x ≤ u} = dn u := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, card_filter]; unfold dn; congr
  have h2 : Nat.card {y : L // v ≤ y} = upn v := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, card_filter]; unfold upn; congr
  simp only [Nat.card_prod, card_sub, h1, h2]
  ring

lemma KK_iso (ρ : L ≃o L) (u : L) : KK (ρ u) = KK u := by
  classical
  have h1 : dn (ρ u) = dn u := by
    unfold dn; rw [← ρ.toEquiv.sum_comp]; exact sum_congr rfl fun x _ => if_congr ρ.le_iff_le rfl rfl
  have h2 : ∀ v, upn (ρ v) = upn v := by
    intro v; unfold upn; rw [← ρ.toEquiv.sum_comp]; exact sum_congr rfl fun x _ => if_congr ρ.le_iff_le rfl rfl
  unfold KK
  rw [← ρ.toEquiv.sum_comp]
  refine sum_congr rfl fun v _ => ?_
  show dn (ρ u) * upn (ρ v) * (iv (ρ u) (ρ v) * iv (ρ u) (ρ v) * iv (ρ u) (ρ v)) = _
  rw [h1, h2, iv_iso]

end

/-! ### The program -/

section
variable {D : Array UInt64} {H : Array ℕ} {L : Type*} [Lattice L] [Fintype L] {ψ : ℕ → ℕ → L}

lemma rowSum2_eq (P : ByteArray) (m l : Array ℕ) (k i acc : ℕ) :
    kleinIn.rowSum2 P m l k i acc = acc + ∑ t ∈ range k, bget P m[l[i + t]!]! := by
  induction k generalizing i acc with
  | zero => simp [kleinIn.rowSum2]
  | succ k ih =>
    rw [kleinIn.rowSum2, ih, sum_range_succ']
    simp only [add_zero, add_assoc, add_comm 1]
    ring_nf

lemma arr_filter_sum' (a : Array ℕ) (P : ℕ → Bool) (F : ℕ → ℕ) :
    ∑ t ∈ range (a.filter P).size, F (a.filter P)[t]! = ∑ t ∈ range a.size, if P a[t]! = true then F a[t]! else 0 := by
  have e : ∀ (b : Array ℕ) (G : ℕ → ℕ), ∑ t ∈ range b.size, G b[t]! = (b.toList.map G).sum := by
    intro b G
    rw [← list_sum_get]
    simp only [Array.length_toList, Array.getElem!_toList]
  rw [e, e a fun x => if P x = true then F x else 0, Array.toList_filter]
  induction a.toList with
  | nil => rfl
  | cons x l ih => by_cases h : P x = true <;> simp [h, ih]

lemma ivT_get {st : Array ℕ} (hst : stepsOk true D st = true) {i k : ℕ} (hi : i < D.size) (hk : k < D.size) : bget (ivT D st)[i]! k ≡
    ∑ w ∈ range D.size, (if leB true D[w]! D[k]! = true then (if leB true D[i]! D[w]! = true then 1 else 0) else 0) [MOD 256] := by
  unfold ivT
  refine rowS_get hst (g := fun w => if leB true D[i]! D[w]! = true then 1 else 0) hi hk fun w hw => ?_
  rw [parr_get _ hi, bget_brow _ hw]
  exact Nat.mod_modEq _ _

lemma leB_and (a b c : UInt64) : leB true a (b &&& c) = true ↔ leB true a b = true ∧ leB true a c = true := by
  simp only [leB_iff]
  constructor
  · intro h
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩ <;>
    · have := h x hx
      rw [pt_and _ _ hx] at this
      revert this; cases pt a x <;> cases pt b x <;> cases pt c x <;> decide
  · rintro ⟨h1, h2⟩ x hx
    rw [pt_and _ _ hx]
    have a1 := h1 x hx
    have a2 := h2 x hx
    revert a1 a2; cases pt a x <;> cases pt b x <;> cases pt c x <;> decide

lemma kleinIn_modEq (R : PRep true D H ψ) {st : Array ℕ} (hst : stepsOk true D st = true) (hH : ∀ i < D.size, ∀ j < D.size, posOf H (D[i]! &&& D[j]!) < D.size ∧
      D[posOf H (D[i]! &&& D[j]!)]! = D[i]! &&& D[j]!) {U V : Array ByteArray}
    (hU : ∀ i < D.size, ∀ j < D.size, val6 D i j = true → bget U[j]! i ≡ dn (ψ i j) [MOD 256])
    (hV : ∀ i < D.size, ∀ j < D.size, val6 D i j = true → bget V[j]! i ≡ upn (ψ i j) [MOD 256])
    {u0 u1 : ℕ} (h0 : u0 < D.size) (h1 : u1 < D.size) (hu : val6 D u0 u1 = true) :
    kleinIn D (parr D.size (lst true D)) (meetT D H) (ivT D st) U V u0 u1 ≡ KK (ψ u0 u1) [MOD 256] := by
  classical
  unfold kleinIn KK
  simp only
  rw [sumTo_eq, R.sum]
  refine sum_modEq fun v1 hv1 => ?_
  have hv1 := mem_range.1 hv1
  have hzero : ∀ v0 < D.size, val6 D v0 v1 = true → ¬ (leB true D[u0]! D[v0]! = true ∧ leB true D[u1]! D[v1]! = true) →
      iv (ψ u0 u1) (ψ v0 v1) = 0 := by
    intro v0 hv0 hv hn
    by_contra h
    exact hn ((R.hle u0 h0 u1 h1 v0 hv0 v1 hv1 hu hv).1 (iv_ne h))
  by_cases hy : leB true D[u1]! D[v1]! = true
  swap
  · rw [if_neg hy, sum_eq_zero]
    intro v0 hv0
    by_cases h : val6 D v0 v1 = true
    · rw [if_pos h, hzero v0 (mem_range.1 hv0) h fun h1 => hy h1.2]; simp
    · rw [if_neg h]
  rw [if_pos hy, sumTo_eq]
  refine sum_modEq fun v0 hv0 => ?_
  have hv0 := mem_range.1 hv0
  by_cases h : val6 D v0 v1 = true
  swap
  · simp [h]; rfl
  by_cases hx : leB true D[u0]! D[v0]! = true
  swap
  · rw [if_pos h, hzero v0 hv0 h fun h1 => hx h1.1]; simp [hx]; rfl
  rw [if_pos (by simp [h, hx]), if_pos h]
  have key : kleinIn.rowSum2 (ivT D st)[u0]! (meetT D H)[v0]!
      (Array.ofFn (n := D.size) fun v1 => (parr D.size (lst true D))[v1.1]!.filter fun k => leB true D[u1]! D[k]!)[v1]!
      ((Array.ofFn (n := D.size) fun v1 => (parr D.size (lst true D))[v1.1]!.filter fun k => leB true D[u1]! D[k]!)[v1]!).size 0 0 ≡
      iv (ψ u0 u1) (ψ v0 v1) [MOD 256] := by
    rw [ofFn_get _ hv1, rowSum2_eq, zero_add]
    simp only [zero_add]
    rw [arr_filter_sum' _ _ fun k => bget (ivT D st)[u0]! ((meetT D H)[v0]!)[k]!, parr_get _ hv1,
      lst_sum (b := true) v1 fun k => if leB true D[u1]! D[k]! = true then bget (ivT D st)[u0]! ((meetT D H)[v0]!)[k]! else 0]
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
  exact ((hU u0 h0 u1 h1 hu).mul (hV v0 hv0 v1 hv1 h)).mul ((key.mul key).mul key)

end

/-! ### The lattice of the functions fixed by one word -/

section
variable {N N6 : ℕ} {D : Array UInt64} {H : Array ℕ} {w : Word}

lemma invOk_spec (h : invOk D w = true) : WOk 6 w ∧ (∀ x < 64, wP w (wP w x) = x) ∧
    (∀ x < 32, wP w x < 32 ∧ wP w (x + 32) = wP w x + 32) ∧ ∀ i < D.size, ∀ x < 32, pt D[i]! (wP w x) = pt D[i]! x := by
  simp only [invOk, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq, beq_iff_eq, wordOk_iff] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

lemma ψ6_mem (h : pairOk N N6 D H = true) (hw : invOk D w = true) {i j : ℕ} (hi : i < N) (hj : j < N) (hv : val6 D i j = true) :
    (ψ6 D i j).1 ∈ Lw [w] := by
  obtain ⟨hs, h2, -, -⟩ := pairOk_spec h
  obtain ⟨w1, -, w3, w4⟩ := invOk_spec hw
  intro w' hw' v
  rw [List.mem_singleton] at hw'
  subst hw'
  rw [ψ6_apply h hi hj hv, ψ6_apply h hi hj hv, enc_perm w1]
  have hx := enc_lt v
  generalize enc v = x at hx
  have hy : wP w' x < 64 := wP_lt (n := 6) w1 hx
  rw [pt_mask6 (h2 i hi).2.1 hx, pt_mask6 (h2 i hi).2.1 hy]
  by_cases hx' : x < 32
  · rw [if_pos hx', if_pos (w3 x hx').1]
    exact w4 i (hs ▸ hi) x hx'
  · obtain ⟨y, rfl⟩ : ∃ y, x = y + 32 := ⟨x - 32, by omega⟩
    rw [if_neg hx', (w3 y (by omega)).2, if_neg (by omega), Nat.add_sub_cancel, Nat.add_sub_cancel]
    exact w4 j (hs ▸ hj) y (by omega)

open Classical in
noncomputable def ψw (D : Array UInt64) (w : Word) (i j : ℕ) : Lw [w] :=
  if h : (ψ6 D i j).1 ∈ Lw [w] then ⟨(ψ6 D i j).1, h⟩ else ⟨⟨fun _ => false, monotone_const⟩, fun _ _ _ => rfl⟩

lemma ψw_val (h : pairOk N N6 D H = true) (hw : invOk D w = true) {i j : ℕ} (hi : i < N) (hj : j < N) (hv : val6 D i j = true) :
    (ψw D w i j).1 = (ψ6 D i j).1 := by
  unfold ψw; rw [dif_pos (ψ6_mem h hw hi hj hv)]

lemma ψw_le (h : pairOk N N6 D H = true) (hw : invOk D w = true) {i j i' j' : ℕ} (hi : i < N) (hj : j < N) (hi' : i' < N)
    (hj' : j' < N) (hv : val6 D i j = true) (hv' : val6 D i' j' = true) :
    ψw D w i j ≤ ψw D w i' j' ↔ leB true D[i]! D[i']! = true ∧ leB true D[j]! D[j']! = true := by
  rw [← ψ6_le h hi hj hi' hj' hv hv', ← Subtype.coe_le_coe, ← Subtype.coe_le_coe, ψw_val h hw hi hj hv, ψw_val h hw hi' hj' hv']

lemma ψw_op (h : pairOk N N6 D H = true) (hw : invOk D w = true) {i j i' j' : ℕ} (hi : i < N) (hj : j < N) (hi' : i' < N)
    (hj' : j' < N) (hv : val6 D i j = true) (hv' : val6 D i' j' = true) :
    (val6 D (posOf H (D[i]! &&& D[i']!)) (posOf H (D[j]! &&& D[j']!)) = true ∧
      ψw D w (posOf H (D[i]! &&& D[i']!)) (posOf H (D[j]! &&& D[j']!)) = ψw D w i j ⊓ ψw D w i' j') ∧
    (val6 D (posOf H (D[i]! ||| D[i']!)) (posOf H (D[j]! ||| D[j']!)) = true ∧
      ψw D w (posOf H (D[i]! ||| D[i']!)) (posOf H (D[j]! ||| D[j']!)) = ψw D w i j ⊔ ψw D w i' j') := by
  obtain ⟨-, -, h3, -⟩ := pairOk_spec h
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ := ψ6_op h hi hj hi' hj' hv hv'
  obtain ⟨⟨b1, -⟩, b2, -⟩ := h3 i hi i' hi'
  obtain ⟨⟨c1, -⟩, c2, -⟩ := h3 j hj j' hj'
  refine ⟨⟨a1, Subtype.ext ?_⟩, a3, Subtype.ext ?_⟩
  · rw [ψw_val h hw b1 c1 a1, a2]
    show (ψ6 D i j).1 ⊓ (ψ6 D i' j').1 = (ψw D w i j).1 ⊓ (ψw D w i' j').1
    rw [ψw_val h hw hi hj hv, ψw_val h hw hi' hj' hv']
  · rw [ψw_val h hw b2 c2 a3, a4]
    show (ψ6 D i j).1 ⊔ (ψ6 D i' j').1 = (ψw D w i j).1 ⊔ (ψw D w i' j').1
    rw [ψw_val h hw hi hj hv, ψw_val h hw hi' hj' hv']

lemma ψw_sum (h : pairOk N N6 D H = true) (hw : invOk D w = true)
    (hN : Nat.card {f : Dedekind.D 6 // ∀ g ∈ wg [w], gEl 6 g • f = f} = N6)
    (F : Lw [w] → ℕ) : ∑ z, F z = ∑ j ∈ range N, ∑ i ∈ range N, if val6 D i j = true then F (ψw D w i j) else 0 := by
  classical
  obtain ⟨-, h2, -, h4⟩ := pairOk_spec h
  let S := ((range N) ×ˢ (range N)).filter fun p : ℕ × ℕ => val6 D p.2 p.1 = true
  have hS : ∀ G : ℕ × ℕ → ℕ, ∑ p ∈ S, G p = ∑ j ∈ range N, ∑ i ∈ range N, if val6 D i j = true then G (j, i) else 0 := by
    intro G; rw [sum_filter, sum_product]
  have hinj : Set.InjOn (fun p : ℕ × ℕ => ψw D w p.2 p.1) S := by
    rintro ⟨j, i⟩ hp ⟨j', i'⟩ hp' he
    simp only [S, coe_filter, mem_product, mem_range, Set.mem_ofPred_eq] at hp hp'
    obtain ⟨⟨hj, hi⟩, hv⟩ := hp
    obtain ⟨⟨hj', hi'⟩, hv'⟩ := hp'
    have he : ψw D w i j = ψw D w i' j' := he
    obtain ⟨a1, a2⟩ := (ψw_le h hw hi hj hi' hj' hv hv').1 he.le
    obtain ⟨b1, b2⟩ := (ψw_le h hw hi' hj' hi hj hv' hv).1 he.ge
    have anti : ∀ {m m' : UInt64}, leB true m m' = true → leB true m' m = true → m = m' := by
      intro m m' h1 h2
      simp only [leB, if_true, beq_iff_eq] at h1 h2
      rw [← h1, UInt64.and_comm, h2]
    have c1 := anti a1 b1
    have c2 := anti a2 b2
    have d1 : i = i' := by rw [← (h2 i hi).1, c1, (h2 i' hi').1]
    have d2 : j = j' := by rw [← (h2 j hj).1, c2, (h2 j' hj').1]
    rw [d1, d2]
  have huniv : S.image (fun p : ℕ × ℕ => ψw D w p.2 p.1) = univ := by
    refine eq_univ_of_card _ ?_
    rw [card_image_of_injOn hinj, card_Lw (by simpa using (invOk_spec hw).1), hN, card_eq_sum_ones, hS fun _ => 1]
    exact h4
  rw [← huniv, sum_image hinj, hS]

theorem prepw (h : pairOk N N6 D H = true) (hw : invOk D w = true)
    (hN : Nat.card {f : Dedekind.D 6 // ∀ g ∈ wg [w], gEl 6 g • f = f} = N6) : PRep true D H (ψw D w) := by
  obtain ⟨hs, -, h3, -⟩ := pairOk_spec h
  constructor
  · rw [hs]; exact ψw_sum h hw hN
  · rw [hs]
    exact fun i hi j hj i' hi' j' hj' hv hv' => ψw_le h hw hi hj hi' hj' hv hv'
  · rw [hs]
    exact fun i hi j hj i' hi' j' hj' hv hv' => ⟨(h3 i hi i' hi').1.1, (h3 j hj j' hj').1.1, (ψw_op h hw hi hj hi' hj' hv hv').1⟩

theorem prepw' (h : pairOk N N6 D H = true) (hw : invOk D w = true)
    (hN : Nat.card {f : Dedekind.D 6 // ∀ g ∈ wg [w], gEl 6 g • f = f} = N6) :
    PRep (L := (Lw [w])ᵒᵈ) false D H fun i j => OrderDual.toDual (ψw D w i j) := by
  obtain ⟨hs, -, h3, -⟩ := pairOk_spec h
  constructor
  · rw [hs]; exact ψw_sum h hw hN
  · rw [hs]
    intro i hi j hj i' hi' j' hj' hv hv'
    rw [leB_false, leB_false]
    exact ψw_le h hw hi' hj' hi hj hv' hv
  · rw [hs]
    exact fun i hi j hj i' hi' j' hj' hv hv' => ⟨(h3 i hi i' hi').2.1, (h3 j hj j' hj').2.1, (ψw_op h hw hi hj hi' hj' hv hv').2⟩

/-- a symmetry that commutes with `w` acts on the lattice -/
lemma act5w_spec (h : pairOk N N6 D H = true) (hw : invOk D w = true) {u : Word} {s : Array ℕ} (hs : act5Ok D w u s = true) :
    ∃ ρ : Lw [w] ≃o Lw [w], ∀ i < N, ∀ j < N, val6 D i j = true → ψw D w s[i]! s[j]! = ρ (ψw D w i j) := by
  obtain ⟨w1, w2, -, -⟩ := invOk_spec hw
  obtain ⟨k1, k2, ρ, k3, k4, k5⟩ := act5_spec h hs (invol w1 w2) w1
  have hmem : ∀ z : Lw [w], permIso (wPerm 6 u) z.1 ∈ Lw [w] := by
    intro z w' hw' v
    rw [List.mem_singleton] at hw'
    subst hw'
    have h1 : isoW w' (invol w1 w2) (⟨z.1, by simp [Lw]⟩ : Lw []) = ⟨z.1, by simp [Lw]⟩ :=
      Subtype.ext (OrderHom.ext _ _ (funext fun v => z.2 w' (by simp) v))
    have h2 := k3 ⟨z.1, by simp [Lw]⟩
    rw [h1] at h2
    have h3 := congrArg (fun t : Lw [] => t.1 v) h2
    have h4 := k5 ⟨z.1, by simp [Lw]⟩
    have h5 : (ρ ⟨z.1, by simp [Lw]⟩).1 (v ∘ wPerm 6 w') = (ρ ⟨z.1, by simp [Lw]⟩).1 v := h3
    rwa [h4] at h5
  let e : Lw [w] ↪o Lw [w] := OrderEmbedding.ofMapLEIff (fun z => ⟨permIso (wPerm 6 u) z.1, hmem z⟩)
    fun a b => (permIso (wPerm 6 u)).le_iff_le
  refine ⟨RelIso.ofSurjective e (Finite.surjective_of_injective e.injective), fun i hi j hj hv => Subtype.ext ?_⟩
  rw [ψw_val h hw (k1 i hi) (k1 j hj) (by rw [k2 i hi j hj, hv]), k4 i hi j hj hv, k5]
  show _ = permIso (wPerm 6 u) (ψw D w i j).1
  rw [ψw_val h hw hi hj hv]

end

/-! ### The group -/

/-- the Klein four-group on the last four variables, and one word on the other six -/
def kleinGens (w : Word) : Gens := ([(6, 7), (8, 9)], false) :: ([(6, 8), (7, 9)], false) :: wg [w]

lemma swapBoth (v : Fin 6 → Bool) (p q r s : Bool) :
    (Fin.append v (vt p q r s) ∘ wPerm 10 [(6, 7), (8, 9)] : Fin 10 → Bool) = Fin.append v (vt q p s r) := by
  have : wPerm 10 [(6, 7), (8, 9)] = Equiv.swap 6 7 * Equiv.swap 8 9 := by simp [wPerm]
  rw [this]; funext i; fin_cases i <;> rfl

lemma card_kleinGens {w : Word} (hw : WOk 6 w) : Nat.card {f : Dedekind.D 10 // ∀ g ∈ kleinGens w, gEl 10 g • f = f} =
    Nat.card {g : (Fin 4 → Bool) →o Lw [w] // InvK g} := by
  have h1 : ∀ f : Dedekind.D 10, gEl 10 ([(6, 7), (8, 9)], false) • f = f ↔
      ∀ p q r s, splitEquiv 6 f (vt p q r s) = splitEquiv 6 f (vt q p s r) := by
    intro f
    rw [fix_word (by intro t ht; simp at ht; rcases ht with rfl | rfl <;> decide), app_all]
    simp only [swapBoth]
    exact ⟨fun h p q r s => OrderHom.ext _ _ (funext fun v => (h v p q r s).symm),
      fun h v p q r s => (congrArg (fun k : E 6 => k v) (h p q r s)).symm⟩
  have h2 : ∀ f : Dedekind.D 10, gEl 10 ([(6, 8), (7, 9)], false) • f = f ↔
      ∀ p q r s, splitEquiv 6 f (vt p q r s) = splitEquiv 6 f (vt r s p q) := by
    intro f
    rw [fix_word (by intro t ht; simp at ht; rcases ht with rfl | rfl <;> decide), app_all]
    simp only [swapPairs]
    exact ⟨fun h p q r s => OrderHom.ext _ _ (funext fun v => (h v p q r s).symm),
      fun h v p q r s => (congrArg (fun k : E 6 => k v) (h p q r s)).symm⟩
  have hfix : ∀ f : Dedekind.D 10, (∀ g ∈ kleinGens w, gEl 10 g • f = f) ↔
      ∃ hg : ∀ u, splitEquiv 6 f u ∈ Lw [w], InvK (liftA (Lw [w]) ⟨splitEquiv 6 f, hg⟩) := by
    intro f
    unfold kleinGens
    rw [List.forall_mem_cons, List.forall_mem_cons, h1, h2, fix_wg (by simpa using hw)]
    constructor
    · rintro ⟨h3, h4, h5⟩
      exact ⟨h5, fun p q r s => Subtype.ext (h3 p q r s), fun p q r s => Subtype.ext (h4 p q r s)⟩
    · rintro ⟨h5, h3, h4⟩
      exact ⟨fun p q r s => congrArg Subtype.val (h3 p q r s), fun p q r s => congrArg Subtype.val (h4 p q r s), h5⟩
  exact Nat.card_congr
    (((splitEquiv 6).subtypeEquiv (q := fun k => ∃ hg : ∀ u, k u ∈ Lw [w], InvK (liftA (Lw [w]) ⟨k, hg⟩)) hfix).trans
      ((Equiv.subtypeSubtypeEquivSubtypeExists _ (fun k => InvK (liftA (Lw [w]) k))).symm.trans
        ((liftA (Lw [w])).subtypeEquiv fun _ => Iff.rfl)))

/-- **The Klein four-group on four variables and an involution on the other six, modulo 256.** -/
theorem card_klein {w : Word} {sy : List Word} {N N6 v : ℕ} (h : klein w sy N N6 = some v)
    (hN : Nat.card {f : Dedekind.D 6 // ∀ g ∈ wg [w], gEl 6 g • f = f} = N6) :
    Nat.card {f : Dedekind.D 10 // ∀ g ∈ kleinGens w, gEl 10 g • f = f} ≡ v [MOD 256] := by
  classical
  unfold klein at h
  simp only at h
  generalize mkD5w w = D at h
  generalize mkH D = H at h
  generalize mkRedF D.size (sy.map (act5 D H)) = Rd at h
  generalize revSt (mkStepsW D H w) = su at h
  generalize mkStepsW D H w = st at h
  split_ifs at h with hl
  simp only [Bool.and_eq_true] at hl
  obtain ⟨⟨⟨⟨⟨hp, hw⟩, hy⟩, hR⟩, hst⟩, hsu⟩ := hl
  simp only [List.all_eq_true] at hy
  simp only [Option.some.injEq] at h
  obtain ⟨hs, -, h3, -⟩ := pairOk_spec hp
  obtain ⟨w1, w2, -, -⟩ := invOk_spec hw
  rw [card_kleinGens w1, count_klein, ← h]
  have R := prepw hp hw hN
  have R' := prepw' hp hw hN
  have hF : ∀ j < D.size, ∀ i < D.size, bget (allT D)[j]! i = @ite _ (val6 D i j = true) (Classical.propDecidable _) 1 0 := by
    intro j hj i hi
    unfold allT
    rw [parr_get _ hj, bget_brow _ hi]
    split_ifs <;> rfl
  have h1 : ∀ j < D.size, ∀ i < D.size, bget (allT D)[j]! i ≡ (if val6 D i j = true then (fun _ => 1) (ψw D w i j) else 0) [MOD 256] := by
    intro j hj i hi
    rw [hF j hj i hi]
    split_ifs <;> rfl
  have hU : ∀ i < D.size, ∀ j < D.size, val6 D i j = true →
      bget (zetaS D.size st (allT D))[j]! i ≡ dn (ψw D w i j) [MOD 256] := by
    intro i hi j hj hv
    refine (zetaS_get hst h1 hi hj).trans (congrArg (· % 256) ((R.below (fun _ => 1) hi hj hv).trans ?_))
    unfold dn; exact sum_congr rfl fun z _ => by congr
  have hV : ∀ i < D.size, ∀ j < D.size, val6 D i j = true →
      bget (zetaS D.size su (allT D))[j]! i ≡ upn (ψw D w i j) [MOD 256] := by
    intro i hi j hj hv
    exact (zetaS_get hsu h1 hi hj).trans (congrArg (· % 256) ((R'.below (fun _ => 1) hi hj hv).trans rfl))
  refine Nat.ModEq.trans (Nat.ModEq.symm ?_) (Nat.mod_modEq _ _).symm
  refine (pairSum_modEq (P := fun i j => val6 D i j = true) (G := fun i j => KK (ψw D w i j)) hR hF ?_ ?_ ?_).trans
    (congrArg (· % 256) ?_)
  · intro s hs' i hi
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hs'
    rw [hs] at hi ⊢
    exact (act5_spec hp (hy u hu) (invol w1 w2) w1).1 i hi
  · intro s hs' i hi j hj
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hs'
    have k2 := (act5_spec hp (hy u hu) (invol w1 w2) w1).2.1
    obtain ⟨ρ, k4⟩ := act5w_spec hp hw (hy u hu)
    rw [hs] at hi hj
    constructor
    · rw [k2 i hi j hj]
    · intro hv
      show KK (ψw D w _ _) = KK (ψw D w i j)
      rw [k4 i hi j hj hv, KK_iso ρ]
  · intro i hi j hj hv
    exact kleinIn_modEq R hst (fun i hi j hj => (h3 i (hs ▸ hi) j (hs ▸ hj)).1.imp (fun h => hs ▸ h) id) hU hV hi hj hv
  · rw [R.sum]
    exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by congr

theorem card_klein128 {w : Word} {sy : List Word} {N N6 v : ℕ} (h : (klein w sy N N6).map (· % 128) = some v)
    (hN : Nat.card {f : Dedekind.D 6 // ∀ g ∈ wg [w], gEl 6 g • f = f} = N6) :
    Nat.card {f : Dedekind.D 10 // ∀ g ∈ kleinGens w, gEl 10 g • f = f} ≡ v [MOD 128] := by
  obtain ⟨u, h1, rfl⟩ := Option.map_eq_some_iff.1 h
  exact ((card_klein h1 hN).of_dvd (by norm_num)).trans (Nat.mod_modEq _ _).symm

end Dedekind.Collapse
