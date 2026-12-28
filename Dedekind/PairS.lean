import Dedekind.PairLink
import DedekindPair.PairS

/-!
# Fixed points when the exchange of the two swaps comes with duality
-/

namespace Dedekind.Collapse

open Finset Dedekind.Gram Dedekind.Grid Dedekind.Fold

/-! ### The identity, for any finite lattice with an order-reversing involution -/

section
variable {L : Type*} [Lattice L]

/-- the exchange of the two pairs of variables with negation acts as `τ` on the values -/
def TwD (τ : L → L) (g : (Fin 4 → Bool) →o L) : Prop := ∀ p q r s, g (vt (!r) (!s) (!p) (!q)) = τ (g (vt p q r s))

def TwDV (τ : L → L) (v : V9 L) : Prop :=
  τ v.a = v.a ∧ τ v.b = v.b ∧ τ v.c = v.c ∧ v.s.1 = τ v.p.1 ∧ v.t.1 = τ v.q.1 ∧ v.y.1 = τ v.x.1

lemma twD_iff {τ : L → L} (hτ : ∀ x, τ (τ x) = x) (g : {g : (Fin 4 → Bool) →o L // Inv4 g}) :
    TwD τ g.1 ↔ TwDV τ (gridEquiv g) := by
  constructor
  · intro h
    exact ⟨(h true true false false).symm, (h false false true true).symm, (h true false true false).symm.trans (by
      have := g.2.1 false true false true
      have h2 := g.2.2 true false false true
      exact this.trans h2), (g.2.2 true true true false).trans (h true false false false),
      (g.2.1 true false true true).trans (h false false true false), h false false false false⟩
  · intro h
    obtain ⟨v, rfl⟩ := gridEquiv.symm.surjective g
    rw [Equiv.apply_symm_apply] at h
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
    intro p q r s
    show v.val (!r) (!s) (!p) (!q) = τ (v.val p q r s)
    cases p <;> cases q <;> cases r <;> cases s <;> simp only [V9.val, Bool.not_true, Bool.not_false, h1, h2, h3, h4, h5, h6, hτ]

/-- the free data -/
def twDSig (τ : L → L) (hτ : ∀ x, τ (τ x) = x) (ha : ∀ x y, x ≤ y → τ y ≤ τ x) :
    {v : V9 L // TwDV τ v} ≃ Σ c : {c : L // τ c = c}, Σ x : {x : L // x ≤ c.1},
      (Σ p : {p : L // x.1 ≤ p ∧ p ≤ c.1}, {a : L // τ a = a ∧ p.1 ≤ a}) ×
      (Σ q : {q : L // x.1 ≤ q ∧ q ≤ c.1}, {b : L // τ b = b ∧ q.1 ≤ b}) where
  toFun v := ⟨⟨v.1.c, v.2.2.2.1⟩, ⟨v.1.x, (le_inf_iff.1 v.1.x.2).1.trans (le_inf_iff.1 v.1.p.2).2⟩,
    ⟨⟨v.1.p, (le_inf_iff.1 v.1.x.2).1, (le_inf_iff.1 v.1.p.2).2⟩, ⟨v.1.a, v.2.1, (le_inf_iff.1 v.1.p.2).1⟩⟩,
    ⟨⟨v.1.q, (le_inf_iff.1 v.1.x.2).2, (le_inf_iff.1 v.1.q.2).2⟩, ⟨v.1.b, v.2.2.1, (le_inf_iff.1 v.1.q.2).1⟩⟩⟩
  invFun z := match z with
    | ⟨c, x, ⟨p, a⟩, ⟨q, b⟩⟩ => ⟨{
        a := a.1, b := b.1, c := c.1
        p := ⟨p.1, le_inf a.2.2 p.2.2⟩
        q := ⟨q.1, le_inf b.2.2 q.2.2⟩
        x := ⟨x.1, le_inf p.2.1 q.2.1⟩
        s := ⟨τ p.1, sup_le (by have := ha _ _ a.2.2; rwa [a.2.1] at this) (by have := ha _ _ p.2.2; rwa [c.2] at this)⟩
        t := ⟨τ q.1, sup_le (by have := ha _ _ b.2.2; rwa [b.2.1] at this) (by have := ha _ _ q.2.2; rwa [c.2] at this)⟩
        y := ⟨τ x.1, sup_le (ha _ _ p.2.1) (ha _ _ q.2.1)⟩ }, a.2.1, b.2.1, c.2, rfl, rfl, rfl⟩
  left_inv v := by
    obtain ⟨⟨a, b, c, p, q, x, ⟨s, hs⟩, ⟨t, ht⟩, ⟨y, hy⟩⟩, h1, h2, h3, h4, h5, h6⟩ := v
    simp only at h1 h2 h3 h4 h5 h6
    subst h4 h5 h6
    rfl
  right_inv z := rfl

variable [Fintype L]

open Classical in
/-- number of self-dual elements above `p` -/
noncomputable def SS (τ : L → L) (p : L) : ℕ := ∑ a : L, if p ≤ a then (if τ a = a then 1 else 0) else 0

open Classical in
/-- the term of the middle value `c` -/
noncomputable def DD (τ : L → L) (c : L) : ℕ :=
  ∑ x : L, if x ≤ c then (∑ p : L, if x ≤ p ∧ p ≤ c then SS τ p else 0) * (∑ p : L, if x ≤ p ∧ p ≤ c then SS τ p else 0) else 0

open Classical in
/-- **Maps from `[3]²` twisted by an order-reversing involution.** -/
theorem count_dual (τ : L → L) (hτ : ∀ x, τ (τ x) = x) (ha : ∀ x y, x ≤ y → τ y ≤ τ x) :
    Nat.card {g : (Fin 4 → Bool) →o L // Inv4 g ∧ TwD τ g} = ∑ c : L, if τ c = c then DD τ c else 0 := by
  have e1 : {g : (Fin 4 → Bool) →o L // Inv4 g ∧ TwD τ g} ≃ {v : V9 L // TwDV τ v} :=
    (Equiv.subtypeSubtypeEquivSubtypeInter _ _).symm.trans (gridEquiv.subtypeEquiv fun g => twD_iff hτ g)
  have key : ∀ x c : L, Nat.card (Σ p : {p : L // x ≤ p ∧ p ≤ c}, {a : L // τ a = a ∧ p.1 ≤ a}) =
      ∑ p : L, if x ≤ p ∧ p ≤ c then SS τ p else 0 := by
    intro x c
    rw [Nat.card_sigma, ← sum_sub (fun p => x ≤ p ∧ p ≤ c) (SS τ)]
    refine sum_congr rfl fun p _ => ?_
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, card_filter]
    refine sum_congr rfl fun a _ => ?_
    by_cases h1 : τ a = a <;> by_cases h2 : p.1 ≤ a <;> simp [h1, h2]
  rw [Nat.card_congr (e1.trans (twDSig τ hτ ha)), Nat.card_sigma, ← sum_sub (fun c => τ c = c) (DD τ)]
  refine sum_congr rfl fun c _ => ?_
  rw [Nat.card_sigma]
  unfold DD
  rw [← sum_sub (fun x => x ≤ c.1) fun x => (∑ p : L, if x ≤ p ∧ p ≤ c.1 then SS τ p else 0) *
    (∑ p : L, if x ≤ p ∧ p ≤ c.1 then SS τ p else 0)]
  refine sum_congr rfl fun x _ => ?_
  rw [Nat.card_prod, key]

lemma SS_iso (ρ : L ≃o L) {τ : L → L} (hc : ∀ x, τ (ρ x) = ρ (τ x)) (u : L) : SS τ (ρ u) = SS τ u := by
  classical
  unfold SS
  rw [← ρ.toEquiv.sum_comp]
  refine sum_congr rfl fun p _ => if_congr ρ.le_iff_le (if_congr ?_ rfl rfl) rfl
  show τ (ρ p) = ρ p ↔ _
  rw [hc, ρ.injective.eq_iff]

lemma DD_iso (ρ : L ≃o L) {τ : L → L} (hc : ∀ x, τ (ρ x) = ρ (τ x)) (u : L) : DD τ (ρ u) = DD τ u := by
  classical
  have h : ∀ x : L, (∑ p : L, if ρ x ≤ p ∧ p ≤ ρ u then SS τ p else 0) = ∑ p : L, if x ≤ p ∧ p ≤ u then SS τ p else 0 := by
    intro x
    rw [← ρ.toEquiv.sum_comp]
    exact sum_congr rfl fun p _ => if_congr (and_congr ρ.le_iff_le ρ.le_iff_le) (SS_iso ρ hc p) rfl
  unfold DD
  rw [← ρ.toEquiv.sum_comp]
  refine sum_congr rfl fun x _ => if_congr ρ.le_iff_le ?_ rfl
  exact congrArg₂ (· * ·) (h x) (h x)

end

/-! ### The program -/

section
variable {D : Array UInt64} {H : Array ℕ}

lemma arr_filter_sum (a : Array ℕ) (P : ℕ → Bool) (F : ℕ → ℕ) :
    ∑ t ∈ range (a.filter P).size, F (a.filter P)[t]! = ∑ t ∈ range a.size, if P a[t]! = true then F a[t]! else 0 := by
  have e : ∀ (b : Array ℕ) (G : ℕ → ℕ), ∑ t ∈ range b.size, G b[t]! = (b.toList.map G).sum := by
    intro b G
    rw [← list_sum_get]
    simp only [Array.length_toList, Array.getElem!_toList]
  rw [e, e a fun x => if P x = true then F x else 0, Array.toList_filter]
  induction a.toList with
  | nil => rfl
  | cons x l ih => by_cases h : P x = true <;> simp [h, ih]

lemma cut_sum {x : UInt64} {i : ℕ} (hi : i < D.size) (hx : leB true D[i]! x = true) (F : ℕ → ℕ) :
    ∑ t ∈ range ((cutL D (parr D.size (lst false D)) x)[i]!).size, F ((cutL D (parr D.size (lst false D)) x)[i]!)[t]! =
      ∑ k ∈ range D.size, if leB true D[i]! D[k]! = true then (if leB true D[k]! x = true then F k else 0) else 0 := by
  unfold cutL
  rw [ofFn_get _ hi]
  simp only [hx, if_true]
  rw [arr_filter_sum, parr_get _ hi, lst_sum (b := false) i fun k => if leB true D[k]! x = true then F k else 0]
  simp only [leB_false]

lemma cutZ_get {G : Array ByteArray} {g : ℕ → ℕ} {x y : UInt64} {r c : ℕ} (hr : r < D.size) (hc : c < D.size)
    (hry : leB true D[r]! y = true) (hcx : leB true D[c]! x = true) (hG : ∀ k < D.size, leB true D[k]! x = true → bget G[r]! k ≡ g k [MOD 256]) :
    bget (cutZ D (cutL D (parr D.size (lst false D)) x) y G)[r]! c ≡
      ∑ k ∈ range D.size, (if leB true D[c]! D[k]! = true then (if leB true D[k]! x = true then g k else 0) else 0) [MOD 256] := by
  unfold cutZ
  rw [ofFn_get _ hr]
  simp only [hry, if_true]
  rw [bget_brow _ hc, rowSum_eq, zero_add]
  simp only [zero_add]
  rw [cut_sum hc hcx fun k => bget G[r]! k]
  refine (Nat.mod_modEq _ _).trans (sum_modEq fun k hk => ?_)
  split_ifs with h1 h2
  · exact hG k (mem_range.1 hk) h2
  · rfl
  · rfl

lemma cutT_get {G : Array ByteArray} {x : UInt64} {r c : ℕ} (hr : r < D.size) (hc : c < D.size)
    (hrx : leB true D[r]! x = true) : bget (cutT D x G)[r]! c ≡ bget G[c]! r [MOD 256] := by
  unfold cutT
  rw [ofFn_get _ hr]
  simp only [hrx, if_true]
  rw [bget_brow _ hc]
  exact Nat.mod_modEq _ _

variable {L : Type*} [Lattice L] [Fintype L] {ψ : ℕ → ℕ → L}

lemma dualIn_modEq (R : PRep true D H ψ) {τ : L → L} {S : Array ByteArray}
    (hS : ∀ j < D.size, ∀ i < D.size, bget S[j]! i ≡ (if val6 D i j = true then SS τ (ψ i j) else 0) [MOD 256])
    {ci cj : ℕ} (hi : ci < D.size) (hj : cj < D.size) (hv : val6 D ci cj = true) :
    dualIn D (parr D.size (lst false D)) S ci cj ≡ DD τ (ψ ci cj) [MOD 256] := by
  classical
  unfold dualIn DD
  simp only
  rw [sumTo_eq, R.sum]
  refine sum_modEq fun j hj' => ?_
  have hj' := mem_range.1 hj'
  by_cases hy : leB true D[j]! D[cj]! = true
  swap
  · rw [if_neg hy, sum_eq_zero]
    · intro i hi'
      by_cases h : val6 D i j = true
      · rw [if_pos h, if_neg]
        exact fun h1 => hy ((R.hle i (mem_range.1 hi') j hj' ci hi cj hj h hv).1 h1).2
      · rw [if_neg h]
  rw [if_pos hy, sumTo_eq]
  refine sum_modEq fun i hi' => ?_
  have hi' := mem_range.1 hi'
  by_cases h : val6 D i j = true
  swap
  · simp [h]; rfl
  have hle := R.hle i hi' j hj' ci hi cj hj h hv
  by_cases hx : leB true D[i]! D[ci]! = true
  swap
  · have : ¬ ψ i j ≤ ψ ci cj := fun h1 => hx (hle.1 h1).1
    simp [hx, this]; rfl
  rw [if_pos (by simp [h, hx]), if_pos h, if_pos (hle.2 ⟨hx, hy⟩)]
  have key : bget (cutZ D (cutL D (parr D.size (lst false D)) D[cj]!) D[ci]! (cutT D D[ci]!
      (cutZ D (cutL D (parr D.size (lst false D)) D[ci]!) D[cj]! S)))[i]! j ≡
      ∑ p : L, if ψ i j ≤ p ∧ p ≤ ψ ci cj then SS τ p else 0 [MOD 256] := by
    refine (cutZ_get (g := fun j' => ∑ i' ∈ range D.size, if leB true D[i]! D[i']! = true then
      (if leB true D[i']! D[ci]! = true then (if val6 D i' j' = true then SS τ (ψ i' j') else 0) else 0) else 0)
      hi' hj' hx hy fun j' hj1 hy1 => ?_).trans (congrArg (· % 256) ?_)
    · exact (cutT_get hi' hj1 hx).trans (cutZ_get hj1 hi' hy1 hx fun i' hi1 _ => hS j' hj1 i' hi1)
    · rw [R.sum]
      refine sum_congr rfl fun j' hj1 => ?_
      have hj1 := mem_range.1 hj1
      rw [show (if leB true D[j]! D[j']! = true then (if leB true D[j']! D[cj]! = true then
          ∑ i' ∈ range D.size, (if leB true D[i]! D[i']! = true then
            (if leB true D[i']! D[ci]! = true then (if val6 D i' j' = true then SS τ (ψ i' j') else 0) else 0) else 0) else 0) else 0) =
          ∑ i' ∈ range D.size, (if leB true D[j]! D[j']! = true then (if leB true D[j']! D[cj]! = true then
            (if leB true D[i]! D[i']! = true then
            (if leB true D[i']! D[ci]! = true then (if val6 D i' j' = true then SS τ (ψ i' j') else 0) else 0) else 0) else 0) else 0) by
        split_ifs <;> simp]
      refine sum_congr rfl fun i' hi1 => ?_
      have hi1 := mem_range.1 hi1
      by_cases h' : val6 D i' j' = true
      · simp only [h', if_true, R.hle i hi' j hj' i' hi1 j' hj1 h h', R.hle i' hi1 j' hj1 ci hi cj hj h' hv]
        by_cases a1 : leB true D[i]! D[i']! = true <;> by_cases a2 : leB true D[j]! D[j']! = true <;>
          by_cases a3 : leB true D[i']! D[ci]! = true <;> by_cases a4 : leB true D[j']! D[cj]! = true <;> simp [a1, a2, a3, a4]
      · simp [h']
  exact key.mul key

end

/-! ### Duality on the functions of six variables -/

/-- `f ↦ ¬ f ∘ ¬`, together with a word -/
def tD (w : Word) (z : Lw []) : Lw [] := ⟨neg (permIso (wPerm 6 w) z.1), by simp [Lw]⟩

lemma tD_apply (w : Word) (z : Lw []) (v : Fin 6 → Bool) : (tD w z).1 v = !z.1 (fun i => !v (wPerm 6 w i)) := rfl

lemma tD_invol {w : Word} (hi : ∀ v : Fin 6 → Bool, (v ∘ wPerm 6 w) ∘ wPerm 6 w = v) (z : Lw []) : tD w (tD w z) = z := by
  refine Subtype.ext (OrderHom.ext _ _ (funext fun v => ?_))
  rw [tD_apply, tD_apply]
  simp only [Bool.not_not]
  exact congrArg z.1 (hi v)

lemma tD_anti (w : Word) (x y : Lw []) (h : x ≤ y) : tD w y ≤ tD w x :=
  neg_le ((permIso (wPerm 6 w)).monotone h)

/-- two swaps, and one more generator, which exchanges them and acts by `w` on the other six variables, with duality -/
def twGensD (w : Word) : Gens := ((6, 8) :: (7, 9) :: w, true) :: gridGens []

lemma fix_wordD {n : ℕ} {w : Word} (hw : WOk n w) (f : Dedekind.D n) :
    gEl n (w, true) • f = f ↔ ∀ x, f.1 (fun i => !x (wPerm n w i)) = !f.1 x := by
  rw [fix_iff hw]
  have e : ∀ x, dec n (negP n true (wP w x)) = fun i => !(dec n x (wPerm n w i)) := by
    intro x
    rw [dec_neg, dec_wP hw]
    funext i; simp
  simp only [e, Bool.xor_true]
  constructor
  · intro h x
    have := h ((decEquiv n).symm x).1 ((decEquiv n).symm x).2
    have e2 : dec n ((decEquiv n).symm x).1 = x := (decEquiv n).apply_symm_apply x
    rwa [e2] at this
  · exact fun h x _ => h _

lemma app_not (v : Fin 6 → Bool) (p q r s : Bool) : (fun i => !(Fin.append v (vt p q r s) : Fin 10 → Bool) i) =
    Fin.append (fun i => !v i) (vt (!p) (!q) (!r) (!s)) := by
  funext i; fin_cases i <;> rfl

lemma fix_twD {w : Word} (hw : WOk 6 w) (f : Dedekind.D 10) : gEl 10 ((6, 8) :: (7, 9) :: w, true) • f = f ↔
    ∀ p q r s v, splitEquiv 6 f (vt (!r) (!s) (!p) (!q)) (fun i => !v (wPerm 6 w i)) = !splitEquiv 6 f (vt p q r s) v := by
  have hw' : WOk 10 ((6, 8) :: (7, 9) :: w) := by
    intro t ht
    simp only [List.mem_cons] at ht
    rcases ht with rfl | rfl | ht
    · decide
    · decide
    · exact wok10 hw t ht
  rw [fix_wordD hw', app_all]
  have e : ∀ v p q r s, (fun i => !(Fin.append v (vt p q r s) : Fin 10 → Bool) (wPerm 10 ((6, 8) :: (7, 9) :: w) i)) =
      Fin.append (fun i => !v (wPerm 6 w i)) (vt (!r) (!s) (!p) (!q)) := by
    intro v p q r s
    have h1 : wPerm 10 ((6, 8) :: (7, 9) :: w) = wPerm 10 [(6, 8), (7, 9)] * wPerm 10 w := by simp [wPerm, mul_assoc]
    have h2 : (Fin.append v (vt p q r s) : Fin 10 → Bool) ∘ wPerm 10 ((6, 8) :: (7, 9) :: w) =
        Fin.append (v ∘ wPerm 6 w) (vt r s p q) := by
      rw [h1, ← app_perm hw, ← swapPairs v p q r s]; rfl
    exact (funext fun i => congrArg (!·) (congrFun h2 i)).trans (app_not _ _ _ _ _)
  simp only [e]
  exact ⟨fun h p q r s v => h v p q r s, fun h v p q r s => h p q r s v⟩

lemma card_twGensD {w : Word} (hw : WOk 6 w) (hi : ∀ v : Fin 6 → Bool, (v ∘ wPerm 6 w) ∘ wPerm 6 w = v) :
    Nat.card {f : Dedekind.D 10 // ∀ g ∈ twGensD w, gEl 10 g • f = f} =
      Nat.card {g : (Fin 4 → Bool) →o Lw [] // Inv4 g ∧ TwD (tD w) g} := by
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
  have hfix : ∀ f : Dedekind.D 10, (∀ g ∈ twGensD w, gEl 10 g • f = f) ↔
      ∃ hg : ∀ u, splitEquiv 6 f u ∈ Lw [], Inv4 (liftA (Lw []) ⟨splitEquiv 6 f, hg⟩) ∧ TwD (tD w) (liftA (Lw []) ⟨splitEquiv 6 f, hg⟩) := by
    intro f
    unfold twGensD
    rw [List.forall_mem_cons, fix_grid (by simp), fix_twD hw]
    constructor
    · rintro ⟨h3, h5, h4, h6⟩
      exact ⟨h5, ⟨fun p q r s => Subtype.ext (h4 p q r s), fun p q r s => Subtype.ext (h6 p q r s)⟩,
        fun p q r s => (flip ⟨_, h5 _⟩ ⟨_, h5 _⟩).1 (h3 p q r s)⟩
    · rintro ⟨h5, ⟨h4, h6⟩, h3⟩
      exact ⟨fun p q r s => (flip ⟨_, h5 _⟩ ⟨_, h5 _⟩).2 (h3 p q r s), h5,
        fun p q r s => congrArg Subtype.val (h4 p q r s), fun p q r s => congrArg Subtype.val (h6 p q r s)⟩
  exact Nat.card_congr
    (((splitEquiv 6).subtypeEquiv (q := fun k => ∃ hg : ∀ u, k u ∈ Lw [], Inv4 (liftA (Lw []) ⟨k, hg⟩) ∧
        TwD (tD w) (liftA (Lw []) ⟨k, hg⟩)) hfix).trans
      ((Equiv.subtypeSubtypeEquivSubtypeExists _ (fun k => Inv4 (liftA (Lw []) k) ∧ TwD (tD w) (liftA (Lw []) k))).symm.trans
        ((liftA (Lw [])).subtypeEquiv fun _ => Iff.rfl)))

lemma fixD_iff {N N6 : ℕ} {D : Array UInt64} {H : Array ℕ} (h : pairOk N N6 D H = true) {w : Word} (hw : WOk 6 w)
    (hi : ∀ v : Fin 6 → Bool, (v ∘ wPerm 6 w) ∘ wPerm 6 w = v) {i j : ℕ} (hi' : i < N) (hj : j < N) (hv : val6 D i j = true) :
    fixD D w i j = true ↔ tD w (ψ6 D i j) = ψ6 D i j := by
  have hx : ∀ x < 64, enc (fun i => !dec 6 x (wPerm 6 w i)) = wP w x ^^^ 63 := by
    intro x hx
    have h1 : (fun i => !dec 6 x (wPerm 6 w i)) = dec 6 (negP 6 true (wP w x)) := by
      rw [dec_neg, dec_wP hw]; funext i; simp
    rw [h1]
    exact enc_dec (negP_lt (n := 6) (wP_lt (n := 6) hw hx))
  simp only [fixD, List.all_eq_true, List.mem_range, beq_iff_eq]
  constructor
  · intro h1
    refine Subtype.ext (OrderHom.ext _ _ (funext fun v => ?_))
    have h2 := h1 (enc v) (enc_lt v)
    have h3 := hx (enc v) (enc_lt v)
    rw [dec_enc] at h3
    rw [tD_apply, ψ6_apply h hi' hj hv, ψ6_apply h hi' hj hv, h3]
    exact (congrArg (!·) h2).trans (Bool.not_not _)
  · intro h1 x hx'
    have h2 : (tD w (ψ6 D i j)).1 (dec 6 x) = (ψ6 D i j).1 (dec 6 x) := congrArg (fun z : Lw [] => z.1 (dec 6 x)) h1
    rw [tD_apply, ψ6_apply h hi' hj hv, ψ6_apply h hi' hj hv, hx x hx', enc_dec hx'] at h2
    rw [← h2, Bool.not_not]; rfl

/-- **Two swaps exchanged with a twist and duality, modulo 256.** -/
theorem card_bigTwD {w : Word} {sy : List Word} {N N6 v : ℕ} (h : bigTwD w sy N N6 = some v)
    (hN : Nat.card {f : Dedekind.D 6 // ∀ g ∈ wg [], gEl 6 g • f = f} = N6) :
    Nat.card {f : Dedekind.D 10 // ∀ g ∈ twGensD w, gEl 10 g • f = f} ≡ v [MOD 256] := by
  classical
  unfold bigTwD at h
  simp only at h
  generalize mkD5 = D at h
  generalize mkH D = H at h
  generalize mkRedF D.size (sy.map (act5 D H)) = Rd at h
  generalize revSt (mkSteps D H) = su at h
  split_ifs at h with hl
  simp only [Bool.and_eq_true] at hl
  obtain ⟨⟨⟨⟨⟨hp, hw⟩, hi⟩, hy⟩, hR⟩, hsu⟩ := hl
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at hi hy
  simp only [Option.some.injEq] at h
  rw [wordOk_iff] at hw
  have hinv := invol hw hi
  have hs := (pairOk_spec hp).1
  rw [card_twGensD hw hinv, count_dual (tD w) (tD_invol hinv) (tD_anti w), ← h]
  have R := prep hp hN
  have R' := prep' hp hN
  have hf : ∀ i < D.size, ∀ j < D.size, val6 D i j = true → (fixD D w i j = true ↔ tD w (ψ6 D i j) = ψ6 D i j) :=
    fun i hi j hj hv => fixD_iff hp hw hinv (hs ▸ hi) (hs ▸ hj) hv
  have hF : ∀ j < D.size, ∀ i < D.size, bget (fixDT D w)[j]! i =
      @ite _ (val6 D i j = true ∧ fixD D w i j = true) (Classical.propDecidable _) 1 0 := by
    intro j hj i hi
    unfold fixDT
    rw [parr_get _ hj, bget_brow _ hi]
    simp only [Bool.and_eq_true]
    split_ifs <;> rfl
  have h1 : ∀ j < D.size, ∀ i < D.size, bget (fixDT D w)[j]! i ≡
      (if val6 D i j = true then (fun z => @ite ℕ (tD w z = z) (Classical.propDecidable _) 1 0) (ψ6 D i j) else 0) [MOD 256] := by
    intro j hj i hi
    rw [hF j hj i hi]
    by_cases h : val6 D i j = true
    · simp only [h, true_and, if_true, hf i hi j hj h]; congr
    · simp only [h]; simp; rfl
  have h2 : ∀ j < D.size, ∀ i < D.size, val6 D i j = true →
      ∑ j' ∈ range D.size, (if leB false D[j']! D[j]! = true then
        ∑ i' ∈ range D.size, (if leB false D[i']! D[i]! = true then (if val6 D i' j' = true then
          (fun z => @ite ℕ (tD w z = z) (Classical.propDecidable _) 1 0) (ψ6 D i' j') else 0) else 0) else 0) = SS (tD w) (ψ6 D i j) :=
    fun j hj i hi hv => (R'.below (fun z => @ite ℕ (tD w (OrderDual.ofDual z) = OrderDual.ofDual z) (Classical.propDecidable _) 1 0) hi hj hv).trans rfl
  have hS := maskT_get (D := D) (g := fun i j => SS (tD w) (ψ6 D i j)) fun j hj i hi hv =>
    (zetaS_get hsu h1 hi hj).trans (congrArg (· % 256) (h2 j hj i hi hv))
  refine Nat.ModEq.trans (Nat.ModEq.symm ?_) (Nat.mod_modEq _ _).symm
  refine (pairSum_modEq (G := fun i j => DD (tD w) (ψ6 D i j)) hR hF ?_ ?_ ?_).trans (congrArg (· % 256) ?_)
  · intro s hs' i hi
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hs'
    rw [hs] at hi ⊢
    exact (act5_spec hp (hy u hu) hinv hw).1 i hi
  · intro s hs' i hi j hj
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hs'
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
    rw [hs] at hi hj
    constructor
    · rw [k2 i hi j hj]
      refine and_congr_right fun hv => ?_
      rw [fixD_iff hp hw hinv hi hj hv, fixD_iff hp hw hinv (k1 i hi) (k1 j hj) (by rw [k2 i hi j hj, hv]), k4 i hi j hj hv, k6,
        ρ.injective.eq_iff]
    · rintro ⟨hv, -⟩
      show DD _ (ψ6 D _ _) = DD _ (ψ6 D i j)
      rw [k4 i hi j hj hv, DD_iso ρ k6]
  · rintro i hi j hj ⟨hv, -⟩
    exact dualIn_modEq R hS hi hj hv
  · refine Eq.trans ?_ (R.sum fun c => @ite ℕ (tD w c = c) (Classical.propDecidable _) (DD (tD w) c) 0).symm
    refine sum_congr rfl fun j hj => sum_congr rfl fun i hi => ?_
    by_cases hv : val6 D i j = true
    · simp only [hv, true_and, if_true, hf i (mem_range.1 hi) j (mem_range.1 hj) hv]
      congr
    · simp [hv]

theorem card_bigTwD128 {w : Word} {sy : List Word} {N N6 v : ℕ} (h : (bigTwD w sy N N6).map (· % 128) = some v)
    (hN : Nat.card {f : Dedekind.D 6 // ∀ g ∈ wg [], gEl 6 g • f = f} = N6) :
    Nat.card {f : Dedekind.D 10 // ∀ g ∈ twGensD w, gEl 10 g • f = f} ≡ v [MOD 128] := by
  obtain ⟨u, h1, rfl⟩ := Option.map_eq_some_iff.1 h
  exact ((card_bigTwD h1 hN).of_dvd (by norm_num)).trans (Nat.mod_modEq _ _).symm

end Dedekind.Collapse
