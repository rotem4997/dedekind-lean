import Dedekind.FoldLink
import DedekindTwo.Two

/-!
# Fixed points of groups that flip two pairs of variables, each flip with a twist on the other six variables

`g : B⁴ → L` monotone with `g (q,p,r,s) = σ (g (p,q,r,s))` and `g (p,q,s,r) = τ (g (p,q,r,s))` for two commuting
involutions.  Given `m = g (1,0,1,0)`, `p = g (1,1,0,0)`, `q = g (0,0,1,1)`, the lower and the upper values are independent.
-/

namespace Dedekind.Collapse

open Finset Dedekind.Gram Dedekind.Grid Dedekind.Fold

section
variable {L : Type*} [Lattice L]

def Tw2 (σ τ : L → L) (g : (Fin 4 → Bool) →o L) : Prop :=
  (∀ p q r s, g (vt q p r s) = σ (g (vt p q r s))) ∧ ∀ p q r s, g (vt p q s r) = τ (g (vt p q r s))

/-- the lower values, or in the reversed order the upper ones -/
abbrev Lo (S0 S1 S2 : L → Prop) (u v : L) : Type _ :=
  Σ x : {x : L // S0 x}, {c : L // S1 c ∧ x.1 ≤ c ∧ c ≤ u} × {d : L // S2 d ∧ x.1 ≤ d ∧ d ≤ v}

abbrev Up (S0 S1 S2 : L → Prop) (u v : L) : Type _ :=
  Σ y : {y : L // S0 y}, {c : L // S1 c ∧ c ≤ y.1 ∧ u ≤ c} × {d : L // S2 d ∧ d ≤ y.1 ∧ v ≤ d}

abbrev T2 (σ τ : L → L) : Type _ :=
  Σ m : L, Σ p : {p : L // σ p = p ∧ τ p = p}, Σ q : {q : L // σ q = q ∧ τ q = q},
    Lo (fun x => σ x = x ∧ τ x = x) (fun c => σ c = c) (fun d => τ d = d) (m ⊓ q.1) (m ⊓ p.1) ×
    Up (fun x => σ x = x ∧ τ x = x) (fun c => σ c = c) (fun d => τ d = d) (m ⊔ p.1) (m ⊔ q.1)

def T2.val {σ τ : L → L} : T2 σ τ → Bool → Bool → Bool → Bool → L
  | ⟨_, _, _, ⟨x, _, _⟩, _⟩, false, false, false, false => x.1
  | ⟨_, _, _, ⟨_, _, d⟩, _⟩, true, false, false, false => d.1
  | ⟨_, _, _, ⟨_, _, d⟩, _⟩, false, true, false, false => σ d.1
  | ⟨_, _, _, ⟨_, c, _⟩, _⟩, false, false, true, false => c.1
  | ⟨_, _, _, ⟨_, c, _⟩, _⟩, false, false, false, true => τ c.1
  | ⟨_, p, _, _, _⟩, true, true, false, false => p.1
  | ⟨_, _, q, _, _⟩, false, false, true, true => q.1
  | ⟨m, _, _, _, _⟩, true, false, true, false => m
  | ⟨m, _, _, _, _⟩, true, false, false, true => τ m
  | ⟨m, _, _, _, _⟩, false, true, true, false => σ m
  | ⟨m, _, _, _, _⟩, false, true, false, true => σ (τ m)
  | ⟨_, _, _, _, ⟨_, c, _⟩⟩, true, true, true, false => c.1
  | ⟨_, _, _, _, ⟨_, c, _⟩⟩, true, true, false, true => τ c.1
  | ⟨_, _, _, _, ⟨_, _, d⟩⟩, true, false, true, true => d.1
  | ⟨_, _, _, _, ⟨_, _, d⟩⟩, false, true, true, true => σ d.1
  | ⟨_, _, _, _, ⟨y, _, _⟩⟩, true, true, true, true => y.1

lemma mono_of_step {F : Bool → Bool → Bool → Bool → L} (h1 : ∀ q r s, F false q r s ≤ F true q r s)
    (h2 : ∀ p r s, F p false r s ≤ F p true r s) (h3 : ∀ p q s, F p q false s ≤ F p q true s)
    (h4 : ∀ p q r, F p q r false ≤ F p q r true) (p q r s p' q' r' s' : Bool)
    (hp : p ≤ p') (hq : q ≤ q') (hr : r ≤ r') (hs : s ≤ s') : F p q r s ≤ F p' q' r' s' := by
  have k1 : F p q r s ≤ F p' q r s := by
    cases p <;> cases p' <;> first | exact absurd hp (by decide) | exact le_rfl | exact h1 _ _ _
  have k2 : F p' q r s ≤ F p' q' r s := by
    cases q <;> cases q' <;> first | exact absurd hq (by decide) | exact le_rfl | exact h2 _ _ _
  have k3 : F p' q' r s ≤ F p' q' r' s := by
    cases r <;> cases r' <;> first | exact absurd hr (by decide) | exact le_rfl | exact h3 _ _ _
  have k4 : F p' q' r' s ≤ F p' q' r' s' := by
    cases s <;> cases s' <;> first | exact absurd hs (by decide) | exact le_rfl | exact h4 _ _ _
  exact k1.trans (k2.trans (k3.trans k4))

variable (σ τ : L ≃o L)

lemma T2.step (hc : ∀ x, σ (τ x) = τ (σ x)) (v : T2 σ τ) :
    (∀ q r s, v.val false q r s ≤ v.val true q r s) ∧ (∀ p r s, v.val p false r s ≤ v.val p true r s) ∧
    (∀ p q s, v.val p q false s ≤ v.val p q true s) ∧ (∀ p q r, v.val p q r false ≤ v.val p q r true) := by
  obtain ⟨m, ⟨p, p1, p2⟩, ⟨q, q1, q2⟩, ⟨⟨x, x1, x2⟩, ⟨c, c1, c2, c3⟩, ⟨d, d1, d2, d3⟩⟩,
    ⟨⟨y, y1, y2⟩, ⟨c', e1, e2, e3⟩, ⟨d', f1, f2, f3⟩⟩⟩ := v
  obtain ⟨c3, c4⟩ := le_inf_iff.1 c3
  obtain ⟨d3, d4⟩ := le_inf_iff.1 d3
  obtain ⟨e3, e4⟩ := sup_le_iff.1 e3
  obtain ⟨f3, f4⟩ := sup_le_iff.1 f3
  simp only at *
  have S : ∀ {a b : L}, a ≤ b → σ a ≤ σ b := fun h => σ.monotone h
  have T : ∀ {a b : L}, a ≤ b → τ a ≤ τ b := fun h => τ.monotone h
  have c5 := S c3; have c6 := T c3; have c7 := S (T c3); have c8 := T c2; have c9 := T c4
  have d5 := S d3; have d6 := T d3; have d7 := S (T d3); have d8 := S d2; have d9 := S d4
  have e5 := S e3; have e6 := T e3; have e7 := S (T e3); have e8 := T e2; have e9 := T e4
  have f5 := S f3; have f6 := T f3; have f7 := S (T f3); have f8 := S f2; have f9 := S f4
  have hc1 : σ (τ c) = τ c := by rw [hc, c1]
  have hc2 : σ (τ c') = τ c' := by rw [hc, e1]
  simp only [p1, p2, q1, q2, x1, x2, y1, y2, c1, d1, e1, f1, hc1, hc2] at c5 c6 c7 c8 c9 d5 d6 d7 d8 d9 e5 e6 e7 e8 e9 f5 f6 f7 f8 f9
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro (_ | _) (_ | _) (_ | _) <;> assumption

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 1000000 in
/-- the twisted maps, by free data -/
def tw2Equiv (hσ : ∀ x, σ (σ x) = x) (hτ : ∀ x, τ (τ x) = x) (hc : ∀ x, σ (τ x) = τ (σ x)) :
    {g : (Fin 4 → Bool) →o L // Tw2 σ τ g} ≃ T2 σ τ where
  toFun g :=
    have m : ∀ {p q r s p' q' r' s' : Bool}, p ≤ p' → q ≤ q' → r ≤ r' → s ≤ s' →
        g.1 (vt p q r s) ≤ g.1 (vt p' q' r' s') := fun a b c d => g.1.monotone (vt_le a b c d)
    ⟨g.1 (vt true false true false),
     ⟨g.1 (vt true true false false), (g.2.1 _ _ _ _).symm, (g.2.2 _ _ _ _).symm⟩,
     ⟨g.1 (vt false false true true), (g.2.1 _ _ _ _).symm, (g.2.2 _ _ _ _).symm⟩,
     ⟨⟨g.1 (vt false false false false), (g.2.1 _ _ _ _).symm, (g.2.2 _ _ _ _).symm⟩,
      ⟨g.1 (vt false false true false), (g.2.1 _ _ _ _).symm, by apply m <;> decide,
        by refine le_inf ?_ ?_ <;> apply m <;> decide⟩,
      ⟨g.1 (vt true false false false), (g.2.2 _ _ _ _).symm, by apply m <;> decide,
        by refine le_inf ?_ ?_ <;> apply m <;> decide⟩⟩,
     ⟨⟨g.1 (vt true true true true), (g.2.1 _ _ _ _).symm, (g.2.2 _ _ _ _).symm⟩,
      ⟨g.1 (vt true true true false), (g.2.1 _ _ _ _).symm, by apply m <;> decide,
        by refine sup_le ?_ ?_ <;> apply m <;> decide⟩,
      ⟨g.1 (vt true false true true), (g.2.2 _ _ _ _).symm, by apply m <;> decide,
        by refine sup_le ?_ ?_ <;> apply m <;> decide⟩⟩⟩
  invFun v := ⟨⟨fun u => v.val (u 0) (u 1) (u 2) (u 3), fun u u' h =>
      mono_of_step (T2.step σ τ hc v).1 (T2.step σ τ hc v).2.1 (T2.step σ τ hc v).2.2.1 (T2.step σ τ hc v).2.2.2
        _ _ _ _ _ _ _ _ (h 0) (h 1) (h 2) (h 3)⟩, by
    obtain ⟨m, ⟨p, p1, p2⟩, ⟨q, q1, q2⟩, ⟨⟨x, x1, x2⟩, ⟨c, c1, c2, c3⟩, ⟨d, d1, d2, d3⟩⟩,
      ⟨⟨y, y1, y2⟩, ⟨c', e1, e2, e3⟩, ⟨d', f1, f2, f3⟩⟩⟩ := v
    have k1 : τ (σ d) = σ d := by rw [← hc, d1]
    have k2 : τ (σ d') = σ d' := by rw [← hc, f1]
    constructor
    · intro p q r s
      show T2.val _ q p r s = σ (T2.val _ p q r s)
      cases p <;> cases q <;> cases r <;> cases s <;>
        simp only [T2.val, hσ, hc, p1, p2, q1, q2, x1, x2, c1, d1, y1, y2, e1, f1]
    · intro p q r s
      show T2.val _ p q s r = τ (T2.val _ p q r s)
      cases p <;> cases q <;> cases r <;> cases s <;>
        simp only [T2.val, hτ, hc, k1, k2, p1, p2, q1, q2, x1, x2, c1, d1, y1, y2, e1, f1]⟩
  left_inv g := by
    apply Subtype.ext; apply OrderHom.ext; funext u
    rw [← vt_eta u]
    generalize u 0 = p; generalize u 1 = q; generalize u 2 = r; generalize u 3 = s
    show T2.val _ p q r s = _
    have h1 := g.2.1
    have h2 := g.2.2
    cases p <;> cases q <;> cases r <;> cases s
    · rfl
    · exact (h2 false false true false).symm
    · rfl
    · rfl
    · exact (h1 true false false false).symm
    · exact ((h1 true false false true).trans (congrArg σ (h2 true false true false))).symm
    · exact (h1 true false true false).symm
    · exact (h1 true false true true).symm
    · rfl
    · exact (h2 true false true false).symm
    · rfl
    · rfl
    · rfl
    · exact (h2 true true true false).symm
    · rfl
    · rfl
  right_inv v := rfl

end

/-! ### The sums -/

section
variable {L : Type*} [Lattice L] [Fintype L]

open Classical in
/-- the number of elements with `S` between `x` and `u` -/
noncomputable def bS (S : L → Prop) (x u : L) : ℕ := ∑ c : L, if S c ∧ x ≤ c ∧ c ≤ u then 1 else 0

open Classical in
noncomputable def AA (S0 S1 S2 : L → Prop) (u v : L) : ℕ := ∑ x : L, if S0 x then bS S1 x u * bS S2 x v else 0

lemma card_bS (S : L → Prop) (x u : L) : Nat.card {c : L // S c ∧ x ≤ c ∧ c ≤ u} = bS S x u := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, card_filter]; rfl

lemma card_Lo (S0 S1 S2 : L → Prop) (u v : L) : Nat.card (Lo S0 S1 S2 u v) = AA S0 S1 S2 u v := by
  classical
  rw [Nat.card_sigma]
  simp only [Nat.card_prod, card_bS]
  exact sum_sub S0 (fun x => bS S1 x u * bS S2 x v)

lemma card_Up (S0 S1 S2 : L → Prop) (u v : L) :
    Nat.card (Up S0 S1 S2 u v) = AA (L := Lᵒᵈ) S0 S2 S1 (OrderDual.toDual v) (OrderDual.toDual u) := by
  classical
  exact (Nat.card_congr (Equiv.sigmaCongrRight fun y => Equiv.prodComm _ _)).trans
    (card_Lo (L := Lᵒᵈ) S0 S2 S1 (OrderDual.toDual v) (OrderDual.toDual u))

open Classical in
/-- **Maps from `B⁴` with two commuting twists.** -/
theorem count_two (σ τ : L ≃o L) (hσ : ∀ x, σ (σ x) = x) (hτ : ∀ x, τ (τ x) = x) (hc : ∀ x, σ (τ x) = τ (σ x)) :
    Nat.card {g : (Fin 4 → Bool) →o L // Tw2 σ τ g} = ∑ m : L, ∑ q : L, if σ q = q ∧ τ q = q then
      ∑ p : L, if σ p = p ∧ τ p = p then
        AA (fun x => σ x = x ∧ τ x = x) (fun c => σ c = c) (fun d => τ d = d) (m ⊓ q) (m ⊓ p) *
        AA (L := Lᵒᵈ) (fun x => σ x = x ∧ τ x = x) (fun d => τ d = d) (fun c => σ c = c)
          (OrderDual.toDual (m ⊔ q)) (OrderDual.toDual (m ⊔ p)) else 0 else 0 := by
  rw [Nat.card_congr (tw2Equiv σ τ hσ hτ hc), Nat.card_sigma]
  refine sum_congr rfl fun m _ => ?_
  have h : ∀ p : {p : L // σ p = p ∧ τ p = p}, Nat.card (Σ q : {q : L // σ q = q ∧ τ q = q},
      Lo (fun x => σ x = x ∧ τ x = x) (fun c => σ c = c) (fun d => τ d = d) (m ⊓ q.1) (m ⊓ p.1) ×
      Up (fun x => σ x = x ∧ τ x = x) (fun c => σ c = c) (fun d => τ d = d) (m ⊔ p.1) (m ⊔ q.1)) = _ := fun p => Nat.card_sigma
  rw [Nat.card_sigma, sum_congr rfl fun p _ => h p, sum_comm, ← sum_sub (fun q => σ q = q ∧ τ q = q)]
  refine sum_congr rfl fun q _ => ?_
  refine Eq.trans ?_ (sum_sub (fun p => σ p = p ∧ τ p = p) _)
  exact sum_congr rfl fun p _ => by rw [Nat.card_prod, card_Lo, card_Up]; rfl

/-- only the invariant part of the bounds matters -/
lemma AA_core {S0 S1 S2 : L → Prop} {u v u' v' : L} (h1 : ∀ c, S1 c → (c ≤ u ↔ c ≤ u')) (h2 : ∀ c, S2 c → (c ≤ v ↔ c ≤ v')) :
    AA S0 S1 S2 u v = AA S0 S1 S2 u' v' := by
  classical
  have : ∀ {S : L → Prop} {u u' : L}, (∀ c, S c → (c ≤ u ↔ c ≤ u')) → ∀ x, bS S x u = bS S x u' := by
    intro S u u' h x
    refine sum_congr rfl fun c _ => if_congr ?_ rfl rfl
    exact and_congr_right fun hc => and_congr_right fun _ => h c hc
  unfold AA
  simp only [this h1, this h2]

/-! ### The tables -/

variable {b : Bool} {D : Array UInt64} {H : Array ℕ} {φ : ℕ → L}

lemma sel_sum (N : ℕ) (P : ℕ → Bool) (F : ℕ → ℕ) :
    ∑ t ∈ range (sel N P).size, F (sel N P)[t]! = ∑ i ∈ range N, if P i = true then F i else 0 := filter_sum N P F

lemma sel_get {N : ℕ} {P : ℕ → Bool} {t : ℕ} (h : t < (sel N P).size) : (sel N P)[t]! < N ∧ P (sel N P)[t]! = true := by
  have : (sel N P)[t]! ∈ sel N P := by rw [getElem!_pos (sel N P) t h]; exact Array.getElem_mem h
  simpa [sel] using this

lemma sel_ex {N : ℕ} {P : ℕ → Bool} {i : ℕ} (hi : i < N) (h : P i = true) : ∃ t < (sel N P).size, (sel N P)[t]! = i := by
  have : i ∈ sel N P := by simpa [sel] using ⟨hi, h⟩
  obtain ⟨t, ht, e⟩ := Array.mem_iff_getElem.1 this
  exact ⟨t, ht, by rw [getElem!_pos (sel N P) t ht, e]⟩

lemma itab_get (R : MRep b D H φ) {P0 P : ℕ → Bool} {S : L → Prop} (hP : ∀ i < D.size, P i = true ↔ S (φ i))
    {k t : ℕ} (hk : k < (sel D.size P).size) (ht : t < (sel D.size P0).size) :
    bget (itab b D (sel D.size P0) (sel D.size P))[k]! t ≡ bS S (φ (sel D.size P0)[t]!) (φ (sel D.size P)[k]!) [MOD 256] := by
  classical
  have hu := (sel_get hk).1
  have hx := (sel_get ht).1
  unfold itab
  simp only
  rw [parr_get _ hk, bget_brow _ ht]
  refine (Nat.mod_modEq _ _).trans ?_
  generalize (sel D.size P)[k]! = u at hu ⊢
  generalize (sel D.size P0)[t]! = x at hx ⊢
  have e : (if leB b D[x]! D[u]! = true then bS S (φ x) (φ u) else 0) = bS S (φ x) (φ u) := by
    split_ifs with h
    · rfl
    · refine (sum_eq_zero fun c _ => if_neg ?_).symm
      rintro ⟨_, h1, h2⟩
      exact h ((R.hle x hx u hu).2 (h1.trans h2))
  rw [← e]
  refine congrArg (· % 256) (if_congr Iff.rfl ?_ rfl)
  rw [cntLoop_eq, zero_add, Array.size_map]
  have : ∀ t ∈ range (sel (sel D.size P).size fun c => leB b D[(sel D.size P)[c]!]! D[u]!).size,
      (if leB (!b) ((sel (sel D.size P).size fun c => leB b D[(sel D.size P)[c]!]! D[u]!).map
        fun c => D[(sel D.size P)[c]!]!)[0 + t]! D[x]! = true then 1 else 0) =
      (fun c => if leB (!b) D[(sel D.size P)[c]!]! D[x]! = true then 1 else 0)
        (sel (sel D.size P).size fun c => leB b D[(sel D.size P)[c]!]! D[u]!)[t]! := by
    intro t ht
    rw [zero_add, map_get _ _ (mem_range.1 ht)]
  rw [sum_congr rfl this]
  refine (sel_sum (sel D.size P).size (fun c => leB b D[(sel D.size P)[c]!]! D[u]!)
    fun c => if leB (!b) D[(sel D.size P)[c]!]! D[x]! = true then 1 else 0).trans ?_
  refine (sel_sum D.size P fun c => if leB b D[c]! D[u]! = true then if leB (!b) D[c]! D[x]! = true then 1 else 0 else 0).trans ?_
  rw [bS, R.sum]
  refine sum_congr rfl fun c hc => ?_
  have hc := mem_range.1 hc
  have e : leB (!b) D[c]! D[x]! = leB b D[x]! D[c]! := by
    cases b <;> simp [leB, UInt64.and_comm]
  simp only [e, hP c hc, R.hle c hc u hu, R.hle x hx c hc]
  by_cases a1 : S (φ c) <;> by_cases a2 : φ x ≤ φ c <;> by_cases a3 : φ c ≤ φ u <;> simp [a1, a2, a3]

lemma stab_get (R : MRep b D H φ) {P0 P1 P2 : ℕ → Bool} {S0 S1 S2 : L → Prop} (h0 : ∀ i < D.size, P0 i = true ↔ S0 (φ i))
    (h1 : ∀ i < D.size, P1 i = true ↔ S1 (φ i)) (h2 : ∀ i < D.size, P2 i = true ↔ S2 (φ i))
    {i j : ℕ} (hi : i < (sel D.size P1).size) (hj : j < (sel D.size P2).size) :
    bget (stab b D (sel D.size P0) (sel D.size P1) (sel D.size P2))[i]! j ≡
      AA S0 S1 S2 (φ (sel D.size P1)[i]!) (φ (sel D.size P2)[j]!) [MOD 256] := by
  classical
  have hu := (sel_get hi).1
  unfold stab
  simp only
  rw [parr_get _ hi, bget_brow _ hj]
  refine (Nat.mod_modEq _ _).trans ?_
  rw [dotLoop_eq, zero_add]
  simp only [zero_add]
  rw [sel_sum _ _ fun t => bget (itab b D (sel D.size P0) (sel D.size P1))[i]! t * bget (itab b D (sel D.size P0) (sel D.size P2))[j]! t]
  have e : AA S0 S1 S2 (φ (sel D.size P1)[i]!) (φ (sel D.size P2)[j]!) = ∑ t ∈ range (sel D.size P0).size,
      bS S1 (φ (sel D.size P0)[t]!) (φ (sel D.size P1)[i]!) * bS S2 (φ (sel D.size P0)[t]!) (φ (sel D.size P2)[j]!) := by
    rw [sel_sum _ _ fun x => bS S1 (φ x) (φ (sel D.size P1)[i]!) * bS S2 (φ x) (φ (sel D.size P2)[j]!), AA, R.sum]
    refine sum_congr rfl fun x hx => ?_
    simp only [h0 x (mem_range.1 hx)]
  rw [e]
  refine sum_modEq fun t ht => ?_
  have ht := mem_range.1 ht
  split_ifs with h
  · exact (itab_get R h1 hi ht).mul (itab_get R h2 hj ht)
  · have : bS S1 (φ (sel D.size P0)[t]!) (φ (sel D.size P1)[i]!) = 0 := by
      refine sum_eq_zero fun c _ => if_neg ?_
      rintro ⟨_, a1, a2⟩
      exact h ((R.hle _ (sel_get ht).1 _ hu).2 (a1.trans a2))
    rw [this, zero_mul]

lemma ixOk_get {f ix : Array ℕ} (h : ixOk f ix = true) {k : ℕ} (hk : k < f.size) : ix[f[k]!]! = k := by
  simp only [ixOk, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  exact h k hk

theorem twoSum_modEq (R : MRep true D H φ) (R' : MRep (L := Lᵒᵈ) false D H fun i => OrderDual.toDual (φ i))
    (σ τ : L ≃o L) (hσ : ∀ x, σ (σ x) = x) (hτ : ∀ x, τ (τ x) = x) (hc : ∀ x, σ (τ x) = τ (σ x))
    {sg tg ix1 ix2 : Array ℕ} (hs : ∀ i < D.size, sg[i]! < D.size) (hs' : ∀ i < D.size, φ sg[i]! = σ (φ i))
    (ht : ∀ i < D.size, tg[i]! < D.size) (ht' : ∀ i < D.size, φ tg[i]! = τ (φ i))
    (h1 : ixOk (fixd D.size sg) ix1 = true) (h2 : ixOk (fixd D.size tg) ix2 = true) :
    twoSum D H sg tg (sel D.size fun i => sg[i]! == i && tg[i]! == i) ix1 ix2
      (stab true D (sel D.size fun i => sg[i]! == i && tg[i]! == i) (fixd D.size sg) (fixd D.size tg))
      (stab false D (sel D.size fun i => sg[i]! == i && tg[i]! == i) (fixd D.size tg) (fixd D.size sg)) ≡
    Nat.card {g : (Fin 4 → Bool) →o L // Tw2 σ τ g} [MOD 256] := by
  classical
  have fx : ∀ {s : Array ℕ} {ρ : L ≃o L}, (∀ i < D.size, s[i]! < D.size) → (∀ i < D.size, φ s[i]! = ρ (φ i)) →
      ∀ i < D.size, (s[i]! == i) = true ↔ ρ (φ i) = φ i := by
    intro s ρ h h' i hi
    rw [beq_iff_eq, ← h' i hi]
    exact ⟨fun h => by rw [h], fun he => R.bij.injOn (by simpa using h i hi) (by simpa using hi) he⟩
  have g1 := fx hs hs'
  have g2 := fx ht ht'
  have g0 : ∀ i < D.size, (sg[i]! == i && tg[i]! == i) = true ↔ σ (φ i) = φ i ∧ τ (φ i) = φ i := fun i hi => by
    rw [Bool.and_eq_true, g1 i hi, g2 i hi]
  -- an invariant element is found in the list of invariant elements
  have loc : ∀ {s ix : Array ℕ} {ρ : L ≃o L}, (∀ i < D.size, (s[i]! == i) = true ↔ ρ (φ i) = φ i) →
      ixOk (fixd D.size s) ix = true → ∀ i < D.size, ρ (φ i) = φ i →
      ix[i]! < (sel D.size fun i => s[i]! == i).size ∧ (sel D.size fun i => s[i]! == i)[ix[i]!]! = i := by
    intro s ix ρ g h i hi hf
    obtain ⟨t, h3, h4⟩ := sel_ex (P := fun i => s[i]! == i) hi ((g i hi).2 hf)
    have := ixOk_get (f := sel D.size fun i => s[i]! == i) h h3
    rw [h4] at this
    rw [this]; exact ⟨h3, h4⟩
  rw [count_two σ τ hσ hτ hc, R.sum]
  unfold twoSum
  simp only [psum_eq]
  refine sum_modEq fun m hm => ?_
  have hm := mem_range.1 hm
  rw [sumTo_eq, R.sum]
  have e0 : ∀ F : ℕ → ℕ, ∑ i ∈ range D.size, (if σ (φ i) = φ i ∧ τ (φ i) = φ i then F i else 0) =
      ∑ t ∈ range (sel D.size fun i => sg[i]! == i && tg[i]! == i).size, F (sel D.size fun i => sg[i]! == i && tg[i]! == i)[t]! := by
    intro F
    rw [sel_sum]
    exact sum_congr rfl fun i hi => if_congr (g0 i (mem_range.1 hi)).symm rfl rfl
  rw [e0 fun q => ∑ p : L, if σ p = p ∧ τ p = p then
        AA (fun x => σ x = x ∧ τ x = x) (fun c => σ c = c) (fun d => τ d = d) (φ m ⊓ φ q) (φ m ⊓ p) *
        AA (L := Lᵒᵈ) (fun x => σ x = x ∧ τ x = x) (fun d => τ d = d) (fun c => σ c = c)
          (OrderDual.toDual (φ m ⊔ φ q)) (OrderDual.toDual (φ m ⊔ p)) else 0]
  refine sum_modEq fun t ht0 => ?_
  have ht0 := mem_range.1 ht0
  rw [rowLoop_eq, zero_add, R.sum, e0 fun p =>
        AA (fun x => σ x = x ∧ τ x = x) (fun c => σ c = c) (fun d => τ d = d)
          (φ m ⊓ φ (sel D.size fun i => sg[i]! == i && tg[i]! == i)[t]!) (φ m ⊓ φ p) *
        AA (L := Lᵒᵈ) (fun x => σ x = x ∧ τ x = x) (fun d => τ d = d) (fun c => σ c = c)
          (OrderDual.toDual (φ m ⊔ φ (sel D.size fun i => sg[i]! == i && tg[i]! == i)[t]!)) (OrderDual.toDual (φ m ⊔ φ p))]
  refine sum_modEq fun r hr => ?_
  have hr := mem_range.1 hr
  rw [zero_add, ofFn_get _ ht0, ofFn_get _ ht0, ofFn_get _ hr, ofFn_get _ hr]
  simp only
  obtain ⟨q1, q2⟩ := sel_get ht0
  obtain ⟨p1, p2⟩ := sel_get hr
  rw [g0 _ q1] at q2
  rw [g0 _ p1] at p2
  generalize (sel D.size fun i => sg[i]! == i && tg[i]! == i)[t]! = q at q1 q2 ⊢
  generalize (sel D.size fun i => sg[i]! == i && tg[i]! == i)[r]! = p at p1 p2 ⊢
  -- the places of the four bounds
  have low : ∀ {s ix : Array ℕ} {ρ : L ≃o L}, (∀ x, ρ (ρ x) = x) → (∀ i < D.size, s[i]! < D.size) → (∀ i < D.size, φ s[i]! = ρ (φ i)) →
      ixOk (fixd D.size s) ix = true → ∀ z < D.size, ρ (φ z) = φ z → ∃ k, k = ix[posOf H (D[posOf H (D[m]! &&& D[s[m]!]!)]! &&& D[z]!)]! ∧
        k < (sel D.size fun i => s[i]! == i).size ∧ φ (sel D.size fun i => s[i]! == i)[k]! = φ m ⊓ ρ (φ m) ⊓ φ z := by
    intro s ix ρ h3 h4 h5 h6 z hz hf
    have a1 := R.mtlt m hm _ (h4 m hm)
    have a2 := R.hmt m hm _ (h4 m hm)
    have a3 := R.mtlt _ a1 z hz
    have a4 := R.hmt _ a1 z hz
    rw [a2, h5 m hm] at a4
    simp only [opB, if_true] at a1 a2 a3 a4
    obtain ⟨a5, a6⟩ := loc (fx h4 h5) h6 _ a3 (by
      rw [a4, map_inf, map_inf, h3, hf, inf_comm (ρ (φ m))])
    exact ⟨_, rfl, a5, by rw [a6, a4]⟩
  have high : ∀ {s ix : Array ℕ} {ρ : L ≃o L}, (∀ x, ρ (ρ x) = x) → (∀ i < D.size, s[i]! < D.size) → (∀ i < D.size, φ s[i]! = ρ (φ i)) →
      ixOk (fixd D.size s) ix = true → ∀ z < D.size, ρ (φ z) = φ z → ∃ k, k = ix[posOf H (D[posOf H (D[m]! ||| D[s[m]!]!)]! ||| D[z]!)]! ∧
        k < (sel D.size fun i => s[i]! == i).size ∧ φ (sel D.size fun i => s[i]! == i)[k]! = φ m ⊔ ρ (φ m) ⊔ φ z := by
    intro s ix ρ h3 h4 h5 h6 z hz hf
    have a1 := R'.mtlt m hm _ (h4 m hm)
    have a2 : φ _ = φ m ⊔ φ s[m]! := congrArg OrderDual.ofDual (R'.hmt m hm _ (h4 m hm))
    have a3 := R'.mtlt _ a1 z hz
    have a4 : φ _ = φ _ ⊔ φ z := congrArg OrderDual.ofDual (R'.hmt _ a1 z hz)
    rw [a2, h5 m hm] at a4
    simp only [opB, Bool.false_eq_true, if_false] at a1 a2 a3 a4
    obtain ⟨a5, a6⟩ := loc (fx h4 h5) h6 _ a3 (by
      rw [a4, map_sup, map_sup, h3, hf, sup_comm (ρ (φ m))])
    exact ⟨_, rfl, a5, by rw [a6, a4]⟩
  have clo : ∀ {ρ : L ≃o L} {z : L}, ∀ c, ρ c = c → (c ≤ φ m ⊓ ρ (φ m) ⊓ z ↔ c ≤ φ m ⊓ z) := by
    intro ρ z c h3
    simp only [le_inf_iff]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, by have := ρ.monotone h.1; rwa [h3] at this⟩, h.2⟩⟩
  have chi : ∀ {ρ : L ≃o L} {z : L}, ∀ c, ρ c = c → (φ m ⊔ ρ (φ m) ⊔ z ≤ c ↔ φ m ⊔ z ≤ c) := by
    intro ρ z c h3
    simp only [sup_le_iff]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, by have := ρ.monotone h.1; rwa [h3] at this⟩, h.2⟩⟩
  obtain ⟨k1, e1, l1, m1⟩ := low hσ hs hs' h1 q q1 q2.1
  obtain ⟨k2, e2, l2, m2⟩ := low hτ ht ht' h2 p p1 p2.2
  obtain ⟨k3, e3, l3, m3⟩ := high hσ hs hs' h1 p p1 p2.1
  obtain ⟨k4, e4, l4, m4⟩ := high hτ ht ht' h2 q q1 q2.2
  rw [← e1, ← e2, ← e3, ← e4]
  refine Nat.ModEq.mul ?_ ?_
  · refine (stab_get R (S0 := fun x => σ x = x ∧ τ x = x) (S1 := fun c => σ c = c) (S2 := fun d => τ d = d) g0 g1 g2 l1 l2).trans ?_
    rw [m1, m2]
    exact congrArg (· % 256) (AA_core clo clo)
  · refine (stab_get R' (S0 := fun x => σ (OrderDual.ofDual x) = x ∧ τ (OrderDual.ofDual x) = x)
      (S1 := fun d => τ (OrderDual.ofDual d) = d) (S2 := fun c => σ (OrderDual.ofDual c) = c) g0 g2 g1 l4 l3).trans ?_
    rw [m4, m3]
    exact congrArg (· % 256) (AA_core (L := Lᵒᵈ) (fun c h => chi (OrderDual.ofDual c) h) (fun c h => chi (OrderDual.ofDual c) h))

end

end Dedekind.Collapse
