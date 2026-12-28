import Dedekind.FoldLink

/-!
# Functions that are invariant under a 3-cycle of variables, twisted by a permutation of the other ones

`L` is a finite lattice, `σ` an automorphism with `σ³ = 1`, `δ` an order-reversing involution that commutes with `σ`.
Monotone maps from `{0,1}³ × {0,1}` to `L` that carry the rotation of the first three coordinates to `σ`:
the values at `100|1` and `110|0` separate the others.
-/

namespace Dedekind.Rot

open Finset Dedekind.Gram Dedekind.Grid Dedekind.Collapse

lemma mono4 {L : Type*} [Preorder L] {f : Bool → Bool → Bool → Bool → L} (h1 : ∀ q r s, f false q r s ≤ f true q r s)
    (h2 : ∀ p r s, f p false r s ≤ f p true r s) (h3 : ∀ p q s, f p q false s ≤ f p q true s)
    (h4 : ∀ p q r, f p q r false ≤ f p q r true) : Monotone fun v : Fin 4 → Bool => f (v 0) (v 1) (v 2) (v 3) := by
  have key : ∀ {g : Bool → L}, g false ≤ g true → ∀ {a b : Bool}, a ≤ b → g a ≤ g b := by
    intro g hg a b hab
    cases a <;> cases b
    · exact le_rfl
    · exact hg
    · exact absurd hab (by decide)
    · exact le_rfl
  intro v w h
  exact ((key (g := fun a => f a (v 1) (v 2) (v 3)) (h1 _ _ _) (h 0)).trans
    (key (g := fun a => f (w 0) a (v 2) (v 3)) (h2 _ _ _) (h 1))).trans
    ((key (g := fun a => f (w 0) (w 1) a (v 3)) (h3 _ _ _) (h 2)).trans
    (key (g := fun a => f (w 0) (w 1) (w 2) a) (h4 _ _ _) (h 3)))

lemma vt_le {p q r s p' q' r' s' : Bool} (h1 : p ≤ p') (h2 : q ≤ q') (h3 : r ≤ r') (h4 : s ≤ s') :
    vt p q r s ≤ vt p' q' r' s' := by
  intro i; fin_cases i
  exacts [h1, h2, h3, h4]

variable {L : Type*} [Lattice L]

/-- the rotation of the first three coordinates acts as `σ` on the values -/
def Eqv (σ : L → L) (g : (Fin 4 → Bool) →o L) : Prop := ∀ p q r s, σ (g (vt q r p s)) = g (vt p q r s)

/-- the values below the separator: `(e0, e1, u0)` -/
def AP (σ : L → L) (u y : L) (a : L × L × L) : Prop :=
  σ a.1 = a.1 ∧ σ a.2.1 = a.2.1 ∧ a.1 ≤ a.2.1 ∧ a.2.1 ≤ u ∧ a.1 ≤ a.2.2 ∧ a.2.2 ≤ y

/-- the values above the separator: `(t1, t0, v1)` -/
def BP (σ : L → L) (v z : L) (a : L × L × L) : Prop :=
  σ a.1 = a.1 ∧ σ a.2.1 = a.2.1 ∧ a.2.1 ≤ a.1 ∧ v ≤ a.2.1 ∧ a.2.2 ≤ a.1 ∧ z ≤ a.2.2

/-- the number of possibilities below the separator -/
noncomputable def A (σ : L → L) (u y : L) : ℕ := Nat.card {a : L × L × L // AP σ u y a}

def val (σ : L → L) (e u v t : Bool → L) : Bool → Bool → Bool → Bool → L
  | false, false, false, s => e s
  | true, false, false, s => u s
  | false, true, false, s => σ (u s)
  | false, false, true, s => σ (σ (u s))
  | true, true, false, s => v s
  | false, true, true, s => σ (v s)
  | true, false, true, s => σ (σ (v s))
  | true, true, true, s => t s

/-- the free data -/
abbrev Sep (σ : L ≃o L) := Σ p : L × L, {a : L × L × L // AP σ p.1 (p.1 ⊓ (p.2 ⊓ σ.symm p.2)) a} ×
  {b : L × L × L // BP σ p.2 (p.2 ⊔ (p.1 ⊔ σ p.1)) b}

def sepTo (σ : L ≃o L) (g : {g : (Fin 4 → Bool) →o L // Eqv σ g}) : Sep σ :=
  ⟨(g.1 (vt true false false true), g.1 (vt true true false false)),
    ⟨(g.1 (vt false false false false), g.1 (vt false false false true), g.1 (vt true false false false)),
      g.2 _ _ _ _, g.2 _ _ _ _, g.1.monotone (vt_le (by decide) (by decide) (by decide) (by decide)), g.1.monotone (vt_le (by decide) (by decide) (by decide) (by decide)), g.1.monotone (vt_le (by decide) (by decide) (by decide) (by decide)),
      le_inf (g.1.monotone (vt_le (by decide) (by decide) (by decide) (by decide))) (le_inf (g.1.monotone (vt_le (by decide) (by decide) (by decide) (by decide))) (by
        rw [OrderIso.le_symm_apply]
        have := g.2 false true false false
        rw [this]; exact g.1.monotone (vt_le (by decide) (by decide) (by decide) (by decide))))⟩,
    ⟨(g.1 (vt true true true true), g.1 (vt true true true false), g.1 (vt true true false true)),
      g.2 _ _ _ _, g.2 _ _ _ _, g.1.monotone (vt_le (by decide) (by decide) (by decide) (by decide)), g.1.monotone (vt_le (by decide) (by decide) (by decide) (by decide)), g.1.monotone (vt_le (by decide) (by decide) (by decide) (by decide)),
      sup_le (g.1.monotone (vt_le (by decide) (by decide) (by decide) (by decide))) (sup_le (g.1.monotone (vt_le (by decide) (by decide) (by decide) (by decide))) (by
        have := g.2 false true false true
        rw [this]; exact g.1.monotone (vt_le (by decide) (by decide) (by decide) (by decide))))⟩⟩

def ofSep {σ : L ≃o L} (d : Sep σ) : Bool → Bool → Bool → Bool → L :=
  val σ (fun s => cond s d.2.1.1.2.1 d.2.1.1.1) (fun s => cond s d.1.1 d.2.1.1.2.2) (fun s => cond s d.2.2.1.2.2 d.1.2)
    fun s => cond s d.2.2.1.1 d.2.2.1.2.1

def sepFrom (σ : L ≃o L) (h3 : ∀ x, σ (σ (σ x)) = x) (d : Sep σ) : {g : (Fin 4 → Bool) →o L // Eqv σ g} :=
  ⟨⟨fun x => ofSep d (x 0) (x 1) (x 2) (x 3), by
      obtain ⟨⟨u1, v0⟩, ⟨⟨e0, e1, u0⟩, a1, a2, a3, a4, a5, a6⟩, ⟨⟨t1, t0, v1⟩, b1, b2, b3, b4, b5, b6⟩⟩ := d
      simp only at a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6
      have a7 := a6.trans inf_le_left
      have a8 := (a6.trans inf_le_right).trans inf_le_left
      have a9 := (OrderIso.le_symm_apply σ).1 ((a6.trans inf_le_right).trans inf_le_right)
      have b7 := le_sup_left.trans b6
      have b8 := (le_sup_left.trans le_sup_right).trans b6
      have b9 := (le_sup_right.trans le_sup_right).trans b6
      have m : ∀ {x y : L}, x ≤ y → σ x ≤ σ y := fun h => σ.monotone h
      let e : Bool → L := fun s => cond s e1 e0
      let u : Bool → L := fun s => cond s u1 u0
      let v : Bool → L := fun s => cond s v1 v0
      let t : Bool → L := fun s => cond s t1 t0
      have he : ∀ s, σ (e s) = e s := by intro s; cases s; exacts [a1, a2]
      have ht : ∀ s, σ (t s) = t s := by intro s; cases s; exacts [b2, b1]
      have heu : ∀ s, e s ≤ u s := by intro s; cases s; exacts [a5, a4]
      have huv : ∀ s, u s ≤ v s := by intro s; cases s; exacts [a8, b8]
      have huv' : ∀ s, σ (u s) ≤ v s := by intro s; cases s; exacts [a9, b9]
      have hvt : ∀ s, v s ≤ t s := by intro s; cases s; exacts [b4, b5]
      have heu1 : ∀ s, e s ≤ σ (u s) := fun s => (he s).symm.le.trans (m (heu s))
      have heu2 : ∀ s, e s ≤ σ (σ (u s)) := fun s => (he s).symm.le.trans (m (heu1 s))
      have hvt1 : ∀ s, σ (v s) ≤ t s := fun s => (m (hvt s)).trans (ht s).le
      have hvt2 : ∀ s, σ (σ (v s)) ≤ t s := fun s => (m (hvt1 s)).trans (ht s).le
      have h5 : ∀ s, u s ≤ σ (σ (v s)) := fun s => (h3 (u s)).symm.le.trans (m (m (huv' s)))
      refine mono4 ?_ ?_ ?_ ?_
      · intro q r s; cases q <;> cases r
        exacts [heu s, m (m (huv s)), huv' s, hvt1 s]
      · intro p r s; cases p <;> cases r
        exacts [heu1 s, m (huv' s), huv s, hvt2 s]
      · intro p q s; cases p <;> cases q
        exacts [heu2 s, m (huv s), h5 s, hvt s]
      · intro p q r; cases p <;> cases q <;> cases r
        exacts [a3, m (m a7), m a7, m b7, a7, m (m b7), b7, b3]⟩, by
      obtain ⟨⟨u1, v0⟩, ⟨⟨e0, e1, u0⟩, a1, a2, a3, a4, a5, a6⟩, ⟨⟨t1, t0, v1⟩, b1, b2, b3, b4, b5, b6⟩⟩ := d
      intro p q r s
      cases p <;> cases q <;> cases r <;> cases s
      all_goals first | exact a1 | exact a2 | exact b1 | exact b2 | exact h3 _ | rfl⟩

lemma ofSep_sepTo (σ : L ≃o L) (g : {g : (Fin 4 → Bool) →o L // Eqv σ g}) (p q r s) :
    ofSep (sepTo σ g) p q r s = g.1 (vt p q r s) := by
  have h := g.2
  have h1 : ∀ s, σ (σ (g.1 (vt true false false s))) = g.1 (vt false false true s) := fun s =>
    (congrArg σ (h _ _ _ _)).trans (h _ _ _ _)
  have h2 : ∀ s, σ (σ (g.1 (vt true true false s))) = g.1 (vt true false true s) := fun s =>
    (congrArg σ (h _ _ _ _)).trans (h _ _ _ _)
  cases s <;> cases p <;> cases q <;> cases r
  exacts [rfl, h1 _, h _ _ _ _, h _ _ _ _, rfl, h2 _, rfl, rfl, rfl, h1 _, h _ _ _ _, h _ _ _ _, rfl, h2 _, rfl, rfl]

def sepEquiv (σ : L ≃o L) (h3 : ∀ x, σ (σ (σ x)) = x) : {g : (Fin 4 → Bool) →o L // Eqv σ g} ≃
    Sep σ where
  toFun := sepTo σ
  invFun := sepFrom σ h3
  left_inv g := by
    refine Subtype.ext (OrderHom.ext _ _ (funext fun x => ?_))
    show ofSep (sepTo σ g) (x 0) (x 1) (x 2) (x 3) = g.1 x
    rw [ofSep_sepTo, vt_eta x]
  right_inv _ := rfl

lemma B_eq {σ δ : L → L} (hδ : ∀ x, δ (δ x) = x) (ha : ∀ x y, x ≤ y → δ y ≤ δ x) (hc : ∀ x, δ (σ x) = σ (δ x)) (v z : L) :
    Nat.card {b : L × L × L // BP σ v z b} = A σ (δ v) (δ z) := by
  have ha' : ∀ {x y}, δ y ≤ δ x ↔ x ≤ y := fun {x y} => ⟨fun h => by have := ha _ _ h; rwa [hδ, hδ] at this, ha x y⟩
  have hf : ∀ {x}, σ (δ x) = δ x ↔ σ x = x := fun {x} =>
    ⟨fun h => by rw [← hc] at h; have := congrArg δ h; rwa [hδ, hδ] at this, fun h => by rw [← hc, h]⟩
  let e : L ≃ L := ⟨δ, δ, hδ, hδ⟩
  refine Nat.card_congr ((e.prodCongr (e.prodCongr e)).subtypeEquiv fun b => ?_)
  show BP σ v z b ↔ AP σ (δ v) (δ z) (δ b.1, δ b.2.1, δ b.2.2)
  simp only [BP, AP, hf, ha']

/-- `A` is invariant under automorphisms that keep the fixed elements of `σ` -/
lemma A_iso {σ : L → L} (ρ : L ≃o L) (hc : ∀ x, σ (ρ x) = ρ x ↔ σ x = x) (u y : L) : A σ (ρ u) (ρ y) = A σ u y := by
  symm
  refine Nat.card_congr ((ρ.toEquiv.prodCongr (ρ.toEquiv.prodCongr ρ.toEquiv)).subtypeEquiv fun b => ?_)
  show AP σ u y b ↔ AP σ (ρ u) (ρ y) (ρ b.1, ρ b.2.1, ρ b.2.2)
  simp only [AP, hc, ρ.le_iff_le]

/-- only the fixed elements below `u` matter -/
lemma A_key {σ : L → L} {u k : L} (hk : k ≤ u) (h : ∀ e, σ e = e → e ≤ u → e ≤ k) (y : L) : A σ u y = A σ k y := by
  refine Nat.card_congr (Equiv.subtypeEquivRight fun a => ?_)
  exact ⟨fun ⟨a1, a2, a3, a4, a5⟩ => ⟨a1, a2, a3, h _ a2 a4, a5⟩, fun ⟨a1, a2, a3, a4, a5⟩ => ⟨a1, a2, a3, a4.trans hk, a5⟩⟩

variable [Fintype L]

/-- **The count of the twisted maps as a sum over pairs.** -/
theorem count_rot (σ : L ≃o L) (h3 : ∀ x, σ (σ (σ x)) = x) {δ : L → L} (hδ : ∀ x, δ (δ x) = x)
    (ha : ∀ x y, x ≤ y → δ y ≤ δ x) (hc : ∀ x, δ (σ x) = σ (δ x)) :
    Nat.card {g : (Fin 4 → Bool) →o L // Eqv σ g} =
      ∑ u : L, ∑ x : L, A σ u (u ⊓ (δ x ⊓ σ.symm (δ x))) * A σ x (x ⊓ δ (u ⊔ σ u)) := by
  classical
  rw [Nat.card_congr (sepEquiv σ h3), Nat.card_sigma, Fintype.sum_prod_type]
  refine sum_congr rfl fun u _ => ?_
  let e : L ≃ L := ⟨δ, δ, hδ, hδ⟩
  rw [← Equiv.sum_comp e]
  refine sum_congr rfl fun x _ => ?_
  show Nat.card (_ × _) = _
  have hs : δ (δ x ⊔ (u ⊔ σ u)) = x ⊓ δ (u ⊔ σ u) := by
    apply le_antisymm
    · exact le_inf ((ha _ _ le_sup_left).trans (hδ x).le) (ha _ _ le_sup_right)
    · have := ha (δ x ⊔ (u ⊔ σ u)) (δ (x ⊓ δ (u ⊔ σ u))) (sup_le (ha _ _ inf_le_left) ((hδ _).symm.le.trans (ha _ _ inf_le_right)))
      rwa [hδ] at this
  rw [Nat.card_prod, B_eq hδ ha hc]
  show A σ u _ * A σ (δ (δ x)) (δ (δ x ⊔ (u ⊔ σ u))) = _
  rw [hs, hδ]; rfl

open Classical in
/-- `A` as three sums -/
lemma A_sum (σ : L → L) (u y : L) : A σ u y =
    ∑ w : L, if w ≤ y then ∑ e : L, (if e ≤ w then (if σ e = e then ∑ e' : L, (if e ≤ e' then
      (if σ e' = e' ∧ e' ≤ u then 1 else 0) else 0) else 0) else 0) else 0 := by
  unfold A
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, card_filter, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  conv_lhs => rw [sum_comm]; arg 2; intro e'; rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun w _ => ?_
  rw [sum_comm]
  by_cases h : w ≤ y
  · rw [if_pos h]
    refine sum_congr rfl fun e _ => ?_
    by_cases h1 : e ≤ w <;> by_cases h2 : σ e = e
    · rw [if_pos h1, if_pos h2]
      refine sum_congr rfl fun e' _ => ?_
      by_cases h3 : e ≤ e' <;> simp [AP, h, h1, h2, h3]
    all_goals simp [AP, h1, h2]
  · rw [if_neg h]
    exact sum_eq_zero fun e _ => sum_eq_zero fun e' _ => if_neg fun ha => h ha.2.2.2.2.2

/-- the inner sum -/
noncomputable def hh (σ : L ≃o L) (δ : L → L) (u : L) : ℕ :=
  ∑ x : L, A σ u (u ⊓ (δ x ⊓ σ.symm (δ x))) * A σ x (x ⊓ δ (u ⊔ σ u))

/-- the inner sum is invariant under automorphisms that commute with `σ` and `δ` -/
lemma hh_iso (σ : L ≃o L) {δ : L → L} (ρ : L ≃o L) (hs : ∀ x, σ (ρ x) = ρ (σ x)) (hd : ∀ x, δ (ρ x) = ρ (δ x)) (u : L) :
    hh σ δ (ρ u) = hh σ δ u := by
  have hf : ∀ x, σ (ρ x) = ρ x ↔ σ x = x := fun x => by rw [hs, ρ.injective.eq_iff]
  have hs' : ∀ x, σ.symm (ρ x) = ρ (σ.symm x) := fun x => by
    rw [OrderIso.symm_apply_eq, hs, OrderIso.apply_symm_apply]
  unfold hh
  rw [← ρ.toEquiv.sum_comp]
  refine sum_congr rfl fun x _ => ?_
  show A σ (ρ u) (ρ u ⊓ (δ (ρ x) ⊓ σ.symm (δ (ρ x)))) * A σ (ρ x) (ρ x ⊓ δ (ρ u ⊔ σ (ρ u))) = _
  rw [hd x, hs', hs, ← map_sup, hd, ← map_inf, ← map_inf, ← map_inf, A_iso ρ hf, A_iso ρ hf]

end Dedekind.Rot
