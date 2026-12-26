import Dedekind.GramCorrect
import DedekindGrid

/-!
# Monotone maps from `[3]²` to a finite lattice

`count_grid`: they are counted by a sum over the three middle elements `(2,0), (0,2), (1,1)`.
`grid_eq`: the compiled evaluation is that sum.
-/

namespace Dedekind.Collapse

open Finset Dedekind.Gram Dedekind.Grid

section
variable {L : Type*} [Lattice L]

/-- the nine values with their relations; `x, y` bottom and top, `a, b, c` the middle -/
structure V9 (L : Type*) [Lattice L] where
  (a b c : L)
  p : {w : L // w ≤ a ⊓ c}
  q : {w : L // w ≤ b ⊓ c}
  x : {w : L // w ≤ p.1 ⊓ q.1}
  s : {w : L // a ⊔ c ≤ w}
  t : {w : L // b ⊔ c ≤ w}
  y : {w : L // s.1 ⊔ t.1 ≤ w}

def V9.val (v : V9 L) : Bool → Bool → Bool → Bool → L
  | false, false, false, false => v.x
  | true, false, false, false => v.p
  | false, true, false, false => v.p
  | false, false, true, false => v.q
  | false, false, false, true => v.q
  | true, true, false, false => v.a
  | false, false, true, true => v.b
  | true, false, true, false => v.c
  | true, false, false, true => v.c
  | false, true, true, false => v.c
  | false, true, false, true => v.c
  | true, true, true, false => v.s
  | true, true, false, true => v.s
  | true, false, true, true => v.t
  | false, true, true, true => v.t
  | true, true, true, true => v.y

/-- the same as a tuple of sixteen values -/
def V9.to16 (v : V9 L) : V16 L :=
  have hp := le_inf_iff.1 v.p.2
  have hq := le_inf_iff.1 v.q.2
  have hx := le_inf_iff.1 v.x.2
  have hs := sup_le_iff.1 v.s.2
  have ht := sup_le_iff.1 v.t.2
  have hy := sup_le_iff.1 v.y.2
  { x := v.x, y := v.y, a := v.a, b := v.b, c := v.c, d := v.c, e := v.c, f := v.c
    p1 := ⟨v.p, hx.1, le_inf (le_inf hp.1 hp.2) hp.2⟩
    p2 := ⟨v.p, hx.1, le_inf (le_inf hp.1 hp.2) hp.2⟩
    p3 := ⟨v.q, hx.2, le_inf (le_inf hq.1 hq.2) hq.2⟩
    p4 := ⟨v.q, hx.2, le_inf (le_inf hq.1 hq.2) hq.2⟩
    t4 := ⟨v.s, sup_le (sup_le hs.1 hs.2) hs.2, hy.1⟩
    t3 := ⟨v.s, sup_le (sup_le hs.1 hs.2) hs.2, hy.1⟩
    t2 := ⟨v.t, sup_le (sup_le ht.1 ht.2) ht.2, hy.2⟩
    t1 := ⟨v.t, sup_le (sup_le ht.1 ht.2) ht.2, hy.2⟩ }

lemma V9.val_eq (v : V9 L) (p q r s : Bool) : v.to16.val p q r s = v.val p q r s := by
  cases p <;> cases q <;> cases r <;> cases s <;> rfl

lemma V9.mono (v : V9 L) (p q r s p' q' r' s' : Bool)
    (hp : p ≤ p') (hq : q ≤ q') (hr : r ≤ r') (hs : s ≤ s') : v.val p q r s ≤ v.val p' q' r' s' := by
  rw [← v.val_eq, ← v.val_eq]; exact v.to16.mono _ _ _ _ _ _ _ _ hp hq hr hs

/-- invariance under the swaps of the first two and of the last two arguments -/
def Inv4 (g : (Fin 4 → Bool) →o L) : Prop :=
  (∀ p q r s, g (vt p q r s) = g (vt q p r s)) ∧ ∀ p q r s, g (vt p q r s) = g (vt p q s r)

def gridEquiv : {g : (Fin 4 → Bool) →o L // Inv4 g} ≃ V9 L where
  toFun g :=
    have m : ∀ {p q r s p' q' r' s' : Bool}, p ≤ p' → q ≤ q' → r ≤ r' → s ≤ s' →
        g.1 (vt p q r s) ≤ g.1 (vt p' q' r' s') := fun a b c d => g.1.monotone (vt_le a b c d)
    { a := g.1 (vt true true false false)
      b := g.1 (vt false false true true)
      c := g.1 (vt true false true false)
      p := ⟨g.1 (vt true false false false), by refine le_inf ?_ ?_ <;> apply m <;> decide⟩
      q := ⟨g.1 (vt false false true false), by refine le_inf ?_ ?_ <;> apply m <;> decide⟩
      x := ⟨g.1 (vt false false false false), by refine le_inf ?_ ?_ <;> apply m <;> decide⟩
      s := ⟨g.1 (vt true true true false), by refine sup_le ?_ ?_ <;> apply m <;> decide⟩
      t := ⟨g.1 (vt true false true true), by refine sup_le ?_ ?_ <;> apply m <;> decide⟩
      y := ⟨g.1 (vt true true true true), by refine sup_le ?_ ?_ <;> apply m <;> decide⟩ }
  invFun v := ⟨⟨fun u => v.val (u 0) (u 1) (u 2) (u 3),
    fun u u' h => v.mono _ _ _ _ _ _ _ _ (h 0) (h 1) (h 2) (h 3)⟩, by
      constructor <;> intro p q r s <;> cases p <;> cases q <;> cases r <;> cases s <;> rfl⟩
  left_inv g := by
    obtain ⟨g, h1, h2⟩ := g
    apply Subtype.ext
    ext u
    show V9.val _ (u 0) (u 1) (u 2) (u 3) = g u
    conv_rhs => rw [← vt_eta u]
    cases u 0 <;> cases u 1 <;> cases u 2 <;> cases u 3 <;>
      first
      | rfl
      | exact h1 _ _ _ _
      | exact h2 _ _ _ _
      | exact (h1 _ _ _ _).trans (h2 _ _ _ _)
  right_inv v := rfl

def sig9 : V9 L ≃ Σ a : L, Σ b : L, Σ c : L,
    (Σ p : {w : L // w ≤ a ⊓ c}, Σ q : {w : L // w ≤ b ⊓ c}, {w : L // w ≤ p.1 ⊓ q.1}) ×
    (Σ s : {w : L // a ⊔ c ≤ w}, Σ t : {w : L // b ⊔ c ≤ w}, {w : L // s.1 ⊔ t.1 ≤ w}) where
  toFun v := ⟨v.a, v.b, v.c, ⟨v.p, v.q, v.x⟩, ⟨v.s, v.t, v.y⟩⟩
  invFun s := match s with
    | ⟨a, b, c, ⟨p, q, x⟩, ⟨s, t, y⟩⟩ => ⟨a, b, c, p, q, x, s, t, y⟩
  left_inv _ := rfl
  right_inv _ := rfl
end

variable {L : Type*} [Lattice L] [Fintype L]

open Classical in
/-- number of elements below `u` -/
noncomputable def dn (u : L) : ℕ := ∑ w : L, if w ≤ u then 1 else 0
open Classical in
/-- number of elements above `u` -/
noncomputable def upn (u : L) : ℕ := ∑ w : L, if u ≤ w then 1 else 0
open Classical in
noncomputable def FF (u v : L) : ℕ := ∑ q : L, if q ≤ v then (∑ p : L, if p ≤ u then dn (p ⊓ q) else 0) else 0
open Classical in
noncomputable def GG (u v : L) : ℕ := ∑ q : L, if v ≤ q then (∑ p : L, if u ≤ p then upn (p ⊔ q) else 0) else 0

omit [Lattice L] in
lemma sum_sub (P : L → Prop) [DecidablePred P] (F : L → ℕ) :
    ∑ w : {w : L // P w}, F w.1 = ∑ w : L, if P w then F w else 0 := by
  rw [← sum_filter]
  exact (sum_subtype (univ.filter P) (by simp) F).symm

/-- **Monotone maps from `[3]²`**, as maps from the 4-cube invariant under two swaps. -/
theorem count_grid : Nat.card {g : (Fin 4 → Bool) →o L // Inv4 g} =
    ∑ a : L, ∑ b : L, ∑ c : L, FF (a ⊓ c) (b ⊓ c) * GG (a ⊔ c) (b ⊔ c) := by
  classical
  rw [Nat.card_congr (gridEquiv.trans sig9)]
  rw [Nat.card_sigma]; refine sum_congr rfl fun a _ => ?_
  rw [Nat.card_sigma]; refine sum_congr rfl fun b _ => ?_
  rw [Nat.card_sigma]; refine sum_congr rfl fun c _ => ?_
  rw [Nat.card_prod]
  congr 1
  · rw [Nat.card_sigma]
    simp only [Nat.card_sigma]
    have h : ∀ u : L, Nat.card {w : L // w ≤ u} = dn u := fun u => by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype, card_filter, dn]
    simp only [h]
    rw [sum_comm]
    unfold FF
    rw [← sum_sub (fun q => q ≤ b ⊓ c) (fun q => ∑ p : L, if p ≤ a ⊓ c then dn (p ⊓ q) else 0)]
    refine sum_congr rfl fun q _ => ?_
    exact sum_sub (fun p => p ≤ a ⊓ c) (fun p => dn (p ⊓ q.1))
  · rw [Nat.card_sigma]
    simp only [Nat.card_sigma]
    have h : ∀ u : L, Nat.card {w : L // u ≤ w} = upn u := fun u => by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype, card_filter, upn]
    simp only [h]
    rw [sum_comm]
    unfold GG
    rw [← sum_sub (fun q => b ⊔ c ≤ q) (fun q => ∑ p : L, if a ⊔ c ≤ p then upn (p ⊔ q) else 0)]
    refine sum_congr rfl fun q _ => ?_
    exact sum_sub (fun p => a ⊔ c ≤ p) (fun p => upn (p ⊔ q.1))

/-! ### The compiled evaluation -/

variable {N : ℕ} {le : ℕ → ℕ → Bool} {mt jn : ℕ → ℕ → ℕ} {φ : ℕ → L} (R : Rep N le mt jn φ)

lemma div_mod_flat {i j N : ℕ} (hj : j < N) : (i * N + j) / N = i ∧ (i * N + j) % N = j := by
  constructor
  · rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hj, add_zero]
  · rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]

/-- entries of `quad`, as sums over indices -/
lemma quad_get (le : ℕ → ℕ → Bool) (mt : ℕ → ℕ → ℕ) (d : Array ℕ) {u v : ℕ} (hu : u < N) (hv : v < N) :
    (quad N le mt d)[u * N + v]! = ∑ q ∈ range N, if le q v then
      (∑ p ∈ range N, if le p u then d[mt p q]! else 0) else 0 := by
  have hlt : ∀ j < N, u * N + j < N * N := fun j hj => by nlinarith
  unfold quad
  simp only
  rw [ofFn_get _ (hlt v hv)]
  simp only [sumIf, sumTo_eq, (div_mod_flat (i := u) hv).1, (div_mod_flat (i := u) hv).2]
  refine sum_congr rfl fun q hq => ?_
  have hq := mem_range.1 hq
  rw [ofFn_get _ (hlt q hq)]
  simp only [(div_mod_flat (i := u) hq).1, (div_mod_flat (i := u) hq).2]

lemma down_get (le : ℕ → ℕ → Bool) {z : ℕ} (hz : z < N) :
    (down N le)[z]! = ∑ w ∈ range N, if le w z then 1 else 0 := by
  unfold down
  rw [ofFn_get _ hz]
  simp only [sumIf, sumTo_eq]

include R in
theorem Rep.grid_eq : grid N le mt jn = Nat.card {g : (Fin 4 → Bool) →o L // Inv4 g} := by
  classical
  have hF : ∀ u < N, ∀ v < N, (quad N le mt (down N le))[u * N + v]! = FF (φ u) (φ v) := by
    intro u hu v hv
    rw [quad_get le mt _ hu hv, FF, R.sum]
    refine sum_congr rfl fun q hq => ?_
    have hq := mem_range.1 hq
    simp only [R.hle q hq v hv]
    refine if_congr Iff.rfl ?_ rfl
    rw [R.sum]
    refine sum_congr rfl fun p hp => ?_
    have hp := mem_range.1 hp
    simp only [R.hle p hp u hu]
    refine if_congr Iff.rfl ?_ rfl
    rw [down_get le (R.mtlt _ hp _ hq), dn, R.sum, ← R.hmt _ hp _ hq]
    refine sum_congr rfl fun w hw => ?_
    simp only [R.hle w (mem_range.1 hw) _ (R.mtlt _ hp _ hq)]
  have hG : ∀ u < N, ∀ v < N, (quad N (fun i j => le j i) jn (down N fun i j => le j i))[u * N + v]! =
      GG (φ u) (φ v) := by
    intro u hu v hv
    rw [quad_get _ jn _ hu hv, GG, R.sum]
    refine sum_congr rfl fun q hq => ?_
    have hq := mem_range.1 hq
    simp only [R.hle v hv q hq]
    refine if_congr Iff.rfl ?_ rfl
    rw [R.sum]
    refine sum_congr rfl fun p hp => ?_
    have hp := mem_range.1 hp
    simp only [R.hle u hu p hp]
    refine if_congr Iff.rfl ?_ rfl
    rw [down_get _ (R.jnlt _ hp _ hq), upn, R.sum, ← R.hjn _ hp _ hq]
    refine sum_congr rfl fun w hw => ?_
    simp only [R.hle _ (R.jnlt _ hp _ hq) w (mem_range.1 hw)]
  rw [count_grid, R.sum]
  unfold grid
  simp only [sumTo_eq]
  refine sum_congr rfl fun a ha => ?_
  rw [R.sum]
  refine sum_congr rfl fun b hb => ?_
  rw [R.sum]
  refine sum_congr rfl fun c hc => ?_
  simp only [mem_range] at ha hb hc
  rw [hF _ (R.mtlt _ ha _ hc) _ (R.mtlt _ hb _ hc), hG _ (R.jnlt _ ha _ hc) _ (R.jnlt _ hb _ hc),
    R.hmt _ ha _ hc, R.hmt _ hb _ hc, R.hjn _ ha _ hc, R.hjn _ hb _ hc]

end Dedekind.Collapse
