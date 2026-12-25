import Mathlib.Order.Hom.Lattice
import Mathlib.Order.Hom.Order
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic
import Dedekind.Link

/-!
# The Gram-table formula for `M (n + 4)`

For a finite lattice `L`, the number of monotone maps from the `4`-cube to `L` is a sum over
`x, y` of a sum of products of entries of one Gram table (`card_cube4`).
The six-variable formula is Jäkel's (arXiv:2304.00895, Theorem 7).
-/

namespace Dedekind.Collapse

open Finset

variable {L : Type*} [Lattice L] [Fintype L]

open Classical in
/-- `#[u, v]` -/
noncomputable def iv (u v : L) : ℕ := (univ.filter fun w => u ≤ w ∧ w ≤ v).card

/-- the Gram entry of the intervals `[p, q]` and `[r, s]` inside `[x, y]` -/
noncomputable def Gr (x y p q r s : L) : ℕ :=
  ∑ d, (iv x (d ⊓ p) * iv (d ⊔ q) y) * (iv x (d ⊓ r) * iv (d ⊔ s) y)

/-- Jäkel's six-variable sum for the interval `[x, y]` -/
noncomputable def J (x y : L) : ℕ :=
  ∑ a : L, ∑ b : L, ∑ c : L, ∑ d : L, ∑ e : L, ∑ f : L,
    (iv x (a ⊓ c ⊓ d) * iv x (a ⊓ e ⊓ f) * iv x (b ⊓ c ⊓ e) * iv x (b ⊓ d ⊓ f)) *
    (iv (a ⊔ c ⊔ e) y * iv (a ⊔ d ⊔ f) y * iv (b ⊔ c ⊔ d) y * iv (b ⊔ e ⊔ f) y)

/-- the pair product `α_ab β_ab` of Jäkel's formula, at `(c, f)` -/
noncomputable def γ (x y a b c f : L) : ℕ :=
  ∑ d, (iv x (a ⊓ c ⊓ d) * iv (b ⊔ c ⊔ d) y) * (iv x (b ⊓ d ⊓ f) * iv (a ⊔ d ⊔ f) y)

/-- **Collapse.** All the matrix products are entries of one table. -/
theorem γ_eq_Gr (x y a b c f : L) :
    γ x y a b c f = Gr x y (a ⊓ c) (b ⊔ c) (b ⊓ f) (a ⊔ f) := by
  unfold γ Gr
  refine sum_congr rfl fun d _ => ?_
  rw [inf_comm (a ⊓ c) d, sup_comm (b ⊔ c) d, inf_comm b d, sup_comm a d, inf_assoc, sup_assoc]

/-- the collapsed four-variable sum -/
noncomputable def K (x y : L) : ℕ :=
  ∑ a : L, ∑ b : L, ∑ c : L, ∑ f : L,
    Gr x y (a ⊓ c) (b ⊔ c) (b ⊓ f) (a ⊔ f) * Gr x y (a ⊓ f) (b ⊔ f) (b ⊓ c) (a ⊔ c)

theorem J_eq_K (x y : L) : J x y = K x y := by
  unfold J K
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_
  refine ((sum_congr rfl fun d _ => sum_comm).trans sum_comm).trans ?_
  refine sum_congr rfl fun f _ => ?_
  rw [← γ_eq_Gr, ← γ_eq_Gr]
  unfold γ
  rw [sum_mul_sum]
  refine sum_congr rfl fun d _ => sum_congr rfl fun e _ => ?_
  rw [show a ⊓ f ⊓ e = a ⊓ e ⊓ f from inf_right_comm _ _ _,
    show b ⊔ f ⊔ e = b ⊔ e ⊔ f from sup_right_comm _ _ _,
    show b ⊓ e ⊓ c = b ⊓ c ⊓ e from inf_right_comm _ _ _,
    show a ⊔ e ⊔ c = a ⊔ c ⊔ e from sup_right_comm _ _ _]
  ring

/-! ### Monotone maps from the 4-cube -/

/-- the sixteen values, with the order relations between them -/
structure V16 (L : Type*) [Lattice L] where
  (x y a b c d e f : L)
  p1 : {w : L // x ≤ w ∧ w ≤ a ⊓ c ⊓ d}
  p2 : {w : L // x ≤ w ∧ w ≤ a ⊓ e ⊓ f}
  p3 : {w : L // x ≤ w ∧ w ≤ b ⊓ c ⊓ e}
  p4 : {w : L // x ≤ w ∧ w ≤ b ⊓ d ⊓ f}
  t4 : {w : L // a ⊔ c ⊔ e ≤ w ∧ w ≤ y}
  t3 : {w : L // a ⊔ d ⊔ f ≤ w ∧ w ≤ y}
  t2 : {w : L // b ⊔ c ⊔ d ≤ w ∧ w ≤ y}
  t1 : {w : L // b ⊔ e ⊔ f ≤ w ∧ w ≤ y}

def V16.val {L : Type*} [Lattice L] (v : V16 L) : Bool → Bool → Bool → Bool → L
  | false, false, false, false => v.x
  | true, false, false, false => v.p1
  | false, true, false, false => v.p2
  | false, false, true, false => v.p3
  | false, false, false, true => v.p4
  | true, true, false, false => v.a
  | false, false, true, true => v.b
  | true, false, true, false => v.c
  | true, false, false, true => v.d
  | false, true, true, false => v.e
  | false, true, false, true => v.f
  | true, true, true, false => v.t4
  | true, true, false, true => v.t3
  | true, false, true, true => v.t2
  | false, true, true, true => v.t1
  | true, true, true, true => v.y

omit [Fintype L] in
lemma V16.step (v : V16 L) : (∀ q r s, v.val false q r s ≤ v.val true q r s) ∧
    (∀ p r s, v.val p false r s ≤ v.val p true r s) ∧
    (∀ p q s, v.val p q false s ≤ v.val p q true s) ∧
    (∀ p q r, v.val p q r false ≤ v.val p q r true) := by
  obtain ⟨x, y, a, b, c, d, e, f, ⟨p1, h1⟩, ⟨p2, h2⟩, ⟨p3, h3⟩, ⟨p4, h4⟩, ⟨t4, g4⟩, ⟨t3, g3⟩,
    ⟨t2, g2⟩, ⟨t1, g1⟩⟩ := v
  simp only [le_inf_iff, sup_le_iff] at h1 h2 h3 h4 g1 g2 g3 g4
  obtain ⟨h1, ⟨h1a, h1c⟩, h1d⟩ := h1
  obtain ⟨h2, ⟨h2a, h2e⟩, h2f⟩ := h2
  obtain ⟨h3, ⟨h3b, h3c⟩, h3e⟩ := h3
  obtain ⟨h4, ⟨h4b, h4d⟩, h4f⟩ := h4
  obtain ⟨⟨⟨g4a, g4c⟩, g4e⟩, g4⟩ := g4
  obtain ⟨⟨⟨g3a, g3d⟩, g3f⟩, g3⟩ := g3
  obtain ⟨⟨⟨g2b, g2c⟩, g2d⟩, g2⟩ := g2
  obtain ⟨⟨⟨g1b, g1e⟩, g1f⟩, g1⟩ := g1
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro (_ | _) (_ | _) (_ | _) <;> assumption

omit [Fintype L] in
lemma V16.mono (v : V16 L) (p q r s p' q' r' s' : Bool)
    (hp : p ≤ p') (hq : q ≤ q') (hr : r ≤ r') (hs : s ≤ s') :
    v.val p q r s ≤ v.val p' q' r' s' := by
  obtain ⟨h1, h2, h3, h4⟩ := v.step
  have k1 : v.val p q r s ≤ v.val p' q r s := by
    cases p <;> cases p' <;> first | exact absurd hp (by decide) | exact le_rfl | exact h1 _ _ _
  have k2 : v.val p' q r s ≤ v.val p' q' r s := by
    cases q <;> cases q' <;> first | exact absurd hq (by decide) | exact le_rfl | exact h2 _ _ _
  have k3 : v.val p' q' r s ≤ v.val p' q' r' s := by
    cases r <;> cases r' <;> first | exact absurd hr (by decide) | exact le_rfl | exact h3 _ _ _
  have k4 : v.val p' q' r' s ≤ v.val p' q' r' s' := by
    cases s <;> cases s' <;> first | exact absurd hs (by decide) | exact le_rfl | exact h4 _ _ _
  exact k1.trans (k2.trans (k3.trans k4))

/-- vertex of the 4-cube -/
def vt (p q r s : Bool) : Fin 4 → Bool := ![p, q, r, s]

lemma vt_le {p q r s p' q' r' s' : Bool} (hp : p ≤ p') (hq : q ≤ q') (hr : r ≤ r') (hs : s ≤ s') :
    vt p q r s ≤ vt p' q' r' s' := by
  intro i; fin_cases i <;> simpa [vt]

lemma vt_eta (u : Fin 4 → Bool) : vt (u 0) (u 1) (u 2) (u 3) = u := by
  funext i; fin_cases i <;> rfl

/-- monotone maps from the 4-cube are such 16-tuples -/
def homEquiv : ((Fin 4 → Bool) →o L) ≃ V16 L where
  toFun g :=
    have m : ∀ {p q r s p' q' r' s' : Bool}, p ≤ p' → q ≤ q' → r ≤ r' → s ≤ s' →
        g (vt p q r s) ≤ g (vt p' q' r' s') := fun a b c d => g.monotone (vt_le a b c d)
    { x := g (vt false false false false)
      y := g (vt true true true true)
      a := g (vt true true false false)
      b := g (vt false false true true)
      c := g (vt true false true false)
      d := g (vt true false false true)
      e := g (vt false true true false)
      f := g (vt false true false true)
      p1 := ⟨g (vt true false false false), by
        refine ⟨?_, le_inf (le_inf ?_ ?_) ?_⟩ <;> apply m <;> decide⟩
      p2 := ⟨g (vt false true false false), by
        refine ⟨?_, le_inf (le_inf ?_ ?_) ?_⟩ <;> apply m <;> decide⟩
      p3 := ⟨g (vt false false true false), by
        refine ⟨?_, le_inf (le_inf ?_ ?_) ?_⟩ <;> apply m <;> decide⟩
      p4 := ⟨g (vt false false false true), by
        refine ⟨?_, le_inf (le_inf ?_ ?_) ?_⟩ <;> apply m <;> decide⟩
      t4 := ⟨g (vt true true true false), by
        refine ⟨sup_le (sup_le ?_ ?_) ?_, ?_⟩ <;> apply m <;> decide⟩
      t3 := ⟨g (vt true true false true), by
        refine ⟨sup_le (sup_le ?_ ?_) ?_, ?_⟩ <;> apply m <;> decide⟩
      t2 := ⟨g (vt true false true true), by
        refine ⟨sup_le (sup_le ?_ ?_) ?_, ?_⟩ <;> apply m <;> decide⟩
      t1 := ⟨g (vt false true true true), by
        refine ⟨sup_le (sup_le ?_ ?_) ?_, ?_⟩ <;> apply m <;> decide⟩ }
  invFun v := ⟨fun u => v.val (u 0) (u 1) (u 2) (u 3),
    fun u u' h => v.mono _ _ _ _ _ _ _ _ (h 0) (h 1) (h 2) (h 3)⟩
  left_inv g := by
    ext u
    show V16.val _ (u 0) (u 1) (u 2) (u 3) = g u
    conv_rhs => rw [← vt_eta u]
    cases u 0 <;> cases u 1 <;> cases u 2 <;> cases u 3 <;> rfl
  right_inv v := rfl

/-- the same tuples as an iterated sigma type -/
def sigEquiv : V16 L ≃ Σ x : L, Σ y : L, Σ a : L, Σ b : L, Σ c : L, Σ d : L, Σ e : L, Σ f : L,
    (({w : L // x ≤ w ∧ w ≤ a ⊓ c ⊓ d} × {w : L // x ≤ w ∧ w ≤ a ⊓ e ⊓ f}) ×
      {w : L // x ≤ w ∧ w ≤ b ⊓ c ⊓ e}) × {w : L // x ≤ w ∧ w ≤ b ⊓ d ⊓ f} ×
    ((({w : L // a ⊔ c ⊔ e ≤ w ∧ w ≤ y} × {w : L // a ⊔ d ⊔ f ≤ w ∧ w ≤ y}) ×
      {w : L // b ⊔ c ⊔ d ≤ w ∧ w ≤ y}) × {w : L // b ⊔ e ⊔ f ≤ w ∧ w ≤ y}) where
  toFun v := ⟨v.x, v.y, v.a, v.b, v.c, v.d, v.e, v.f, ((v.p1, v.p2), v.p3), v.p4,
    ((v.t4, v.t3), v.t2), v.t1⟩
  invFun s := match s with
    | ⟨x, y, a, b, c, d, e, f, ((p1, p2), p3), p4, ((t4, t3), t2), t1⟩ =>
      ⟨x, y, a, b, c, d, e, f, p1, p2, p3, p4, t4, t3, t2, t1⟩
  left_inv _ := rfl
  right_inv _ := rfl

omit [Lattice L] in
lemma card_sub [Lattice L] (u v : L) : Nat.card {w : L // u ≤ w ∧ w ≤ v} = iv u v := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, iv]

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 2000 in
/-- **Monotone maps from the 4-cube to a finite lattice.** -/
theorem card_cube4 : Nat.card ((Fin 4 → Bool) →o L) = ∑ x : L, ∑ y : L, K x y := by
  classical
  rw [Nat.card_congr (homEquiv.trans sigEquiv)]
  rw [Nat.card_sigma]; refine sum_congr rfl fun x _ => ?_
  rw [Nat.card_sigma]; refine sum_congr rfl fun y _ => ?_
  rw [← J_eq_K]
  unfold J
  rw [Nat.card_sigma]; refine sum_congr rfl fun a _ => ?_
  rw [Nat.card_sigma]; refine sum_congr rfl fun b _ => ?_
  rw [Nat.card_sigma]; refine sum_congr rfl fun c _ => ?_
  rw [Nat.card_sigma]; refine sum_congr rfl fun d _ => ?_
  rw [Nat.card_sigma]; refine sum_congr rfl fun e _ => ?_
  rw [Nat.card_sigma]; refine sum_congr rfl fun f _ => ?_
  simp only [Nat.card_prod, card_sub]
  ring

/-! ### Splitting off four variables -/

/-- monotone functions of `n + 4` variables are monotone maps from the 4-cube -/
def splitEquiv (n : ℕ) : {f : (Fin (n + 4) → Bool) → Bool // Monotone f} ≃
    ((Fin 4 → Bool) →o ((Fin n → Bool) →o Bool)) where
  toFun f := ⟨fun u => ⟨fun v => f.1 (Fin.append v u), fun v v' h => f.2 fun i => by
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
        first | (simp; done) | simpa using h j⟩,
    fun u u' h v => f.2 fun i => by
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
        first | (simp; done) | simpa using h j⟩
  invFun g := ⟨fun w => g (fun j => w (Fin.natAdd n j)) (fun j => w (Fin.castAdd 4 j)),
    fun w w' h => (g.monotone (fun j => h _) _).trans ((g _).monotone fun j => h _)⟩
  left_inv f := by
    apply Subtype.ext; funext w
    show f.1 _ = f.1 w
    refine congrArg f.1 (funext fun i => ?_)
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
  right_inv g := by
    ext u v
    show g _ _ = g u v
    simp

noncomputable instance (n : ℕ) : Fintype ((Fin n → Bool) →o Bool) := by
  classical
  exact Fintype.ofInjective (fun f : (Fin n → Bool) →o Bool => (f : (Fin n → Bool) → Bool))
    DFunLike.coe_injective

/-- **`M (n + 4)` from the lattice of monotone functions of `n` variables.** -/
theorem M_add_four (n : ℕ) :
    M (n + 4) = ∑ x : (Fin n → Bool) →o Bool, ∑ y : (Fin n → Bool) →o Bool, K x y := by
  rw [M, Nat.card_congr (splitEquiv n), card_cube4]

/-! ### Invariance -/

variable {L' : Type*} [Lattice L'] [Fintype L']

lemma iv_iso (g : L ≃o L') (u v : L) : iv (g u) (g v) = iv u v := by
  classical
  unfold iv
  refine (card_bij (fun w _ => g w) ?_ ?_ ?_).symm
  · intro w hw; simpa using hw
  · intro a _ b _ h; exact g.injective h
  · intro w hw; exact ⟨g.symm w, by
      simp only [mem_filter, mem_univ, true_and] at hw ⊢
      exact ⟨(g.le_symm_apply).2 hw.1, (g.symm_apply_le).2 hw.2⟩, by simp⟩

theorem K_iso (g : L ≃o L') (x y : L) : K (g x) (g y) = K x y := by
  unfold K Gr
  symm
  refine Fintype.sum_equiv g.toEquiv _ _ fun a => Fintype.sum_equiv g.toEquiv _ _ fun b =>
    Fintype.sum_equiv g.toEquiv _ _ fun c => Fintype.sum_equiv g.toEquiv _ _ fun f => ?_
  congr 1 <;> refine Fintype.sum_equiv g.toEquiv _ _ fun d => ?_ <;>
    simp only [RelIso.coe_fn_toEquiv, ← map_inf, ← map_sup, iv_iso]

lemma iv_dual (u v : L) : iv (OrderDual.toDual v) (OrderDual.toDual u) = iv u v := by
  classical
  unfold iv
  refine (card_bij (fun w _ => OrderDual.toDual w) ?_ ?_ ?_).symm
  · intro w hw; simpa [and_comm] using hw
  · intro a _ b _ h; exact h
  · intro w hw; exact ⟨OrderDual.ofDual w, by
      simp only [mem_filter, mem_univ, true_and] at hw ⊢
      exact ⟨hw.2, hw.1⟩, rfl⟩

theorem K_dual (x y : L) : K (OrderDual.toDual y) (OrderDual.toDual x) = K x y := by
  -- duality exchanges the pairs `a, b`
  unfold K
  rw [sum_comm]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ =>
    sum_congr rfl fun f _ => ?_
  congr 1 <;> refine sum_congr rfl fun d _ => ?_
  · exact congrArg₂ (· * ·)
      ((congrArg₂ (· * ·) (iv_dual _ _) (iv_dual _ _)).trans (mul_comm _ _))
      ((congrArg₂ (· * ·) (iv_dual _ _) (iv_dual _ _)).trans (mul_comm _ _))
  · exact congrArg₂ (· * ·)
      ((congrArg₂ (· * ·) (iv_dual _ _) (iv_dual _ _)).trans (mul_comm _ _))
      ((congrArg₂ (· * ·) (iv_dual _ _) (iv_dual _ _)).trans (mul_comm _ _))

end Dedekind.Collapse
