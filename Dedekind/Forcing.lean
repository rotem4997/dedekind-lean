import Dedekind.Quotient
import Mathlib.Order.UpperLower.CompleteLattice
import Mathlib.Order.Birkhoff

/-!
# Patterns, forcing, and the block sums of the exact algorithm

Let `P` be a finite partial order.  A pair of down-sets `(p, q)` gives every point a letter: `one` (in both), `D` (only
in `q`), `zero` (in neither).  A pattern prescribes a letter at every point, where `sig` means "`zero` or `one`".
`E` sums any function over the pairs of down-sets that fit a row pattern and a column pattern.

* `E_split`: a `sig` point can be split into `zero` and `one`.
* `E_force`: **forcing**.  Replacing every `sig` point that lies below a point with letter `one` or `D` by `one`, and every
  other `sig` point that lies above a point with letter `zero` or `D` by `zero`, does not change `E`.
* `K_eq_patterns`, `M_add_four_patterns`: Jäkel's sum, and with it `M (n + 4)`, is a sum of products of two values of `E`
  at forced patterns.
-/

namespace Dedekind.Forcing

open Finset

inductive Lt | zero | one | D | sig
  deriving DecidableEq

/-- the letter `l` allows membership `i` in the lower end and `j` in the upper end -/
def Lt.fits : Lt → Prop → Prop → Prop
  | zero, i, j => ¬ i ∧ ¬ j
  | one, i, j => i ∧ j
  | D, i, j => ¬ i ∧ j
  | sig, i, j => (i ↔ j)

variable {P : Type*} [PartialOrder P]

/-- the pair of down-sets `I` fits the pattern `x` -/
def Fits (x : P → Lt) (I : LowerSet P × LowerSet P) : Prop := ∀ t, (x t).fits (t ∈ I.1) (t ∈ I.2)

/-- `t` lies below a fixed point that is in the upper end -/
def Up (x : P → Lt) (t : P) : Prop := ∃ u, t ≤ u ∧ (x u = .one ∨ x u = .D)

/-- `t` lies above a fixed point that is not in the lower end -/
def Down (x : P → Lt) (t : P) : Prop := ∃ v, v ≤ t ∧ (x v = .zero ∨ x v = .D)

open Classical in
/-- the forced pattern -/
noncomputable def force (x : P → Lt) (t : P) : Lt :=
  if x t = .sig then if Up x t then .one else if Down x t then .zero else .sig else x t

lemma up_mem {x : P → Lt} {I : LowerSet P × LowerSet P} (h : Fits x I) {t : P} (hu : Up x t) : t ∈ I.2 := by
  obtain ⟨u, htu, hx⟩ := hu
  have := h u
  refine I.2.lower htu ?_
  rcases hx with hx | hx <;> · rw [hx] at this; exact this.2

lemma down_mem {x : P → Lt} {I : LowerSet P × LowerSet P} (h : Fits x I) {t : P} (hd : Down x t) : t ∉ I.1 := by
  obtain ⟨v, hvt, hx⟩ := hd
  have := h v
  intro ht
  have hv : v ∈ I.1 := I.1.lower hvt ht
  rcases hx with hx | hx <;> · rw [hx] at this; exact this.1 hv

lemma force_eq {x : P → Lt} {t : P} (h : x t ≠ .sig) : force x t = x t := by simp [force, h]

/-- **Forcing**: the same pairs fit. -/
theorem fits_force (x : P → Lt) (I : LowerSet P × LowerSet P) : Fits (force x) I ↔ Fits x I := by
  constructor
  · intro h t
    by_cases hx : x t = .sig
    · have := h t
      rw [hx]
      unfold force at this
      rw [if_pos hx] at this
      split_ifs at this
      · exact iff_of_true this.1 this.2
      · exact iff_of_false this.1 this.2
      · exact this
    · rw [← force_eq hx]; exact h t
  · intro h t
    by_cases hx : x t = .sig
    · have ht : t ∈ I.1 ↔ t ∈ I.2 := by have := h t; rwa [hx] at this
      unfold force
      rw [if_pos hx]
      split_ifs with hu hd
      · exact ⟨ht.2 (up_mem h hu), up_mem h hu⟩
      · exact ⟨down_mem h hd, fun h' => down_mem h hd (ht.2 h')⟩
      · exact ht
    · rw [force_eq hx]; exact h t

/-- if some `sig` point is forced both ways, nothing fits -/
theorem not_fits {x : P → Lt} {t : P} (hx : x t = .sig) (hu : Up x t) (hd : Down x t)
    (I : LowerSet P × LowerSet P) : ¬ Fits x I := by
  intro h
  have ht : t ∈ I.1 ↔ t ∈ I.2 := by have := h t; rwa [hx] at this
  exact down_mem h hd (ht.2 (up_mem h hu))

/-- one pass is enough -/
theorem force_force (x : P → Lt) : force (force x) = force x := by
  have key : ∀ t, force x t = .sig → x t = .sig ∧ ¬ Up x t ∧ ¬ Down x t := by
    intro t h
    by_cases hx : x t = .sig
    · unfold force at h
      rw [if_pos hx] at h
      split_ifs at h with h1 h2
      exact ⟨hx, h1, h2⟩
    · rw [force_eq hx] at h; exact absurd h hx
  funext t
  by_cases h : force x t = .sig
  · obtain ⟨hx, hu, hd⟩ := key t h
    have hu' : ¬ Up (force x) t := by
      rintro ⟨u, htu, h'⟩
      by_cases hxu : x u = .sig
      · unfold force at h'
        rw [if_pos hxu] at h'
        split_ifs at h' with h1 h2
        · obtain ⟨w, huw, hw⟩ := h1
          exact hu ⟨w, htu.trans huw, hw⟩
        all_goals simp at h'
      · rw [force_eq hxu] at h'; exact hu ⟨u, htu, h'⟩
    have hd' : ¬ Down (force x) t := by
      rintro ⟨v, hvt, h'⟩
      by_cases hxv : x v = .sig
      · unfold force at h'
        rw [if_pos hxv] at h'
        split_ifs at h' with h1 h2
        · simp at h'
        · obtain ⟨w, hwv, hw⟩ := h2
          exact hd ⟨w, hwv.trans hvt, hw⟩
        · simp at h'
      · rw [force_eq hxv] at h'; exact hd ⟨v, hvt, h'⟩
    rw [h, force, if_pos h, if_neg hu', if_neg hd']
  · exact force_eq h

/-! ### The sums -/

section Sum

variable [Fintype P] {R : Type*} [CommSemiring R]

noncomputable instance : Fintype (LowerSet P) := by
  classical exact Fintype.ofInjective (fun s : LowerSet P => (s : Set P)) SetLike.coe_injective

open Classical in
/-- the sum of `W` over the pairs of down-sets that fit the row pattern `x` and the column pattern `z` -/
noncomputable def E (W : LowerSet P × LowerSet P → LowerSet P × LowerSet P → R) (x z : P → Lt) : R :=
  ∑ I with Fits x I, ∑ J with Fits z J, W I J

variable (W : LowerSet P × LowerSet P → LowerSet P × LowerSet P → R)

/-- **Forcing lemma.** -/
theorem E_force (x z : P → Lt) : E W (force x) (force z) = E W x z := by
  classical
  unfold E
  exact sum_congr (filter_congr fun I _ => fits_force x I) fun _ _ =>
    sum_congr (filter_congr fun J _ => fits_force z J) fun _ _ => rfl

theorem E_eq_zero_row {x : P → Lt} (z : P → Lt) {t : P} (hx : x t = .sig) (hu : Up x t) (hd : Down x t) :
    E W x z = 0 := by
  classical
  unfold E
  rw [filter_false_of_mem fun I _ => not_fits hx hu hd I, sum_empty]

theorem E_eq_zero_col (x : P → Lt) {z : P → Lt} {t : P} (hz : z t = .sig) (hu : Up z t) (hd : Down z t) :
    E W x z = 0 := by
  classical
  unfold E
  refine sum_eq_zero fun I _ => ?_
  rw [filter_false_of_mem fun I _ => not_fits hz hu hd I, sum_empty]

lemma fits_split [DecidableEq P] {x : P → Lt} {t : P} (hx : x t = .sig) (I : LowerSet P × LowerSet P) :
    (Fits x I ↔ Fits (Function.update x t .zero) I ∨ Fits (Function.update x t .one) I) ∧
      ¬ (Fits (Function.update x t .zero) I ∧ Fits (Function.update x t .one) I) := by
  have e : ∀ l : Lt, Fits (Function.update x t l) I ↔ l.fits (t ∈ I.1) (t ∈ I.2) ∧
      ∀ s, s ≠ t → (x s).fits (s ∈ I.1) (s ∈ I.2) := by
    intro l
    constructor
    · intro h
      refine ⟨by simpa using h t, fun s hs => by simpa [hs] using h s⟩
    · rintro ⟨h1, h2⟩ s
      by_cases hs : s = t
      · subst hs; simpa using h1
      · simpa [hs] using h2 s hs
  have e0 := e .sig
  rw [← hx, Function.update_eq_self] at e0
  rw [e0, e, e, hx]
  simp only [Lt.fits]
  tauto

/-- the recursion on a `sig` point of the row -/
theorem E_split [DecidableEq P] {x : P → Lt} (z : P → Lt) {t : P} (hx : x t = .sig) :
    E W x z = E W (Function.update x t .zero) z + E W (Function.update x t .one) z := by
  classical
  unfold E
  rw [← sum_union (disjoint_filter.2 fun I _ h h' => (fits_split hx I).2 ⟨h, h'⟩), ← filter_or]
  exact sum_congr (filter_congr fun I _ => (fits_split hx I).1) fun _ _ => rfl

theorem E_swap (x z : P → Lt) : E W x z = E (fun I J => W J I) z x := by
  unfold E; exact sum_comm

/-- the recursion on a `sig` point of the column -/
theorem E_split_col [DecidableEq P] (x : P → Lt) {z : P → Lt} {t : P} (hz : z t = .sig) :
    E W x z = E W x (Function.update z t .zero) + E W x (Function.update z t .one) := by
  rw [E_swap, E_split _ _ hz, E_swap W, E_swap W]

end Sum

/-! ### The block sums are entries of the pattern table -/

section Block

open Dedekind.Quotient Dedekind.Collapse

variable [Fintype P]

open Classical in
/-- the row pattern of the pair `a, b` and the group `g` -/
noncomputable def pat (a b : LowerSet P) (g : LowerSet P × LowerSet P) (t : P) : Lt :=
  if t ∈ a then if t ∈ b then if t ∈ g.1 then .one else .D else .sig
  else if t ∈ b then .D else if t ∈ g.2 then .D else .zero

open Classical in
/-- the intervals of a group are exactly those that fit the pattern -/
theorem mem_fib_iff {a b : LowerSet P} {g : LowerSet P × LowerSet P} (hg : g ∈ L0 a b)
    (I : LowerSet P × LowerSet P) : I ∈ fib (row a b) (grp a b) g ↔ Fits (pat a b g) I := by
  obtain ⟨c, -, rfl⟩ := mem_image.1 hg
  obtain ⟨p, q⟩ := I
  simp only [fib, mem_filter, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨⟨d, hd⟩, hI⟩ t
    rw [← hd] at hI
    have h1 := SetLike.ext_iff.1 (congrArg Prod.fst hd) t
    have h2 := SetLike.ext_iff.1 (congrArg Prod.snd hd) t
    have h3 := SetLike.ext_iff.1 (congrArg Prod.fst hI) t
    have h4 := SetLike.ext_iff.1 (congrArg Prod.snd hI) t
    clear hI hd
    unfold pat
    simp only [row, grp, LowerSet.mem_inf_iff, LowerSet.mem_sup_iff] at h1 h2 h3 h4 ⊢
    by_cases ha : t ∈ a <;> by_cases hb : t ∈ b <;> by_cases hc : t ∈ c <;>
      simp only [ha, hb, hc, if_true, if_false, Lt.fits, and_true, and_false, true_and, false_and, or_true,
        or_false, true_or, false_or, true_iff, false_iff, iff_true, iff_false, not_true, not_false_eq_true]
        at h1 h2 h3 h4 ⊢ <;>
      tauto
  · intro h
    have key : ∀ t, (t ∈ a ∧ (t ∈ p ∨ t ∈ q ∧ t ∈ c) ↔ t ∈ p) ∧ (t ∈ b ∨ (t ∈ p ∨ t ∈ q ∧ t ∈ c) ↔ t ∈ q) ∧
        (t ∈ p ∧ t ∈ b ↔ t ∈ c ∧ t ∈ a ∧ t ∈ b) ∧ (t ∈ q ∨ t ∈ a ↔ t ∈ c ∨ t ∈ a ∨ t ∈ b) := by
      intro t
      have := h t
      unfold pat at this
      simp only [LowerSet.mem_inf_iff, LowerSet.mem_sup_iff] at this
      by_cases ha : t ∈ a <;> by_cases hb : t ∈ b <;> by_cases hc : t ∈ c <;>
        simp only [ha, hb, hc, if_true, if_false, Lt.fits, and_true, and_false, true_and, false_and, or_true,
          or_false, true_or, false_or, true_iff, false_iff, iff_true, iff_false, not_true, not_false_eq_true] at this ⊢ <;>
        tauto
    refine ⟨⟨p ⊔ (q ⊓ c), Prod.ext (SetLike.ext fun t => ?_) (SetLike.ext fun t => ?_)⟩,
      Prod.ext (SetLike.ext fun t => ?_) (SetLike.ext fun t => ?_)⟩ <;>
      simp only [row, grp, LowerSet.mem_inf_iff, LowerSet.mem_sup_iff]
    exacts [(key t).1, (key t).2.1, (key t).2.2.1, (key t).2.2.2]

/-- the Gram table, as a function of two intervals -/
noncomputable def gram {L : Type*} [Lattice L] [Fintype L] (x y : L) (I J : L × L) : ℕ := Gr x y I.1 I.2 J.1 J.2

open Classical in
/-- every entry of the small matrix product is one entry of the pattern table -/
theorem block_eq (x y a b : LowerSet P) (g h : L0 a b) :
    (qm (wt x y) a b (L0 a b) * qm (wt x y) b a (L0 a b)) g h = E (gram x y) (pat a b g) (pat b a h) := by
  have hc : L0 b a = L0 a b := by unfold L0; rw [inf_comm, sup_comm]
  rw [qm_mul_qm, E]
  have e1 : fib (row a b) (grp a b) (g : LowerSet P × LowerSet P) = univ.filter fun I => Fits (pat a b g) I := by
    ext I; rw [mem_fib_iff g.2]; simp
  have e2 : fib (row b a) (grp b a) (h : LowerSet P × LowerSet P) = univ.filter fun I => Fits (pat b a h) I := by
    ext I; rw [mem_fib_iff (by rw [hc]; exact h.2)]; simp
  rw [e1, e2]; rfl

open Classical in
/-- **The six-variable sum from the forced patterns only.** -/
theorem K_eq_patterns (x y : LowerSet P) : K x y = ∑ a : LowerSet P, ∑ b : LowerSet P,
    ∑ g ∈ L0 a b, ∑ h ∈ L0 a b,
      E (gram x y) (force (pat a b g)) (force (pat b a h)) *
        E (gram x y) (force (pat a b h)) (force (pat b a g)) := by
  rw [K_eq_trace]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [pow_succ, pow_one, Matrix.trace, ← sum_coe_sort (L0 a b)]
  refine sum_congr rfl fun g _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply, ← sum_coe_sort (L0 a b)]
  refine sum_congr rfl fun h _ => ?_
  rw [block_eq, block_eq, E_force, E_force]

open Classical in
/-- Jäkel's sum of the lattice of down-sets of `P`, written with forced patterns -/
noncomputable def patSum (P : Type*) [PartialOrder P] [Fintype P] : ℕ :=
  ∑ a : LowerSet P, ∑ b : LowerSet P, ∑ g ∈ L0 a b, ∑ h ∈ L0 a b,
    E (gram ⊥ ⊤) (force (pat a b g)) (force (pat b a h)) * E (gram ⊥ ⊤) (force (pat a b h)) (force (pat b a g))

end Block

section Final

open Dedekind.Quotient Dedekind.Collapse

open Classical in
/-- **`M (n + 4)` from forced patterns.** For `x ≤ y` the poset is that of the join-irreducible elements of `[x, y]`. -/
theorem M_add_four_patterns (n : ℕ) : M (n + 4) =
    ∑ x : (Fin n → Bool) →o Bool, ∑ y : (Fin n → Bool) →o Bool, if x ≤ y then
      patSum {p : Set.Icc x y // SupIrred p} else 0 := by
  rw [M_add_four]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  split_ifs with h
  · letI : OrderBot (Set.Icc x y) := { bot := ⟨x, le_rfl, h⟩, bot_le := fun z => z.2.1 }
    letI : OrderTop (Set.Icc x y) := { top := ⟨y, h, le_rfl⟩, le_top := fun z => z.2.2 }
    rw [K_Icc h, patSum, ← K_eq_patterns, ← K_iso (OrderIso.lowerSetSupIrred (α := Set.Icc x y)),
      show (⟨x, le_rfl, h⟩ : Set.Icc x y) = ⊥ from rfl, show (⟨y, h, le_rfl⟩ : Set.Icc x y) = ⊤ from rfl,
      OrderIso.map_bot, OrderIso.map_top]
  · exact K_eq_zero h

end Final

end Dedekind.Forcing
