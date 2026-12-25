import Dedekind.GramCorrect
import DedekindCompute.Jobs8

/-!
# The lattice of monotone functions of four variables, and its symmetries
-/

namespace Dedekind.Collapse

open Finset Dedekind.Gram

/-- monotone functions of `n` variables as a lattice -/
abbrev E (n : ℕ) := (Fin n → Bool) →o Bool

/-! ### Symmetries -/

/-- permuting coordinates -/
def permIso {n : ℕ} (p : Equiv.Perm (Fin n)) : E n ≃o E n where
  toFun f := ⟨fun v => f (v ∘ p), fun _ _ h => f.monotone fun i => h (p i)⟩
  invFun f := ⟨fun v => f (v ∘ p.symm), fun _ _ h => f.monotone fun i => h (p.symm i)⟩
  left_inv f := by
    ext v; exact congrArg f (funext fun i => congrArg v (p.symm_apply_apply i))
  right_inv f := by
    ext v; exact congrArg f (funext fun i => congrArg v (p.apply_symm_apply i))
  map_rel_iff' {f g} := by
    constructor
    · intro h v
      have h1 : f ((v ∘ p.symm) ∘ p) ≤ g ((v ∘ p.symm) ∘ p) := h (v ∘ p.symm)
      have e : (v ∘ p.symm) ∘ p = v := funext fun i => congrArg v (p.symm_apply_apply i)
      rwa [e] at h1
    · intro h v; exact h _

lemma not_le_not' : ∀ {a b : Bool}, a ≤ b → (!b) ≤ (!a) := by decide

/-- `f ↦ ¬ f ∘ ¬` -/
def neg {n : ℕ} (f : E n) : E n :=
  ⟨fun v => !(f fun i => !(v i)), fun _ _ h =>
    not_le_not' (f.monotone fun i => not_le_not' (h i))⟩

lemma neg_neg' {n : ℕ} (f : E n) : neg (neg f) = f := by
  ext v
  show (!(!(f fun i => !(!(v i))))) = f v
  simp only [Bool.not_not]

lemma neg_le {n : ℕ} {f g : E n} (h : f ≤ g) : neg g ≤ neg f :=
  fun _ => not_le_not' (h _)

/-- duality as an order isomorphism to the order dual -/
def negIso {n : ℕ} : E n ≃o (E n)ᵒᵈ where
  toFun f := OrderDual.toDual (neg f)
  invFun f := neg (OrderDual.ofDual f)
  left_inv f := neg_neg' f
  right_inv f := neg_neg' (OrderDual.ofDual f)
  map_rel_iff' {f g} := by
    constructor
    · intro h
      have := neg_le (show neg g ≤ neg f from h)
      rwa [neg_neg', neg_neg'] at this
    · intro h; exact neg_le h

theorem K_neg {n : ℕ} (x y : E n) : K (neg y) (neg x) = K x y := by
  rw [← K_dual (neg y) (neg x)]
  exact K_iso negIso x y

theorem K_ne {L : Type*} [Lattice L] [Fintype L] {x y : L} (h : K x y ≠ 0) : x ≤ y := by
  obtain ⟨a, _, h⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨b, _, h⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨c, _, h⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨f, _, h⟩ := exists_ne_zero_of_sum_ne_zero h
  have := Gr_ne (left_ne_zero_of_mul h)
  exact (this.1.trans inf_le_right).trans (le_sup_right.trans this.2.1)

/-! ### The table for four variables -/

/-- the function with mask `T4.D[i]` -/
def g4 (i : ℕ) (v : Fin 4 → Bool) : Bool :=
  T4.D[i]!.testBit ((v 0).toNat + 2 * (v 1).toNat + 4 * (v 2).toNat + 8 * (v 3).toNat)

lemma g4_mono : ∀ i : Fin 168, ∀ u v : Fin 4 → Bool, (∀ k, u k ≤ v k) → g4 i u ≤ g4 i v := by native_decide

lemma g4_le : ∀ i j : Fin 168, T4.leF i j = decide (∀ v, g4 i v ≤ g4 j v) := by native_decide

lemma g4_mt : ∀ i j : Fin 168, T4.mtF i j < 168 ∧ ∀ v, g4 (T4.mtF i j) v = (g4 i v ⊓ g4 j v) := by
  native_decide

lemma g4_jn : ∀ i j : Fin 168, T4.jnF i j < 168 ∧ ∀ v, g4 (T4.jnF i j) v = (g4 i v ⊔ g4 j v) := by
  native_decide

lemma g4_inj : ∀ i j : Fin 168, (∀ v, g4 i v = g4 j v) → i = j := by native_decide

lemma T4_N : T4.N = 168 := by native_decide

open Classical in
noncomputable def φ4 (i : ℕ) : E 4 := if h : Monotone (g4 i) then ⟨g4 i, h⟩ else ⊥

lemma φ4_apply {i : ℕ} (hi : i < 168) (v) : φ4 i v = g4 i v := by
  have h : Monotone (g4 i) := fun u v h => g4_mono ⟨i, hi⟩ u v h
  simp [φ4, h]

lemma M4 : M 4 = 168 := M_eq (piv := pivHigh) (by native_decide)

lemma card_E4 : Fintype.card (E 4) = 168 := by
  rw [← Nat.card_eq_fintype_card, ← M4, M]
  exact Nat.card_congr ⟨fun f => ⟨f, f.monotone⟩, fun f => ⟨f.1, f.2⟩, fun _ => rfl, fun _ => rfl⟩

lemma φ4_bij : Function.Bijective fun i : Fin 168 => φ4 i := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun i j h => g4_inj i j fun v => ?_, by rw [card_E4, Fintype.card_fin]⟩
  rw [← φ4_apply i.2, ← φ4_apply j.2]
  exact congrArg (fun f : E 4 => f v) h

theorem rep4 : Rep T4.N T4.leF T4.mtF T4.jnF φ4 := by
  rw [T4_N]
  refine ⟨⟨fun _ _ => Set.mem_univ _, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi j hj h
    have := φ4_bij.1 (a₁ := ⟨i, by simpa using hi⟩) (a₂ := ⟨j, by simpa using hj⟩) h
    simpa using this
  · intro z _
    obtain ⟨i, hi⟩ := φ4_bij.2 z
    exact ⟨i, by simp, hi⟩
  · intro i hi j hj
    rw [g4_le ⟨i, hi⟩ ⟨j, hj⟩, decide_eq_true_eq]
    refine forall_congr' fun v => ?_
    rw [← φ4_apply hi, ← φ4_apply hj]; rfl
  · exact fun i hi j hj => (g4_mt ⟨i, hi⟩ ⟨j, hj⟩).1
  · intro i hi j hj
    obtain ⟨h1, h2⟩ := g4_mt ⟨i, hi⟩ ⟨j, hj⟩
    ext v
    rw [φ4_apply h1, h2 v, ← φ4_apply hi, ← φ4_apply hj]; rfl
  · exact fun i hi j hj => (g4_jn ⟨i, hi⟩ ⟨j, hj⟩).1
  · intro i hi j hj
    obtain ⟨h1, h2⟩ := g4_jn ⟨i, hi⟩ ⟨j, hj⟩
    ext v
    rw [φ4_apply h1, h2 v, ← φ4_apply hi, ← φ4_apply hj]; rfl

end Dedekind.Collapse
