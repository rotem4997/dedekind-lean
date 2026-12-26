import Dedekind.Grid
import Dedekind.Sym
import Dedekind.Lat4

/-!
# Functions of 10 variables fixed by the five swaps `(0 1), (2 3), (4 5), (6 7), (8 9)`

They are the monotone maps from `[3]²` to the lattice of the 980 functions of 6 variables that are invariant under
three swaps, so `count_grid` applies.
-/

namespace Dedekind.M10mod32

open Finset Dedekind.Collapse Dedekind.Gram Dedekind.Grid

/-! ### Fixed by a swap -/

lemma fix_swap {n : ℕ} {a b : ℕ} (ha : a < n) (hb : b < n) (f : D n) :
    gEl n ([(a, b)], false) • f = f ↔ ∀ x, f.1 (x ∘ Equiv.swap (⟨a, ha⟩ : Fin n) ⟨b, hb⟩) = f.1 x := by
  have hp : wPerm n [(a, b)] = Equiv.swap (⟨a, ha⟩ : Fin n) ⟨b, hb⟩ := by
    simp [wPerm, ha, hb]
  constructor
  · intro h x
    have := congrArg (fun f : D n => f.1 x) h
    simp only [smul_apply, gEl, hp] at this
    exact this
  · intro h
    apply Subtype.ext; funext x
    rw [smul_apply]
    simp only [gEl, hp]
    exact h x

/-! ### The lattice of invariant functions of six variables -/

def S6 : List (Equiv.Perm (Fin 6)) := [Equiv.swap 0 1, Equiv.swap 2 3, Equiv.swap 4 5]

def L6 : Sublattice (E 6) where
  carrier := {f | ∀ σ ∈ S6, ∀ v, f (v ∘ σ) = f v}
  supClosed' f hf g hg σ hσ v := by
    show f (v ∘ σ) ⊔ g (v ∘ σ) = f v ⊔ g v
    rw [hf σ hσ v, hg σ hσ v]
  infClosed' f hf g hg σ hσ v := by
    show f (v ∘ σ) ⊓ g (v ∘ σ) = f v ⊓ g v
    rw [hf σ hσ v, hg σ hσ v]

noncomputable instance : Fintype L6 := by classical exact Fintype.ofInjective _ Subtype.val_injective

lemma mem_L6 (f : E 6) : f ∈ L6 ↔ (∀ v, f (v ∘ Equiv.swap 0 1) = f v) ∧ (∀ v, f (v ∘ Equiv.swap 2 3) = f v) ∧
    ∀ v, f (v ∘ Equiv.swap 4 5) = f v := by
  show (∀ σ ∈ S6, ∀ v, f (v ∘ σ) = f v) ↔ _
  simp [S6]

def gens6 : Gens := [([(0, 1)], false), ([(2, 3)], false), ([(4, 5)], false)]

lemma card6 : Nat.card {f : D 6 // ∀ g ∈ gens6, gEl 6 g • f = f} = 980 :=
  card_fixed (piv := pivHigh) (by native_decide)

lemma card_L6 : Fintype.card L6 = 980 := by
  rw [← Nat.card_eq_fintype_card, ← card6]
  refine Nat.card_congr ⟨fun f => ⟨⟨f.1, f.1.monotone⟩, ?_⟩, fun f => ⟨⟨f.1.1, f.1.2⟩, ?_⟩, fun _ => rfl, fun _ => rfl⟩
  · have h := (mem_L6 f.1).1 f.2
    simp only [gens6, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨(fix_swap (by norm_num) (by norm_num) _).2 h.1, (fix_swap (by norm_num) (by norm_num) _).2 h.2.1,
      (fix_swap (by norm_num) (by norm_num) _).2 h.2.2⟩
  · have h := f.2
    simp only [gens6, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at h
    exact (mem_L6 _).2 ⟨(fix_swap (by norm_num) (by norm_num) _).1 h.1,
      (fix_swap (by norm_num) (by norm_num) _).1 h.2.1, (fix_swap (by norm_num) (by norm_num) _).1 h.2.2⟩

/-! ### Its table -/

def code (v : Fin 6 → Bool) : ℕ :=
  (v 0).toNat + 2 * (v 1).toNat + 4 * (v 2).toNat + 8 * (v 3).toNat + 16 * (v 4).toNat + 32 * (v 5).toNat

lemma code_surj : ∀ x : Fin 64, ∃ v, code v = x := by native_decide

def g6 (i : ℕ) (v : Fin 6 → Bool) : Bool := T6.D[i]!.testBit (code v)

lemma code_le : ∀ u v : Fin 6 → Bool, (∀ k, u k ≤ v k) →
    code u < 64 ∧ code v < 64 ∧ code u &&& code v = code u := by native_decide

lemma mono_ok : monoOk T6.D 980 = true := by native_decide

lemma g6_mono : ∀ i : Fin 980, ∀ u v : Fin 6 → Bool, (∀ k, u k ≤ v k) → g6 i u ≤ g6 i v := by
  intro i u v h
  obtain ⟨h1, h2, h3⟩ := code_le u v h
  have hm := mono_ok
  simp only [monoOk, List.all_eq_true, List.mem_range, Bool.or_eq_true, bne_iff_ne] at hm
  have := (hm _ h1 _ h2).resolve_left (fun hne => hne h3) i i.2
  unfold g6
  revert this
  cases T6.D[i.1]!.testBit (code u) <;> cases T6.D[i.1]!.testBit (code v) <;> decide

lemma g6_inv : ∀ i : Fin 980, ∀ σ ∈ S6, ∀ v, g6 i (v ∘ σ) = g6 i v := by native_decide

lemma T6_ok : tabOk T6 980 = true := by native_decide

noncomputable def φ6 (i : ℕ) : L6 :=
  if h : i < 980 then ⟨⟨g6 i, fun u v h' => g6_mono ⟨i, h⟩ u v h'⟩, fun σ hσ v => g6_inv ⟨i, h⟩ σ hσ v⟩ else
    ⟨⟨g6 0, fun u v h' => g6_mono ⟨0, by norm_num⟩ u v h'⟩, fun σ hσ v => g6_inv ⟨0, by norm_num⟩ σ hσ v⟩

lemma φ6_apply {i : ℕ} (hi : i < 980) (v) : (φ6 i).1 v = g6 i v := by simp only [φ6, hi, dif_pos]; rfl

theorem rep6 : Rep 980 T6.leF T6.mtF T6.jnF φ6 := by
  have h := T6_ok
  simp only [tabOk, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq, beq_iff_eq,
    Bool.or_eq_true, bne_iff_ne] at h
  obtain ⟨-, h⟩ := h
  -- a relation between masks is a relation between functions
  have ext6 : ∀ {A B : ℕ}, A < 2^64 → B < 2^64 → (∀ v, A.testBit (code v) = B.testBit (code v)) → A = B := by
    intro A B hA hB hv
    apply Nat.eq_of_testBit_eq
    intro x
    by_cases hx : x < 64
    · obtain ⟨v, hv'⟩ := code_surj ⟨x, hx⟩
      have := hv v
      rwa [hv'] at this
    · have : 2^64 ≤ 2^x := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [Nat.testBit_lt_two_pow (by omega), Nat.testBit_lt_two_pow (by omega)]
  have hle : ∀ i < 980, ∀ j < 980, (T6.leF i j = true ↔ φ6 i ≤ φ6 j) := by
    intro i hi j hj
    have hij := (h i hi).2 j hj
    rw [hij.1.1.1.1.1, beq_iff_eq]
    constructor
    · intro he
      show ∀ v, (φ6 i).1 v ≤ (φ6 j).1 v
      intro v
      rw [φ6_apply hi, φ6_apply hj]
      have := congrArg (fun m => m.testBit (code v)) he
      simp only [Nat.testBit_and] at this
      unfold g6
      revert this
      cases T6.D[i]!.testBit (code v) <;> cases T6.D[j]!.testBit (code v) <;> decide
    · intro hl
      refine ext6 (lt_of_le_of_lt Nat.and_le_left (h i hi).1) (h i hi).1 fun v => ?_
      have hv : (φ6 i).1 v ≤ (φ6 j).1 v := hl v
      rw [φ6_apply hi, φ6_apply hj] at hv
      unfold g6 at hv
      rw [Nat.testBit_and]
      revert hv
      cases T6.D[i]!.testBit (code v) <;> cases T6.D[j]!.testBit (code v) <;> decide
  have inj : ∀ i < 980, ∀ j < 980, φ6 i = φ6 j → i = j := by
    intro i hi j hj he
    rcases ((h i hi).2 j hj).2 with hne | he'
    · refine absurd (ext6 (h i hi).1 (h j hj).1 fun v => ?_) hne
      have : (φ6 i).1 v = (φ6 j).1 v := by rw [he]
      rwa [φ6_apply hi, φ6_apply hj] at this
    · exact he'
  have bij : Function.Bijective fun i : Fin 980 => φ6 i := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨fun i j he => Fin.ext (inj i i.2 j j.2 he), by rw [card_L6, Fintype.card_fin]⟩
  refine ⟨⟨fun _ _ => Set.mem_univ _, ?_, ?_⟩, hle, ?_, ?_, ?_, ?_⟩
  · intro i hi j hj he
    exact inj i (by simpa using hi) j (by simpa using hj) he
  · intro z _
    obtain ⟨i, hi⟩ := bij.2 z
    exact ⟨i, by simp, hi⟩
  · exact fun i hi j hj => ((h i hi).2 j hj).1.1.1.1.2
  · intro i hi j hj
    have hij := (h i hi).2 j hj
    apply Subtype.ext; ext v
    show (φ6 _).1 v = ((φ6 i).1 v ⊓ (φ6 j).1 v)
    rw [φ6_apply hij.1.1.1.1.2, φ6_apply hi, φ6_apply hj, g6, hij.1.1.1.2, Nat.testBit_and]; rfl
  · exact fun i hi j hj => ((h i hi).2 j hj).1.1.2
  · intro i hi j hj
    have hij := (h i hi).2 j hj
    apply Subtype.ext; ext v
    show (φ6 _).1 v = ((φ6 i).1 v ⊔ (φ6 j).1 v)
    rw [φ6_apply hij.1.1.2, φ6_apply hi, φ6_apply hj, g6, hij.1.2, Nat.testBit_or]; rfl

/-! ### Ten variables -/

/-- maps to `E 6` with values in `L6` -/
def liftEquiv : {h : (Fin 4 → Bool) →o E 6 // (∀ u, h u ∈ L6) ∧ Inv4 h} ≃ {h : (Fin 4 → Bool) →o L6 // Inv4 h} where
  toFun h := ⟨⟨fun u => ⟨h.1 u, h.2.1 u⟩, fun _ _ hu => h.1.monotone hu⟩,
    fun p q r s => Subtype.ext (h.2.2.1 p q r s), fun p q r s => Subtype.ext (h.2.2.2 p q r s)⟩
  invFun h := ⟨⟨fun u => (h.1 u).1, fun _ _ hu => h.1.monotone hu⟩, fun u => (h.1 u).2,
    fun p q r s => congrArg Subtype.val (h.2.1 p q r s), fun p q r s => congrArg Subtype.val (h.2.2 p q r s)⟩
  left_inv _ := rfl
  right_inv _ := rfl

def r27 : Gens × ℕ := ([([(8,9)],false), ([(6,7)],false), ([(4,5)],false), ([(2,3)],false), ([(0,1)],false)], 2001281064834388864)

lemma app1 (v : Fin 6 → Bool) (u : Fin 4 → Bool) :
    (Fin.append v u ∘ Equiv.swap (0 : Fin 10) 1 : Fin 10 → Bool) = Fin.append (v ∘ Equiv.swap 0 1) u := by
  funext i; fin_cases i <;> rfl
lemma app2 (v : Fin 6 → Bool) (u : Fin 4 → Bool) :
    (Fin.append v u ∘ Equiv.swap (2 : Fin 10) 3 : Fin 10 → Bool) = Fin.append (v ∘ Equiv.swap 2 3) u := by
  funext i; fin_cases i <;> rfl
lemma app3 (v : Fin 6 → Bool) (u : Fin 4 → Bool) :
    (Fin.append v u ∘ Equiv.swap (4 : Fin 10) 5 : Fin 10 → Bool) = Fin.append (v ∘ Equiv.swap 4 5) u := by
  funext i; fin_cases i <;> rfl
lemma app4 (v : Fin 6 → Bool) (p q r s : Bool) :
    (Fin.append v (vt p q r s) ∘ Equiv.swap (6 : Fin 10) 7 : Fin 10 → Bool) = Fin.append v (vt q p r s) := by
  funext i; fin_cases i <;> rfl
lemma app5 (v : Fin 6 → Bool) (p q r s : Bool) :
    (Fin.append v (vt p q r s) ∘ Equiv.swap (8 : Fin 10) 9 : Fin 10 → Bool) = Fin.append v (vt p q s r) := by
  funext i; fin_cases i <;> rfl

lemma app_surj (x : Fin 10 → Bool) : ∃ (v : Fin 6 → Bool) (p q r s : Bool), x = Fin.append v (vt p q r s) := by
  refine ⟨fun i => x (Fin.castAdd 4 i), x 6, x 7, x 8, x 9, ?_⟩
  funext i; fin_cases i <;> rfl

lemma fix_iff27 (f : D 10) : (∀ g ∈ r27.1, gEl 10 g • f = f) ↔
    (∀ u, splitEquiv 6 f u ∈ L6) ∧ Inv4 (splitEquiv 6 f) := by
  have ap : ∀ u v, splitEquiv 6 f u v = f.1 (Fin.append v u) := fun _ _ => rfl
  simp only [r27, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  rw [fix_swap (by norm_num) (by norm_num), fix_swap (by norm_num) (by norm_num), fix_swap (by norm_num) (by norm_num),
    fix_swap (by norm_num) (by norm_num), fix_swap (by norm_num) (by norm_num)]
  constructor
  · rintro ⟨h8, h6, h4, h2, h0⟩
    refine ⟨fun u => (mem_L6 _).2 ⟨fun v => ?_, fun v => ?_, fun v => ?_⟩, fun p q r s => ?_, fun p q r s => ?_⟩
    · rw [ap, ap, ← app1]; exact h0 _
    · rw [ap, ap, ← app2]; exact h2 _
    · rw [ap, ap, ← app3]; exact h4 _
    · ext v; rw [ap, ap, ← app4 v p q r s]; exact (h6 _).symm
    · ext v; rw [ap, ap, ← app5 v p q r s]; exact (h8 _).symm
  · rintro ⟨hL, h1, h2⟩
    have hL := fun u => (mem_L6 _).1 (hL u)
    refine ⟨fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_⟩ <;>
      obtain ⟨v, p, q, r, s, rfl⟩ := app_surj x
    · exact (congrArg f.1 (app5 v p q r s)).trans (congrArg (fun h : E 6 => h v) (h2 p q r s)).symm
    · exact (congrArg f.1 (app4 v p q r s)).trans (congrArg (fun h : E 6 => h v) (h1 p q r s)).symm
    · exact (congrArg f.1 (app3 v _)).trans ((hL _).2.2 v)
    · exact (congrArg f.1 (app2 v _)).trans ((hL _).2.1 v)
    · exact (congrArg f.1 (app1 v _)).trans ((hL _).1 v)

theorem grid6_val : grid6 980 = 2001281064834388864 := by native_decide

theorem r27_ok : Nat.card {f : D 10 // ∀ g ∈ r27.1, gEl 10 g • f = f} = r27.2 := by
  show _ = 2001281064834388864
  rw [← grid6_val, grid6, rep6.grid_eq]
  exact Nat.card_congr (((splitEquiv 6).subtypeEquiv fix_iff27).trans liftEquiv)

end Dedekind.M10mod32
