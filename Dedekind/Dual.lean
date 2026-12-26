import Dedekind.Sym
import DedekindCompute.Dual

/-!
# Counting up to symmetry and duality
-/

namespace Dedekind

section
variable {α : Type*} [Fintype α] [DecidableEq α] {I : ImpSys α}

/-- an involution of the points that exchanges the two values preserves the counts -/
lemma N_anti (σ : Equiv.Perm α) (hσ : ∀ x, σ (σ x) = x)
    (h : ∀ x a y b, I.imp (x, a) (y, b) → I.imp (σ x, !a) (σ y, !b)) (S : Finset α) :
    I.N (S.map σ.toEmbedding) = I.N S := by
  classical
  have hm : ∀ x, x ∈ S.map σ.toEmbedding ↔ σ x ∈ S := by
    intro x
    simp only [Finset.mem_map, Equiv.coe_toEmbedding]
    exact ⟨by rintro ⟨y, hy, rfl⟩; rwa [hσ], fun hx => ⟨σ x, hx, hσ x⟩⟩
  have key : ∀ (S T : Finset α), (∀ x, x ∈ T ↔ σ x ∈ S) → ∀ f, I.Sol S f →
      I.Sol T fun y => if σ y ∈ S then !(f (σ y)) else false := by
    intro S T hT f hf
    refine ⟨fun y hy => if_neg fun hc => hy ((hT y).2 hc), fun y hy z hz a b hi ha => ?_⟩
    have hy := (hT y).1 hy
    have hz := (hT z).1 hz
    simp only [hy, hz, if_true] at ha ⊢
    have := hf.2 _ hy _ hz _ _ (h _ _ _ _ hi) (by rw [← ha, Bool.not_not])
    rw [this, Bool.not_not]
  have hS : ∀ x, x ∈ S ↔ σ x ∈ S.map σ.toEmbedding := fun x => by rw [hm, hσ]
  unfold ImpSys.N
  refine Finset.card_bij' (fun f _ y => if σ y ∈ S.map σ.toEmbedding then !(f (σ y)) else false)
    (fun f _ y => if σ y ∈ S then !(f (σ y)) else false) ?_ ?_ ?_ ?_
  · intro f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
    exact key _ _ hS f hf
  · intro f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
    exact key _ _ hm f hf
  · intro f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
    funext x
    by_cases hx : x ∈ S.map σ.toEmbedding
    · have := (hm x).1 hx
      simp only [this, if_true, hσ, hx, Bool.not_not]
    · have : σ x ∉ S := fun hc => hx ((hm x).2 hc)
      simp [this, hf.1 x hx]
  · intro f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
    funext x
    by_cases hx : x ∈ S
    · have := (hS x).1 hx
      simp only [this, if_true, hσ, hx, Bool.not_not]
    · have : σ x ∉ S.map σ.toEmbedding := fun hc => hx ((hS x).2 hc)
      simp [hf.1 x hx, hσ, hx]
end

variable {n : ℕ} {gens : Gens}

lemma negF_eq (n A : ℕ) : negF (negTab n) A = negM n A := by
  have : ∀ k A, negF ((List.range k).reverse.map fun b => (2 ^ b, zM n b)) A = negAuxM n k A := by
    intro k
    induction k with
    | zero => intro A; rfl
    | succ k ih =>
      intro A
      rw [List.range_succ, List.reverse_append]
      simp only [List.reverse_singleton, List.singleton_append, List.map_cons]
      show negF _ (flipM n k A) = negAuxM n k (flipM n k A)
      exact ih _
  exact this n A

/-- `x ↦ ¬x` on the points -/
def negPt (n : ℕ) : Equiv.Perm (Fin (2^n)) where
  toFun x := ⟨negP n true x, negP_lt x.2⟩
  invFun x := ⟨negP n true x, negP_lt x.2⟩
  left_inv x := Fin.ext (negP_negP n true x)
  right_inv x := Fin.ext (negP_negP n true x)

lemma step_neg (hok : gensOk n gens = true) {l m : Fin (2^n) × Bool} (hs : Step n gens l m) :
    Step n gens (negPt n l.1, !l.2) (negPt n m.1, !m.2) := by
  -- first reverse the step, then use that a covering pair is mapped to a covering pair
  obtain ⟨⟨x, hx⟩, p⟩ := l
  obtain ⟨⟨y, hy⟩, q⟩ := m
  obtain ⟨a, ha, hr⟩ := hs
  have ha0 := ha
  have hok' := acts_ok hok a ha
  simp only [acts, List.mem_append, List.mem_map, List.mem_range] at ha
  have hgen : ∀ (w : List (ℕ × ℕ)) (d : Bool), WOk n w → (Act.gen w d).rel n (x, p) (y, q) →
      (Act.gen w d).rel n (negP n true x, !p) (negP n true y, !q) := by
    intro w d hw h
    simp only [Act.rel, Prod.mk.injEq] at h ⊢
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨?_, by cases p <;> cases d <;> rfl⟩
    rw [wP_neg hw]
    unfold negP
    cases d <;> simp [Nat.xor_assoc]
  rcases ha with (⟨b, hb, rfl⟩ | ⟨g, hg, rfl⟩) | ⟨g, hg, rfl⟩
  · refine ⟨_, ha0, ?_⟩
    simp only [Act.rel] at hr ⊢
    obtain ⟨h1, h2, h3⟩ := hr
    refine ⟨by rw [h1], ?_, ?_⟩
    · show negP n true y = negP n true x ^^^ 2^b
      unfold negP
      simp only [if_true]
      rw [h2, Nat.xor_assoc, Nat.xor_assoc, Nat.xor_comm (2^b)]
    · show (negP n true y).testBit b = !q
      unfold negP
      simp only [if_true, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, hb, decide_true, Bool.xor_true]
      rw [h3]
  · exact ⟨_, ha0, hgen _ _ (Act.ok_gen.1 hok') hr⟩
  · exact ⟨_, ha0, hgen _ _ (Act.ok_gen.1 hok') hr⟩

lemma N_negM (hok : gensOk n gens = true) (S : ℕ) :
    (sys n gens hok).N (toSet n (negM n S)) = (sys n gens hok).N (toSet n S) := by
  have : toSet n (negM n S) = (toSet n S).map (negPt n).toEmbedding := by
    ext y
    simp only [toSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    rw [testBit_negM y.2]
    constructor
    · intro h; exact ⟨negPt n y, h, (negPt n).left_inv y⟩
    · rintro ⟨x, hx, rfl⟩
      show S.testBit (negP n true (negP n true x)) = true
      rw [negP_negP]; exact hx
  rw [this]
  refine N_anti _ (fun x => (negPt n).left_inv x) ?_ _
  intro x a y b hi
  have : ∀ l m, Relation.ReflTransGen (Step n gens) l m → Relation.ReflTransGen (Step n gens)
      (negPt n l.1, !l.2) (negPt n m.1, !m.2) := by
    intro l m hlm
    induction hlm with
    | refl => exact .refl
    | tail _ h2 ih => exact .tail ih (step_neg hok h2)
  exact this _ _ hi

lemma N_stepF (hok : gensOk n gens = true) {s : SymStep} (h : stepOk n gens s = true) (S : ℕ) :
    (sys n gens hok).N (toSet n (stepF (prepStep n s) S)) = (sys n gens hok).N (toSet n S) := by
  cases s with
  | none =>
    show (sys n gens hok).N (toSet n (negF (negTab n) S)) = _
    rw [negF_eq, N_negM hok]
  | some w => exact N_wMF hok h S

lemma N_walk (hok : gensOk n gens = true) (S : ℕ) : ∀ (sy : List SymStep),
    (∀ s ∈ sy, stepOk n gens s = true) → ∀ c b,
    (sys n gens hok).N (toSet n c) = (sys n gens hok).N (toSet n S) →
    (sys n gens hok).N (toSet n b) = (sys n gens hok).N (toSet n S) →
    (sys n gens hok).N (toSet n (walk (sy.map (prepStep n)) c b)) = (sys n gens hok).N (toSet n S) := by
  intro sy
  induction sy with
  | nil => intro _ c b _ hb; exact hb
  | cons s sy ih =>
    intro h c b hc hb
    have hc' := (N_stepF hok (h s (by simp)) c).trans hc
    simp only [List.map_cons, walk]
    refine ih (fun w hw => h w (by simp [hw])) _ _ hc' ?_
    split_ifs
    · exact hc'
    · exact hb

lemma cntR_sound (hok : gensOk n gens = true) {rd : ℕ → ℕ}
    (hrd : ∀ S, (sys n gens hok).N (toSet n (rd S)) = (sys n gens hok).N (toSet n S))
    (piv : ℕ → ℕ) (k S0 : ℕ) (m : Memo) (hm : Inv hok m) {v m'}
    (h : cntR rd (mkTab n gens) piv k S0 m = some (v, m')) :
    v = (sys n gens hok).N (toSet n S0) ∧ Inv hok m' := by
  classical
  induction k generalizing S0 m v m' with
  | zero => simp [cntR] at h
  | succ k ih =>
    unfold cntR at h
    split_ifs at h with h0
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨?_, hm⟩
      have : toSet n S0 = ∅ := by subst h0; simp [toSet]
      rw [this, ImpSys.N_empty]
    · simp only at h
      rw [← hrd S0]
      generalize rd S0 = S at h ⊢
      split at h
      · next v0 hv =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨hm S _ hv, hm⟩
      · split_ifs at h with hp
        split at h
        · next r hr =>
          obtain ⟨hx, hr'⟩ : ∃ hx : piv S < 2^n, mkRow n (acts n gens) (piv S) = some r := by
            simp only [mkTab, Array.getElem?_map, Option.map_eq_some_iff] at hr
            obtain ⟨a, ha, hr⟩ := hr
            obtain ⟨hlt, ha⟩ := Array.getElem?_eq_some_iff.1 ha
            simp only [Array.size_range] at hlt
            simp only [Array.getElem_range] at ha
            subst ha
            exact ⟨hlt, hr⟩
          obtain ⟨s1, s0, b1, b0⟩ := mkRow_spec hok hx hr'
          have hmem : (⟨piv S, hx⟩ : Fin (2^n)) ∈ toSet n S := by simp [toSet, hp]
          have hbr := ImpSys.card_branch (I := sys n gens hok) hmem
          split at h
          · simp at h
          · next v1 m1 h1 =>
            split at h
            · simp at h
            · next v0 m0 h2 =>
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              have e1 : v1 = (if (sys n gens hok).imp (⟨piv S, hx⟩, true) (⟨piv S, hx⟩, false) then 0
                  else (sys n gens hok).N (toSet n S \ (sys n gens hok).R ⟨piv S, hx⟩ true)) ∧ Inv hok m1 := by
                by_cases hb : r.bad1 = true
                · rw [if_pos hb] at h1
                  simp only [Option.some.injEq, Prod.mk.injEq] at h1
                  rw [if_pos (b1.1 hb)]
                  exact ⟨h1.1.symm, h1.2 ▸ hm⟩
                · rw [if_neg hb] at h1
                  rw [if_neg (fun h => hb (b1.2 h)), ← toSet_diffM hok S r.r1 _ _ s1]
                  exact ih _ _ hm h1
              have e0 : v0 = (if (sys n gens hok).imp (⟨piv S, hx⟩, false) (⟨piv S, hx⟩, true) then 0
                  else (sys n gens hok).N (toSet n S \ (sys n gens hok).R ⟨piv S, hx⟩ false)) ∧ Inv hok m0 := by
                by_cases hb : r.bad0 = true
                · rw [if_pos hb] at h2
                  simp only [Option.some.injEq, Prod.mk.injEq] at h2
                  rw [if_pos (b0.1 hb)]
                  exact ⟨h2.1.symm, h2.2 ▸ e1.2⟩
                · rw [if_neg hb] at h2
                  rw [if_neg (fun h => hb (b0.2 h)), ← toSet_diffM hok S r.r0 _ _ s0]
                  exact ih _ _ e1.2 h2
              have hv : v1 + v0 = (sys n gens hok).N (toSet n S) := by rw [hbr, ← e1.1, ← e0.1]
              refine ⟨hv, fun S' v' h' => ?_⟩
              rw [Std.HashMap.getElem?_insert] at h'
              split_ifs at h' with hS
              · simp only [beq_iff_eq] at hS
                subst hS
                simp only [Option.some.injEq] at h'
                rw [← h', hv]
              · exact e0.2 S' v' h'
        · simp at h

/-- **Certified fixed-point count, up to symmetry and duality.** -/
theorem card_fixed_dual {sy : List SymStep} {piv : ℕ → ℕ} {v : ℕ}
    (h : countDual n gens sy piv = some v) :
    Nat.card {f : D n // ∀ g ∈ gens, gEl n g • f = f} = v := by
  unfold countDual at h
  split_ifs at h with h1
  rw [Bool.and_eq_true, List.all_eq_true] at h1
  obtain ⟨hok, hsy⟩ := h1
  rw [Option.map_eq_some_iff] at h
  obtain ⟨⟨v', m'⟩, h, rfl⟩ := h
  have := (cntR_sound hok (fun S => N_walk hok S sy hsy S S rfl rfl) piv _ _ _
    (fun S v h => by simp at h) h).1
  simp only at this ⊢
  rw [← N_univ hok, this]
  congr 1
  ext x
  simp [toSet, testBit_fullM]

end Dedekind
