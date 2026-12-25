import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-!
# Counting Boolean functions that respect a system of implications

`imp (x,a) (y,b)` is read "if `f x = a` then `f y = b`". For a reflexive, transitive and
contrapositive-closed system, the number of functions on a set `S` that respect the
implications inside `S` satisfies a two-term recursion (`card_branch`), for *every* `S`.
-/

namespace Dedekind

structure ImpSys (α : Type*) where
  imp : α × Bool → α × Bool → Prop
  refl : ∀ l, imp l l
  trans : ∀ {l m k}, imp l m → imp m k → imp l k
  contra : ∀ {x a y b}, imp (x, a) (y, b) → imp (y, !b) (x, !a)

variable {α : Type*} [Fintype α] [DecidableEq α] (I : ImpSys α)

/-- Functions supported on `S` that respect all implications inside `S`. -/
def ImpSys.Sol (S : Finset α) (f : α → Bool) : Prop :=
  (∀ x, x ∉ S → f x = false) ∧
    ∀ x ∈ S, ∀ y ∈ S, ∀ a b, I.imp (x, a) (y, b) → f x = a → f y = b

open Classical in
noncomputable def ImpSys.N (S : Finset α) : ℕ :=
  (Finset.univ.filter (I.Sol S)).card

open Classical in
/-- points whose value is forced by `f x = a` -/
noncomputable def ImpSys.R (x : α) (a : Bool) : Finset α :=
  Finset.univ.filter fun y => ∃ b, I.imp (x, a) (y, b)

variable {I}

lemma ImpSys.N_empty : I.N ∅ = 1 := by
  classical
  unfold ImpSys.N
  rw [Finset.card_eq_one]
  refine ⟨fun _ => false, ?_⟩
  ext f
  simp only [ImpSys.Sol, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
    not_false_eq_true, forall_const, Finset.mem_singleton, IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨fun h => funext h, fun h x => by rw [h]⟩

omit [Fintype α] [DecidableEq α] in
lemma ImpSys.not_both {x a y} (h : ¬ I.imp (x, a) (x, !a)) (h1 : I.imp (x, a) (y, true))
    (h2 : I.imp (x, a) (y, false)) : False :=
  h (I.trans h1 (by simpa using I.contra h2))

open Classical in
lemma ImpSys.card_half {S : Finset α} {x : α} (hx : x ∈ S) (a : Bool) :
    (Finset.univ.filter fun f => I.Sol S f ∧ f x = a).card =
      if I.imp (x, a) (x, !a) then 0 else I.N (S \ I.R x a) := by
  split_ifs with hbad
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro f - ⟨hf, hfx⟩
    have := hf.2 x hx x hx _ _ hbad hfx
    rw [hfx] at this
    cases a <;> simp at this
  · unfold ImpSys.N
    refine Finset.card_bij' (fun f _ y => if y ∈ I.R x a then false else f y)
      (fun g _ y => if y ∈ S ∧ y ∈ I.R x a then decide (I.imp (x, a) (y, true)) else g y) ?_ ?_ ?_ ?_
    · intro f hf
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
      obtain ⟨⟨h0, h1⟩, h2⟩ := hf
      refine ⟨fun y hy => ?_, fun y hy z hz b c hi hb => ?_⟩
      · by_cases hR : y ∈ I.R x a
        · simp [hR]
        · simp only [hR, if_false]
          exact h0 y fun hS => hy (Finset.mem_sdiff.2 ⟨hS, hR⟩)
      · rw [Finset.mem_sdiff] at hy hz
        simp only [hy.2, hz.2, if_false] at hb ⊢
        exact h1 y hy.1 z hz.1 b c hi hb
    · intro g hg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
      obtain ⟨h0, h1⟩ := hg
      have key : ∀ y ∈ S, ∀ b, I.imp (x, a) (y, b) →
          (if y ∈ S ∧ y ∈ I.R x a then decide (I.imp (x, a) (y, true)) else g y) = b := by
        intro y hy b hb
        have hR : y ∈ I.R x a := by simp only [ImpSys.R, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨b, hb⟩
        simp only [hy, hR, and_self, if_true]
        cases b
        · simp only [decide_eq_false_iff_not]
          exact fun h => I.not_both hbad h hb
        · simpa using hb
      refine ⟨⟨fun y hy => ?_, fun y hy z hz b c hi hb => ?_⟩, key x hx a (I.refl _)⟩
      · simp only [hy, false_and, if_false]
        exact h0 y fun h => hy (Finset.mem_sdiff.1 h).1
      · by_cases hyR : y ∈ I.R x a
        · obtain ⟨b', hb'⟩ : ∃ b, I.imp (x, a) (y, b) := by simpa [ImpSys.R] using hyR
          have : b = b' := by rw [← hb]; exact key y hy b' hb'
          subst this
          exact key z hz c (I.trans hb' hi)
        · by_cases hzR : z ∈ I.R x a
          · obtain ⟨c', hc'⟩ : ∃ b, I.imp (x, a) (z, b) := by simpa [ImpSys.R] using hzR
            by_cases hcc : c = c'
            · subst hcc; exact key z hz c hc'
            · exfalso
              have hc2 : c' = !c := by cases c <;> cases c' <;> simp_all
              subst hc2
              apply hyR
              have := I.trans hc' (I.contra hi)
              simp only [ImpSys.R, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨_, this⟩
          · simp only [hyR, hzR, and_false, if_false] at hb ⊢
            exact h1 y (Finset.mem_sdiff.2 ⟨hy, hyR⟩) z (Finset.mem_sdiff.2 ⟨hz, hzR⟩) b c hi hb
    · intro f hf
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
      obtain ⟨⟨h0, h1⟩, h2⟩ := hf
      funext y
      by_cases hR : y ∈ I.R x a
      · by_cases hS : y ∈ S
        · simp only [hS, hR, and_self, if_true]
          obtain ⟨b, hb⟩ : ∃ b, I.imp (x, a) (y, b) := by simpa [ImpSys.R] using hR
          have hfy := h1 x hx y hS a b hb h2
          rw [hfy]
          cases b
          · simp only [decide_eq_false_iff_not]
            exact fun h => I.not_both hbad h hb
          · simpa using hb
        · simp [hS, hR, h0 y hS]
      · simp [hR]
    · intro g hg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
      funext y
      by_cases hR : y ∈ I.R x a
      · simp only [hR, if_true]
        exact (hg.1 y fun h => (Finset.mem_sdiff.1 h).2 hR).symm
      · simp [hR]

open Classical in
theorem ImpSys.card_branch {S : Finset α} {x : α} (hx : x ∈ S) :
    I.N S = (if I.imp (x, true) (x, false) then 0 else I.N (S \ I.R x true)) +
      (if I.imp (x, false) (x, true) then 0 else I.N (S \ I.R x false)) := by
  have h1 := I.card_half hx true
  have h2 := I.card_half hx false
  simp only [Bool.not_true, Bool.not_false] at h1 h2
  rw [← h1, ← h2, ImpSys.N, ← Finset.card_union_of_disjoint]
  · congr 1
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, ← and_or_left]
    cases f x <;> simp
  · rw [Finset.disjoint_left]
    intro f h3 h4
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h3 h4
    rw [h3.2] at h4
    simp at h4

end Dedekind
