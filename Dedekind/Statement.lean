import Dedekind.Link
import Mathlib.Data.Fintype.Powerset
import Mathlib.Order.Antichain
import Mathlib.Order.Minimal

/-!
# `M n` in plain Mathlib terms

`M n` is by definition `Nat.card {f : (Fin n → Bool) → Bool // Monotone f}`. Here it is also the `Fintype.card` of that
type, and the number of antichains of subsets of `Fin n`.
-/

namespace Dedekind

open Classical in
/-- An antichain is sent to the monotone function "`v` contains a member"; back by minimal true sets. -/
noncomputable def antichainEquiv (n : ℕ) :
    {A : Finset (Finset (Fin n)) // IsAntichain (· ⊆ ·) (A : Set (Finset (Fin n)))} ≃
      {f : (Fin n → Bool) → Bool // Monotone f} where
  toFun A := ⟨fun v => decide (∃ s ∈ A.1, ∀ i ∈ s, v i = true), fun v w h => by
    intro hv
    simp only [decide_eq_true_eq] at hv ⊢
    obtain ⟨s, hs, hsv⟩ := hv
    exact ⟨s, hs, fun i hi => h i (hsv i hi)⟩⟩
  invFun f := ⟨Finset.univ.filter fun s => Minimal (fun t : Finset (Fin n) => f.1 (fun i => decide (i ∈ t)) = true) s, by
    intro s hs t ht hne hst
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hs ht
    exact hne (le_antisymm hst (ht.2 hs.1 hst))⟩
  left_inv A := by
    obtain ⟨A, hA⟩ := A
    apply Subtype.ext
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨t, ht, hts⟩, hmin⟩
      have : s ≤ t := hmin ⟨t, ht, fun i hi => hi⟩ hts
      rwa [le_antisymm this hts]
    · intro hs
      refine ⟨⟨s, hs, fun i hi => hi⟩, ?_⟩
      rintro t ⟨u, hu, hut⟩ hts
      have hus : u ⊆ s := fun i hi => hts (hut i hi)
      have : u = s := by
        by_contra hne
        exact hA (Finset.mem_coe.2 hu) (Finset.mem_coe.2 hs) hne hus
      subst this; exact hut
  right_inv f := by
    obtain ⟨f, hf⟩ := f
    apply Subtype.ext
    funext v
    rw [Bool.eq_iff_iff]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
    constructor
    · rintro ⟨s, hs, hsv⟩
      refine hf (show (fun i => decide (i ∈ s)) ≤ v from fun i => ?_) hs.1
      intro hi
      exact hsv i (by simpa using hi)
    · intro hv
      let S : Finset (Fin n) := Finset.univ.filter fun i => v i = true
      have hS : f (fun i => decide (i ∈ S)) = true := by
        have : (fun i => decide (i ∈ S)) = v := by funext i; simp [S]
        rw [this]; exact hv
      obtain ⟨m, hm, hmin⟩ := exists_minimal_le_of_wellFoundedLT
        (fun t : Finset (Fin n) => f (fun i => decide (i ∈ t)) = true) S hS
      exact ⟨m, hmin, fun i hi => by simpa [S] using hm hi⟩

/-- `M n` counts the antichains of subsets of an `n`-element set. -/
theorem M_eq_antichains (n : ℕ) :
    M n = Nat.card {A : Finset (Finset (Fin n)) // IsAntichain (· ⊆ ·) (A : Set (Finset (Fin n)))} :=
  (Nat.card_congr (antichainEquiv n)).symm

end Dedekind
