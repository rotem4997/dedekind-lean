import Dedekind.Lat4
import Dedekind.Data.M8job0
import Dedekind.Data.M8job1
import Dedekind.Data.M8job2
import Dedekind.Data.M8job3
import Dedekind.Data.M8job4
import Dedekind.Data.M8job5
import Dedekind.Data.M8job6
import Dedekind.Data.M8job7

/-! The exact value of `M 8`, from the independent jobs. -/

namespace Dedekind.Collapse

open Finset Dedekind.Gram

/-- every interval is an image of its representative -/
lemma r4_ok : ∀ e ∈ P4, (r4 e).1 < 168 ∧ (r4 e).2 < 168 ∧ ∃ p : Equiv.Perm (Fin 4),
    (∀ v, g4 (r4 e).1 v = g4 e.1 (v ∘ p) ∧ g4 (r4 e).2 v = g4 e.2 (v ∘ p)) ∨
    (∀ v, g4 (r4 e).1 v = !(g4 e.2 fun i => !(v (p i))) ∧
      g4 (r4 e).2 v = !(g4 e.1 fun i => !(v (p i)))) := by native_decide

/-- the classes with their sizes cover all the intervals exactly once -/
lemma classes_ok :
    ((P4.map r4).isPerm (J8.flatMap fun e => List.replicate e.2.2.1 (e.1, e.2.1))) = true := by
  native_decide

lemma J8_lt : ∀ e ∈ J8, e.1 < 168 ∧ e.2.1 < 168 := by native_decide

lemma J8_sum : (J8.map fun e => e.2.2.1 * e.2.2.2).sum = 56130437228687557907788 := by
  native_decide

noncomputable def KK (e : ℕ × ℕ) : ℕ := K (φ4 e.1) (φ4 e.2)

lemma P4_mem (e : ℕ × ℕ) : e ∈ P4 ↔ (e.1 < 168 ∧ e.2 < 168) ∧ T4.leF e.1 e.2 = true := by
  obtain ⟨x, y⟩ := e
  simp [P4]

lemma KK_r4 {e : ℕ × ℕ} (he : e ∈ P4) : KK (r4 e) = KK e := by
  obtain ⟨h1, h2, p, h | h⟩ := r4_ok e he
  all_goals obtain ⟨⟨hx, hy⟩, -⟩ := (P4_mem e).1 he
  · have e1 : φ4 (r4 e).1 = permIso p (φ4 e.1) := by
      ext v; rw [φ4_apply h1, (h v).1, ← φ4_apply hx]; rfl
    have e2 : φ4 (r4 e).2 = permIso p (φ4 e.2) := by
      ext v; rw [φ4_apply h2, (h v).2, ← φ4_apply hy]; rfl
    rw [KK, e1, e2, K_iso]; rfl
  · have e1 : φ4 (r4 e).1 = permIso p (neg (φ4 e.2)) := by
      ext v; rw [φ4_apply h1, (h v).1, ← φ4_apply hy]; rfl
    have e2 : φ4 (r4 e).2 = permIso p (neg (φ4 e.1)) := by
      ext v; rw [φ4_apply h2, (h v).2, ← φ4_apply hx]; rfl
    rw [KK, e1, e2, K_iso, K_neg]; rfl

lemma P4_nodup : P4.Nodup := by
  unfold P4
  refine List.Nodup.filter _ ?_
  exact List.Nodup.product (l₁ := List.range 168) (l₂ := List.range 168) List.nodup_range
    List.nodup_range

set_option linter.constructorNameAsVariable false in
lemma M8_eq_sum : M 8 = (P4.map KK).sum := by
  rw [show (8 : ℕ) = 4 + 4 from rfl, M_add_four, rep4.sum, T4_N]
  simp_rw [rep4.sum, T4_N]
  rw [← sum_product', ← List.sum_toFinset _ P4_nodup]
  symm
  refine sum_subset (fun e he => ?_) fun e he hn => ?_
  · have := (P4_mem e).1 (by simpa using he)
    simp [this.1]
  · by_contra h0
    have hle := K_ne h0
    simp only [mem_product, mem_range] at he
    have := (rep4.hle e.1 (by rw [T4_N]; exact he.1) e.2 (by rw [T4_N]; exact he.2)).2 hle
    exact hn (by simpa using (P4_mem e).2 ⟨he, this⟩)

lemma job_app (l l' : List (ℕ × ℕ × ℕ × ℕ)) : job T4 (l ++ l') = (job T4 l && job T4 l') := by
  simp [job]

lemma jobs_ok : job T4 J8 = true := by
  simp only [J8, job_app, job8_0, job8_1, job8_2, job8_3, job8_4, job8_5, job8_6, job8_7,
    Bool.and_self]

lemma job_val {e : ℕ × ℕ × ℕ × ℕ} (he : e ∈ J8) : KK (e.1, e.2.1) = e.2.2.2 := by
  have h := jobs_ok
  simp only [job, List.all_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h
  obtain ⟨h1, h2⟩ := h e he
  obtain ⟨hx, hy⟩ := J8_lt e he
  rw [← h1]
  exact (rep4.term_eq (by rw [T4_N]; exact hx) (by rw [T4_N]; exact hy)
    (by change T4.term e.1 e.2.1 ≠ 0; rw [h1]; exact h2)).symm

lemma sum_flat (F : ℕ × ℕ → ℕ) (l : List (ℕ × ℕ × ℕ × ℕ)) :
    ((l.flatMap fun e => List.replicate e.2.2.1 (e.1, e.2.1)).map F).sum =
      (l.map fun e => e.2.2.1 * F (e.1, e.2.1)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

/-- **The eighth Dedekind number.** -/
theorem M8_exact : M 8 = 56130437228687557907788 := by
  rw [M8_eq_sum, ← J8_sum]
  rw [show P4.map KK = (P4.map r4).map KK by
    rw [List.map_map]; exact List.map_congr_left fun e he => (KK_r4 he).symm]
  rw [((List.isPerm_iff.1 classes_ok).map KK).sum_eq, sum_flat]
  exact congrArg List.sum (List.map_congr_left fun e he => by rw [job_val he])

end Dedekind.Collapse
