import Dedekind.Collapse
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Order.Irreducible

/-!
# The pair product without a table (quotient form of Jäkel's formula)

For a pair `a, b` of a finite distributive lattice, Jäkel's matrices are `α c d = F (a ⊓ c ⊓ d) (b ⊔ c ⊔ d)` and
`β c d = G (b ⊓ c ⊓ d) (a ⊔ c ⊔ d)`.  Summing them over the fibres of `c ↦ (c ⊓ (a ⊓ b), c ⊔ (a ⊔ b))` gives two
smaller square matrices `P, Q`, indexed by the image `L0` of that map, and `tr ((α β) ^ k) = tr ((P Q) ^ k)` for every
`k ≥ 1`, over any commutative semiring (`trace_quotient`).  With `k = 2` this computes every pair term of the formula
for `M (n + 4)` without the Gram table (`K_eq_trace`, `M_add_four_trace`).
`K_Icc` says that the term of `x ≤ y` can be computed inside the lattice `[x, y]`.
-/

namespace Dedekind.Quotient

open Finset Matrix Dedekind.Collapse

/-! ### The statement about fibres -/

section Fibre

variable {R Z A B G : Type*} [CommSemiring R] [Fintype Z] [DecidableEq A] [DecidableEq B] [DecidableEq G]

/-- `Z` is, by `(i, j)`, the fibre product of the images of `i` and of `j` over `G`; the common map to `G` has its
values in `S`. -/
structure Fibred (i : Z → A) (j : Z → B) (u : A → G) (v : B → G) (S : Finset G) : Prop where
  comm : ∀ z, u (i z) = v (j z)
  mem : ∀ z, u (i z) ∈ S
  inj : ∀ z z', i z = i z' → j z = j z' → z = z'
  surj : ∀ z z', u (i z) = v (j z') → ∃ w, i w = i z ∧ j w = j z'

/-- the image of `i` over the group `g` -/
def fib (i : Z → A) (u : A → G) (g : G) : Finset A := (univ.image i).filter fun a => u a = g

/-- `F` summed over the groups -/
def blk (i : Z → A) (u : A → G) (S : Finset G) (F : A → A → R) : Matrix S S R :=
  fun g h => ∑ a ∈ fib i u g, ∑ a' ∈ fib i u h, F a a'

variable {i : Z → A} {j : Z → B} {u : A → G} {v : B → G} {S : Finset G}

lemma Fibred.sum (h : Fibred i j u v S) (H : A → B → R) :
    ∑ z, H (i z) (j z) = ∑ g : S, ∑ a ∈ fib i u g, ∑ b ∈ fib j v g, H a b := by
  classical
  have e : ∀ g : S, ∑ a ∈ fib i u g, ∑ b ∈ fib j v g, H a b = ∑ z with u (i z) = g, H (i z) (j z) := by
    intro g
    rw [← sum_product']
    symm
    refine sum_bij (fun z _ => (i z, j z)) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro z hz
      have hz : u (i z) = g := by simpa using hz
      simp only [fib, mem_product, mem_filter, mem_image, mem_univ, true_and]
      exact ⟨⟨⟨z, rfl⟩, hz⟩, ⟨z, rfl⟩, by rw [← h.comm, hz]⟩
    · intro z _ z' _ e
      exact h.inj z z' (congrArg Prod.fst e) (congrArg Prod.snd e)
    · rintro ⟨a, b⟩ hab
      simp only [fib, mem_product, mem_filter, mem_image, mem_univ, true_and] at hab
      obtain ⟨⟨⟨z, rfl⟩, hz⟩, ⟨z', rfl⟩, hz'⟩ := hab
      obtain ⟨w, hw, hw'⟩ := h.surj z z' (hz.trans hz'.symm)
      exact ⟨w, by simp [hw, hz], by rw [hw, hw']⟩
  rw [sum_congr rfl fun g _ => e g, sum_coe_sort S (fun g => ∑ z with u (i z) = g, H (i z) (j z))]
  exact (sum_fiberwise_of_maps_to (fun z _ => h.mem z) _).symm

lemma trace_pow_comm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (U : Matrix m n R) (V : Matrix n m R) (k : ℕ) : trace ((U * V) ^ (k + 1)) = trace ((V * U) ^ (k + 1)) := by
  have e : ∀ k : ℕ, (U * V) ^ (k + 1) = U * ((V * U) ^ k * V) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ih, pow_succ (V * U) k]; simp only [Matrix.mul_assoc]
  rw [e, trace_mul_comm, Matrix.mul_assoc, ← pow_succ]

/-- **Factorisation over the groups**, for every power. -/
theorem Fibred.trace_pow [DecidableEq Z] (h : Fibred i j u v S) (F : A → A → R) (G' : B → B → R) (k : ℕ) :
    trace ((of (fun z w => F (i z) (i w)) * of (fun z w => G' (j z) (j w))) ^ (k + 1)) =
      trace ((blk i u S F * blk j v S G') ^ (k + 1)) := by
  let U : Matrix Z S R := of fun z g => ∑ a ∈ fib i u g, F (i z) a
  let V : Matrix S Z R := of fun g z => ∑ b ∈ fib j v g, G' b (j z)
  have e1 : of (fun z w => F (i z) (i w)) * of (fun z w => G' (j z) (j w)) = U * V := by
    ext z z'
    simp only [mul_apply, of_apply, U, V]
    rw [h.sum fun a b => F (i z) a * G' b (j z')]
    exact sum_congr rfl fun g _ => (sum_mul_sum _ _ _ _).symm
  have e2 : V * U = blk j v S G' * blk i u S F := by
    ext g g'
    simp only [mul_apply, of_apply, U, V, blk]
    rw [h.sum fun a b => (∑ b' ∈ fib j v g, G' b' b) * ∑ a' ∈ fib i u g', F a a']
    refine sum_congr rfl fun k _ => ?_
    rw [sum_comm, sum_comm (s := fib j v g), sum_mul_sum]
  rw [e1, trace_pow_comm, e2, trace_pow_comm]

end Fibre

/-! ### Distributive lattices -/

section Lattice

variable {R L : Type*} [CommSemiring R] [DistribLattice L] [Fintype L] [DecidableEq L]

/-- elements are separated by the primes below them -/
lemma sep {x y : L} (h : ∀ p : L, SupPrime p → (p ≤ x ↔ p ≤ y)) : x = y := by
  have : Nonempty L := ⟨x⟩
  letI : OrderBot L := Fintype.toOrderBot L
  have key : ∀ {x y : L}, (∀ p : L, SupPrime p → p ≤ x → p ≤ y) → x ≤ y := by
    intro x y h
    obtain ⟨s, hs, hp⟩ := exists_supIrred_decomposition x
    rw [← hs]
    refine Finset.sup_le fun p hps => h p (hp hps).supPrime ?_
    rw [← hs]; exact Finset.le_sup (f := id) hps
  exact le_antisymm (key fun p hp => (h p hp).1) (key fun p hp => (h p hp).2)

/-- the image `L0` of `c ↦ (c ⊓ (a ⊓ b), c ⊔ (a ⊔ b))` -/
def L0 (a b : L) : Finset (L × L) := univ.image fun c => (c ⊓ (a ⊓ b), c ⊔ (a ⊔ b))

/-- the interval `[a ⊓ c, b ⊔ c]` -/
def row (a b c : L) : L × L := (a ⊓ c, b ⊔ c)

/-- the group of an interval -/
def grp (a b : L) (I : L × L) : L × L := (I.1 ⊓ b, I.2 ⊔ a)

lemma fibred (a b : L) : Fibred (row a b) (row b a) (grp a b) (grp b a) (L0 a b) where
  comm c := by
    simp only [row, grp, Prod.mk.injEq]
    exact ⟨by rw [inf_right_comm, inf_assoc b, inf_comm c a, ← inf_assoc, inf_comm b a],
      by rw [sup_right_comm, sup_assoc a, sup_comm c b, ← sup_assoc, sup_comm a b]⟩
  mem c := by
    refine mem_image.2 ⟨c, mem_univ _, ?_⟩
    simp only [row, grp, Prod.mk.injEq]
    exact ⟨by rw [inf_right_comm, inf_comm], by rw [sup_right_comm, sup_comm, sup_comm a b]⟩
  inj c c' h h' := by
    simp only [row, Prod.mk.injEq] at h h'
    exact eq_of_inf_eq_sup_eq (a := a) (by simpa [inf_comm] using h.1) (by simpa [sup_comm] using h'.2)
  surj c c' h := by
    simp only [row, grp, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have h1 : ∀ p : L, p ≤ a ⊓ c ⊓ b ↔ p ≤ b ⊓ c' ⊓ a := fun p => by rw [h1]
    have h2 : ∀ p : L, p ≤ b ⊔ c ⊔ a ↔ p ≤ a ⊔ c' ⊔ b := fun p => by rw [h2]
    have key : ∀ A B C C' : Prop, ((A ∧ C) ∧ B ↔ (B ∧ C') ∧ A) → ((B ∨ C) ∨ A ↔ (A ∨ C') ∨ B) →
        (A ∧ (((A ∧ C) ∨ (B ∧ C')) ∨ (C ∧ C')) ↔ A ∧ C) ∧ (B ∨ (((A ∧ C) ∨ (B ∧ C')) ∨ (C ∧ C')) ↔ B ∨ C) ∧
        (B ∧ (((A ∧ C) ∨ (B ∧ C')) ∨ (C ∧ C')) ↔ B ∧ C') ∧ (A ∨ (((A ∧ C) ∨ (B ∧ C')) ∨ (C ∧ C')) ↔ A ∨ C') := by
      intro A B C C'
      by_cases A <;> by_cases B <;> by_cases C <;> by_cases C' <;> simp [*]
    have k : ∀ p : L, SupPrime p → _ := fun p hp => key (p ≤ a) (p ≤ b) (p ≤ c) (p ≤ c')
      (by simpa only [le_inf_iff] using h1 p) (by simpa only [hp.le_sup] using h2 p)
    refine ⟨(a ⊓ c) ⊔ (b ⊓ c') ⊔ (c ⊓ c'), Prod.ext (sep fun p hp => ?_) (sep fun p hp => ?_),
      Prod.ext (sep fun p hp => ?_) (sep fun p hp => ?_)⟩ <;> simp only [row, le_inf_iff, hp.le_sup]
    exacts [(k p hp).1, (k p hp).2.1, (k p hp).2.2.1, (k p hp).2.2.2]

/-- Jäkel's matrix of the pair `a, b` for the weight `F` -/
def jm (F : L → L → R) (a b : L) : Matrix L L R := of fun c d => F (a ⊓ c ⊓ d) (b ⊔ c ⊔ d)

/-- the same matrix summed over the fibres over `L0` -/
def qm (F : L → L → R) (a b : L) (S : Finset (L × L)) : Matrix S S R :=
  blk (row a b) (grp a b) S fun I I' => F (I.1 ⊓ I'.1) (I.2 ⊔ I'.2)

/-- **The quotient form of the pair product.** -/
theorem trace_quotient (F G : L → L → R) (a b : L) (k : ℕ) :
    trace ((jm F a b * jm G b a) ^ (k + 1)) =
      trace ((qm F a b (L0 a b) * qm G b a (L0 a b)) ^ (k + 1)) := by
  have e : ∀ (F : L → L → R) (a b : L), jm F a b =
      of fun c d => (fun I I' : L × L => F (I.1 ⊓ I'.1) (I.2 ⊔ I'.2)) (row a b c) (row a b d) := by
    intro F a b
    ext c d
    simp only [jm, of_apply, row]
    rw [← inf_inf_distrib_left, ← sup_sup_distrib_left, inf_assoc, sup_assoc]
  have h := (fibred a b).trace_pow (fun I I' : L × L => F (I.1 ⊓ I'.1) (I.2 ⊔ I'.2))
    (fun I I' : L × L => G (I.1 ⊓ I'.1) (I.2 ⊔ I'.2)) k
  rw [← e F a b, ← e G b a] at h
  exact h

/-- the weight `#[x, p] · #[q, y]` -/
noncomputable def wt (x y p q : L) : ℕ := iv x p * iv q y

/-- The six-variable sum as traces of the small matrices. -/
theorem K_eq_trace (x y : L) : K x y =
    ∑ a : L, ∑ b : L, trace ((qm (wt x y) a b (L0 a b) * qm (wt x y) b a (L0 a b)) ^ 2) := by
  unfold K
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [← trace_quotient _ _ a b 1, pow_succ, pow_one, trace]
  refine sum_congr rfl fun c _ => ?_
  rw [diag_apply, mul_apply]
  refine sum_congr rfl fun f _ => ?_
  have e : ∀ c f, (jm (wt x y) a b * jm (wt x y) b a) c f = Gr x y (a ⊓ c) (b ⊔ c) (b ⊓ f) (a ⊔ f) := by
    intro c f
    rw [← γ_eq_Gr, γ, mul_apply]; rfl
  rw [e, e]

/-- The entries of `P Q` are the block sums of the Gram table. -/
theorem qm_mul_qm (x y a b : L) (g h : L0 a b) :
    (qm (wt x y) a b (L0 a b) * qm (wt x y) b a (L0 a b)) g h =
      ∑ I ∈ fib (row a b) (grp a b) g, ∑ J ∈ fib (row b a) (grp b a) h, Gr x y I.1 I.2 J.1 J.2 := by
  let F : L × L → L × L → ℕ := fun I I' => wt x y (I.1 ⊓ I'.1) (I.2 ⊔ I'.2)
  have e : ∀ I ∈ fib (row a b) (grp a b) g, ∀ J ∈ fib (row b a) (grp b a) h, Gr x y I.1 I.2 J.1 J.2 =
      ∑ d : L, F I (row a b d) * F (row b a d) J := by
    intro I hI J hJ
    obtain ⟨c, -, rfl⟩ := mem_image.1 (mem_filter.1 hI).1
    obtain ⟨f, -, rfl⟩ := mem_image.1 (mem_filter.1 hJ).1
    refine sum_congr rfl fun d _ => ?_
    simp only [F, row, wt]
    rw [← inf_inf_distrib_left a c d, ← sup_sup_distrib_left b c d, ← inf_inf_distrib_left b d f,
      ← sup_sup_distrib_left a d f, inf_comm d, inf_comm d, sup_comm d, sup_comm d, inf_assoc, sup_assoc,
      inf_assoc, sup_assoc, inf_comm f d, sup_comm f d]
  rw [mul_apply]
  symm
  calc _ = ∑ I ∈ fib (row a b) (grp a b) g, ∑ J ∈ fib (row b a) (grp b a) h, ∑ d : L,
        F I (row a b d) * F (row b a d) J := sum_congr rfl fun I hI => sum_congr rfl fun J hJ => e I hI J hJ
    _ = ∑ d : L, (∑ I ∈ fib (row a b) (grp a b) g, F I (row a b d)) *
        ∑ J ∈ fib (row b a) (grp b a) h, F (row b a d) J := by
      simp_rw [sum_mul_sum]
      exact (sum_congr rfl fun I _ => sum_comm).trans sum_comm
    _ = _ := by
      rw [(fibred a b).sum fun I' J' => (∑ I ∈ fib (row a b) (grp a b) g, F I I') *
        ∑ J ∈ fib (row b a) (grp b a) h, F J' J]
      refine sum_congr rfl fun k _ => ?_
      rw [← sum_mul_sum]
      exact congrArg₂ _ sum_comm rfl

open Classical in
/-- the sum of the traces over all pairs of the lattice -/
noncomputable def traceSum {L : Type*} [DistribLattice L] [Fintype L] (x y : L) : ℕ :=
  ∑ a : L, ∑ b : L, trace ((qm (wt x y) a b (L0 a b) * qm (wt x y) b a (L0 a b)) ^ 2)

theorem K_eq_traceSum {L : Type*} [DistribLattice L] [Fintype L] (x y : L) : K x y = traceSum x y := by
  classical
  rw [K_eq_trace]; unfold traceSum; congr!

end Lattice

/-! ### Working inside the interval -/

section Interval

variable {L : Type*} [Lattice L] [Fintype L]

lemma iv_eq_zero {u v : L} (h : ¬ u ≤ v) : iv u v = 0 := by
  classical
  unfold iv
  rw [card_eq_zero, filter_eq_empty_iff]
  exact fun w _ hw => h (hw.1.trans hw.2)

noncomputable instance (x y : L) : Fintype (Set.Icc x y) := by classical exact Subtype.fintype _

lemma iv_coe {x y : L} (u v : Set.Icc x y) : iv u v = iv (u : L) v := by
  rw [← card_sub, ← card_sub]
  exact Nat.card_congr ⟨fun w => ⟨w.1.1, w.2.1, w.2.2⟩,
    fun w => ⟨⟨w.1, u.2.1.trans w.2.1, w.2.2.trans v.2.2⟩, w.2.1, w.2.2⟩, fun _ => rfl, fun _ => rfl⟩

lemma sum_Icc {x y : L} (H : L → ℕ) (h : ∀ z, ¬ (x ≤ z ∧ z ≤ y) → H z = 0) :
    ∑ z, H z = ∑ z : Set.Icc x y, H z := by
  classical
  symm
  refine sum_bij_ne_zero (fun z _ _ => (z : L)) (fun _ _ _ => mem_univ _) (fun _ _ _ _ _ _ e => Subtype.ext e) ?_
    (fun _ _ _ => rfl)
  intro z _ hz
  exact ⟨⟨z, not_not.1 fun hn => hz (h z hn)⟩, mem_univ _, hz, rfl⟩

/-- The term of `x ≤ y` is the full sum of the lattice `[x, y]`. -/
theorem K_Icc {x y : L} (h : x ≤ y) :
    K x y = K (⟨x, le_rfl, h⟩ : Set.Icc x y) ⟨y, h, le_rfl⟩ := by
  rw [← J_eq_K, ← J_eq_K]
  unfold J
  have z1 : ∀ {p q r : L}, ¬ (x ≤ p ∧ x ≤ q ∧ x ≤ r) → iv x (p ⊓ q ⊓ r) = 0 := fun hn =>
    iv_eq_zero fun hl => hn (by simpa [and_assoc] using hl)
  have z2 : ∀ {p q r : L}, ¬ (p ≤ y ∧ q ≤ y ∧ r ≤ y) → iv (p ⊔ q ⊔ r) y = 0 := fun hn =>
    iv_eq_zero fun hl => hn (by simpa [and_assoc] using hl)
  have van : ∀ a b c d e f : L, ¬ ((x ≤ a ∧ x ≤ b ∧ x ≤ c ∧ x ≤ d ∧ x ≤ e ∧ x ≤ f) ∧
      a ≤ y ∧ b ≤ y ∧ c ≤ y ∧ d ≤ y ∧ e ≤ y ∧ f ≤ y) →
      (iv x (a ⊓ c ⊓ d) * iv x (a ⊓ e ⊓ f) * iv x (b ⊓ c ⊓ e) * iv x (b ⊓ d ⊓ f)) *
      (iv (a ⊔ c ⊔ e) y * iv (a ⊔ d ⊔ f) y * iv (b ⊔ c ⊔ d) y * iv (b ⊔ e ⊔ f) y) = 0 := by
    intro a b c d e f hn
    by_contra h0
    simp only [mul_eq_zero, not_or] at h0
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, -⟩, ⟨⟨h5, h6⟩, h7⟩, -⟩ := h0
    have h1 := not_not.1 (mt z1 h1)
    have h2 := not_not.1 (mt z1 h2)
    have h3 := not_not.1 (mt z1 h3)
    have h5 := not_not.1 (mt z2 h5)
    have h6 := not_not.1 (mt z2 h6)
    have h7 := not_not.1 (mt z2 h7)
    exact hn (by tauto)
  rw [sum_Icc (x := x) (y := y) _ fun a hn => ?_]
  · refine sum_congr rfl fun a _ => ?_
    rw [sum_Icc (x := x) (y := y) _ fun b hn => ?_]
    · refine sum_congr rfl fun b _ => ?_
      rw [sum_Icc (x := x) (y := y) _ fun c hn => ?_]
      · refine sum_congr rfl fun c _ => ?_
        rw [sum_Icc (x := x) (y := y) _ fun d hn => ?_]
        · refine sum_congr rfl fun d _ => ?_
          rw [sum_Icc (x := x) (y := y) _ fun e hn => ?_]
          · refine sum_congr rfl fun e _ => ?_
            rw [sum_Icc (x := x) (y := y) _ fun f hn => van _ _ _ _ _ _ (by tauto)]
            refine sum_congr rfl fun f _ => ?_
            simp only [iv_coe]; rfl
          · exact sum_eq_zero fun f _ => van _ _ _ _ _ _ (by tauto)
        · exact sum_eq_zero fun e _ => sum_eq_zero fun f _ => van _ _ _ _ _ _ (by tauto)
      · exact sum_eq_zero fun d _ => sum_eq_zero fun e _ => sum_eq_zero fun f _ => van _ _ _ _ _ _ (by tauto)
    · exact sum_eq_zero fun c _ => sum_eq_zero fun d _ => sum_eq_zero fun e _ => sum_eq_zero fun f _ =>
        van _ _ _ _ _ _ (by tauto)
  · exact sum_eq_zero fun b _ => sum_eq_zero fun c _ => sum_eq_zero fun d _ => sum_eq_zero fun e _ =>
      sum_eq_zero fun f _ => van _ _ _ _ _ _ (by tauto)

lemma K_eq_zero {x y : L} (h : ¬ x ≤ y) : K x y = 0 := by
  unfold K
  refine sum_eq_zero fun a _ => sum_eq_zero fun b _ => sum_eq_zero fun c _ => sum_eq_zero fun f _ => ?_
  refine mul_eq_zero_of_left (sum_eq_zero fun d _ => ?_) _
  by_cases h1 : x ≤ d ⊓ (a ⊓ c)
  · by_cases h2 : d ⊔ (b ⊔ c) ≤ y
    · exact absurd ((h1.trans inf_le_left).trans (le_sup_left.trans h2)) h
    · rw [iv_eq_zero h2]; simp
  · rw [iv_eq_zero h1]; simp

end Interval

instance {L : Type*} [DistribLattice L] (x y : L) : DistribLattice (Set.Icc x y) :=
  { (inferInstance : Lattice (Set.Icc x y)) with
    le_sup_inf := fun a b c => (le_sup_inf : ((a : L) ⊔ b) ⊓ ((a : L) ⊔ c) ≤ (a : L) ⊔ (b : L) ⊓ c) }

instance {A B : Type*} [Preorder A] [DistribLattice B] : DistribLattice (A →o B) :=
  { (inferInstance : Lattice (A →o B)) with
    le_sup_inf := fun f g h a => (le_sup_inf : (f a ⊔ g a) ⊓ (f a ⊔ h a) ≤ f a ⊔ g a ⊓ h a) }

open Classical in
/-- **`M (n + 4)` without a table**: one trace of small matrices for every pair in every interval. -/
theorem M_add_four_trace (n : ℕ) : M (n + 4) =
    ∑ x : (Fin n → Bool) →o Bool, ∑ y : (Fin n → Bool) →o Bool,
      if h : x ≤ y then traceSum (⟨x, le_rfl, h⟩ : Set.Icc x y) ⟨y, h, le_rfl⟩ else 0 := by
  rw [M_add_four]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  split_ifs with h
  · rw [K_Icc h]; exact K_eq_traceSum _ _
  · exact K_eq_zero h

end Dedekind.Quotient
