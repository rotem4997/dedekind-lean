import Dedekind.Collapse
import DedekindCompute.Gram

/-!
# The compiled evaluation of one interval term is correct
-/

namespace Dedekind.Collapse

open Finset Dedekind.Gram

lemma sumLoop_eq (f : ℕ → ℕ) (n i acc : ℕ) :
    sumLoop f n i acc = acc + ∑ t ∈ range n, f (i + t) := by
  induction n generalizing i acc with
  | zero => simp [sumLoop]
  | succ m ih =>
    rw [sumLoop, ih, sum_range_succ']
    simp only [add_zero, add_assoc, add_comm 1]
    ring_nf

lemma sumTo_eq (n : ℕ) (f : ℕ → ℕ) : sumTo n f = ∑ t ∈ range n, f t := by
  simp [sumTo, sumLoop_eq]

lemma ofFn_get {α : Type*} [Inhabited α] {n : ℕ} (f : Fin n → α) {i : ℕ} (h : i < n) :
    (Array.ofFn f)[i]! = f ⟨i, h⟩ := by
  rw [getElem!_pos _ _ (by simpa using h)]; simp

lemma list_sum_get (l : List ℕ) (F : ℕ → ℕ) :
    ∑ t ∈ range l.length, F l[t]! = (l.map F).sum := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.length_cons, sum_range_succ', List.map_cons, List.sum_cons, ← ih]; simp [add_comm]

lemma ivl_sum (N : ℕ) (le : ℕ → ℕ → Bool) (x y : ℕ) (F : ℕ → ℕ) :
    ∑ t ∈ range (ivl N le x y).size, F (ivl N le x y)[t]! =
      ∑ i ∈ (range N).filter (fun i => (le x i && le i y) = true), F i := by
  unfold ivl
  rw [List.size_toArray]
  simp only [List.getElem!_toArray]
  rw [list_sum_get, ← List.sum_toFinset _ (List.nodup_range.filter _)]
  refine sum_congr ?_ fun _ _ => rfl
  ext; simp

lemma ivl_mem {N : ℕ} {le : ℕ → ℕ → Bool} {x y t : ℕ} (h : t < (ivl N le x y).size) :
    (ivl N le x y)[t]! < N ∧ le x (ivl N le x y)[t]! = true ∧ le (ivl N le x y)[t]! y = true := by
  have hm : (ivl N le x y)[t]! ∈ ivl N le x y := by
    rw [getElem!_pos (ivl N le x y) t h]; exact Array.getElem_mem h
  generalize (ivl N le x y)[t]! = z at hm
  simpa [ivl] using hm

variable {L : Type*} [Lattice L] [Fintype L]

/-- The tables `le, mt, jn` on `0, …, N-1` describe the lattice `L`. -/
structure Rep (N : ℕ) (le : ℕ → ℕ → Bool) (mt jn : ℕ → ℕ → ℕ) (φ : ℕ → L) : Prop where
  bij : Set.BijOn φ (range N : Finset ℕ) Set.univ
  hle : ∀ i < N, ∀ j < N, (le i j = true ↔ φ i ≤ φ j)
  mtlt : ∀ i < N, ∀ j < N, mt i j < N
  hmt : ∀ i < N, ∀ j < N, φ (mt i j) = φ i ⊓ φ j
  jnlt : ∀ i < N, ∀ j < N, jn i j < N
  hjn : ∀ i < N, ∀ j < N, φ (jn i j) = φ i ⊔ φ j

variable {N : ℕ} {le : ℕ → ℕ → Bool} {mt jn : ℕ → ℕ → ℕ} {φ : ℕ → L} (R : Rep N le mt jn φ)

include R

lemma Rep.sum (F : L → ℕ) : ∑ z, F z = ∑ i ∈ range N, F (φ i) := by
  classical
  symm
  refine sum_nbij φ (by simp) R.bij.injOn ?_ fun _ _ => rfl
  simpa using R.bij.surjOn

lemma Rep.sumI {x y : ℕ} (hx : x < N) (hy : y < N) (F : L → ℕ)
    (hF : ∀ z, F z ≠ 0 → φ x ≤ z ∧ z ≤ φ y) :
    ∑ t ∈ range (ivl N le x y).size, F (φ (ivl N le x y)[t]!) = ∑ z, F z := by
  rw [ivl_sum N le x y fun i => F (φ i), R.sum, sum_filter]
  refine sum_congr rfl fun i hi => ?_
  have hi := mem_range.1 hi
  split_ifs with h
  · rfl
  · by_contra h0
    have := hF _ (Ne.symm h0)
    rw [← R.hle _ hx _ hi, ← R.hle _ hi _ hy] at this
    exact h (by simp [this])

lemma Rep.iv_eq {u v : ℕ} (hu : u < N) (hv : v < N) :
    sumTo N (fun w => if le u w && le w v then 1 else 0) = iv (φ u) (φ v) := by
  classical
  rw [sumTo_eq, iv, card_filter, R.sum]
  refine sum_congr rfl fun i hi => ?_
  have hi := mem_range.1 hi
  simp only [Bool.and_eq_true, R.hle _ hu _ hi, R.hle _ hi _ hv]

omit R in
/-- one factor of the Gram entry -/
noncomputable def Ent (x y p q d : L) : ℕ := iv x (d ⊓ p) * iv (d ⊔ q) y

omit [Fintype L] R in
lemma iv_ne [Fintype L] {u v : L} (h : iv u v ≠ 0) : u ≤ v := by
  classical
  obtain ⟨w, hw⟩ := card_pos.1 (Nat.pos_of_ne_zero h)
  simp only [mem_filter] at hw
  exact hw.2.1.trans hw.2.2

omit R in
lemma Ent_ne {x y p q d : L} (h : Ent x y p q d ≠ 0) :
    x ≤ d ∧ d ≤ y ∧ x ≤ p ∧ q ≤ y := by
  have h1 := iv_ne (left_ne_zero_of_mul h)
  have h2 := iv_ne (right_ne_zero_of_mul h)
  exact ⟨h1.trans inf_le_left, le_sup_left.trans h2, h1.trans inf_le_right, le_sup_right.trans h2⟩

omit R in
lemma Gr_ne {x y p q r s : L} (h : Gr x y p q r s ≠ 0) : x ≤ p ∧ q ≤ y ∧ x ≤ r ∧ s ≤ y := by
  obtain ⟨d, _, hd⟩ := exists_ne_zero_of_sum_ne_zero h
  exact ⟨(Ent_ne (left_ne_zero_of_mul hd)).2.2.1, (Ent_ne (left_ne_zero_of_mul hd)).2.2.2,
    (Ent_ne (right_ne_zero_of_mul hd)).2.2⟩

/-- entries of the table of rows -/
lemma Rep.row_get {x y : ℕ} (hx : x < N) (hy : y < N) {ivs : Array (ℕ × ℕ)} {i t p q : ℕ}
    (hi : i < ivs.size) (hp : p < N) (hq : q < N) (e : ivs[i]! = (p, q))
    (ht : t < (ivl N le x y).size) :
    ((rows mt jn (ivl N le x y) (botT N le x) (topT N le y) ivs)[i]!)[t]! =
      Ent (φ x) (φ y) (φ p) (φ q) (φ (ivl N le x y)[t]!) := by
  have hd := (ivl_mem ht).1
  have hi' : i < (rows mt jn (ivl N le x y) (botT N le x) (topT N le y) ivs).size := by
    simpa [rows] using hi
  rw [getElem!_pos (rows mt jn (ivl N le x y) (botT N le x) (topT N le y) ivs) i hi']
  rw [getElem!_pos ivs i hi] at e
  simp only [rows, Array.getElem_map, e]
  rw [ofFn_get _ ht]
  change (botT N le x)[mt (ivl N le x y)[t]! p]! * (topT N le y)[jn (ivl N le x y)[t]! q]! = _
  unfold botT topT
  rw [ofFn_get _ (R.mtlt _ hd _ hp), ofFn_get _ (R.jnlt _ hd _ hq)]
  simp only []
  rw [R.iv_eq hx (R.mtlt _ hd _ hp), R.iv_eq (R.jnlt _ hd _ hq) hy, R.hmt _ hd _ hp,
    R.hjn _ hd _ hq, Ent]

/-- entries of the Gram table -/
lemma Rep.gram_get {x y : ℕ} (hx : x < N) (hy : y < N) {ivs : Array (ℕ × ℕ)} {i j p q r s : ℕ}
    (hi : i < ivs.size) (hj : j < ivs.size) (hp : p < N) (hq : q < N) (hr : r < N) (hs : s < N)
    (ei : ivs[i]! = (p, q)) (ej : ivs[j]! = (r, s)) :
    (gram (ivl N le x y).size
      (rows mt jn (ivl N le x y) (botT N le x) (topT N le y) ivs))[i * ivs.size + j]! =
      Gr (φ x) (φ y) (φ p) (φ q) (φ r) (φ s) := by
  have hsz : (rows mt jn (ivl N le x y) (botT N le x) (topT N le y) ivs).size = ivs.size := by
    simp [rows]
  have hlt : i * ivs.size + j < ivs.size * ivs.size := by nlinarith
  unfold gram
  rw [ofFn_get _ (by rw [hsz]; exact hlt)]
  simp only [hsz]
  have e1 : (i * ivs.size + j) / ivs.size = i := by
    rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hj, add_zero]
  have e2 : (i * ivs.size + j) % ivs.size = j := by
    rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
  rw [e1, e2]
  have hdot : ∀ (k : ℕ) (r s : Array ℕ), Gram.dot k r s = ∑ t ∈ range k, r[t]! * s[t]! :=
    fun k r s => sumTo_eq k fun t => r[t]! * s[t]!
  rw [hdot]
  rw [show Gr (φ x) (φ y) (φ p) (φ q) (φ r) (φ s) =
    ∑ d, Ent (φ x) (φ y) (φ p) (φ q) d * Ent (φ x) (φ y) (φ r) (φ s) d from rfl]
  rw [← R.sumI hx hy _ fun z hz =>
    have h := Ent_ne (left_ne_zero_of_mul hz); ⟨h.1, h.2.1⟩]
  refine sum_congr rfl fun t ht => ?_
  have ht := mem_range.1 ht
  rw [R.row_get hx hy hi hp hq ei ht, R.row_get hx hy hj hr hs ej ht]

/-- **The compiled term is the interval's contribution.** -/
theorem Rep.term_eq {x y : ℕ} (hx : x < N) (hy : y < N) (h : term N le mt jn x y ≠ 0) :
    term N le mt jn x y = K (φ x) (φ y) := by
  unfold term at h ⊢
  simp only [ne_eq, ite_eq_right_iff, Classical.not_imp] at h
  have hok := h.1
  simp only [hok, if_true]
  clear h
  set ivs := pairs le (ivl N le x y)
  set pos := posT N ivs
  have key : ∀ a < (ivl N le x y).size, ∀ b < (ivl N le x y).size, ∀ c < (ivl N le x y).size,
      (lift N mt jn (ivl N le x y) pos a b)[c]! < ivs.size ∧
      ivs[(lift N mt jn (ivl N le x y) pos a b)[c]!]! =
        (mt (ivl N le x y)[a]! (ivl N le x y)[c]!, jn (ivl N le x y)[b]! (ivl N le x y)[c]!) := by
    intro a ha b hb c hc
    simp only [liftOk, List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
      beq_iff_eq] at hok
    exact hok a ha b hb c hc
  clear_value ivs pos
  have step : ∀ a < (ivl N le x y).size, ∀ b < (ivl N le x y).size, ∀ c < (ivl N le x y).size,
      ∀ f < (ivl N le x y).size,
      (gram (ivl N le x y).size
        (rows mt jn (ivl N le x y) (botT N le x) (topT N le y) ivs))[
          (lift N mt jn (ivl N le x y) pos a b)[c]! * ivs.size +
          (lift N mt jn (ivl N le x y) pos b a)[f]!]! =
      Gr (φ x) (φ y) (φ (ivl N le x y)[a]! ⊓ φ (ivl N le x y)[c]!)
        (φ (ivl N le x y)[b]! ⊔ φ (ivl N le x y)[c]!)
        (φ (ivl N le x y)[b]! ⊓ φ (ivl N le x y)[f]!)
        (φ (ivl N le x y)[a]! ⊔ φ (ivl N le x y)[f]!) := by
    intro a ha b hb c hc f hf
    have h1 := key a ha b hb c hc
    have h2 := key b hb a ha f hf
    have ia := (ivl_mem ha).1
    have ib := (ivl_mem hb).1
    have ic := (ivl_mem hc).1
    have jf := (ivl_mem hf).1
    rw [R.gram_get hx hy h1.1 h2.1 (R.mtlt _ ia _ ic) (R.jnlt _ ib _ ic) (R.mtlt _ ib _ jf)
      (R.jnlt _ ia _ jf) h1.2 h2.2, R.hmt _ ia _ ic, R.hjn _ ib _ ic, R.hmt _ ib _ jf,
      R.hjn _ ia _ jf]
  simp only [pairTerm, sumTo_eq]
  let T : L → L → L → L → ℕ := fun a b c f =>
    Gr (φ x) (φ y) (a ⊓ c) (b ⊔ c) (b ⊓ f) (a ⊔ f) *
    Gr (φ x) (φ y) (a ⊓ f) (b ⊔ f) (b ⊓ c) (a ⊔ c)
  have hT : ∀ a b c f, T a b c f ≠ 0 → (φ x ≤ a ∧ a ≤ φ y) ∧ (φ x ≤ b ∧ b ≤ φ y) ∧
      (φ x ≤ c ∧ c ≤ φ y) ∧ (φ x ≤ f ∧ f ≤ φ y) := by
    intro a b c f h
    have := Gr_ne (left_ne_zero_of_mul h)
    simp only [le_inf_iff, sup_le_iff] at this
    tauto
  have e1 : ∀ a b c, ∑ t ∈ range (ivl N le x y).size, T a b c (φ (ivl N le x y)[t]!) =
      ∑ f, T a b c f := fun a b c => R.sumI hx hy _ fun z hz => (hT _ _ _ _ hz).2.2.2
  have e2 : ∀ a b, ∑ t ∈ range (ivl N le x y).size, ∑ f, T a b (φ (ivl N le x y)[t]!) f =
      ∑ c, ∑ f, T a b c f := fun a b => R.sumI hx hy (fun c => ∑ f, T a b c f) fun z hz => by
    obtain ⟨f, _, hf⟩ := exists_ne_zero_of_sum_ne_zero hz
    exact (hT _ _ _ _ hf).2.2.1
  have e3 : ∀ a, ∑ t ∈ range (ivl N le x y).size, ∑ c, ∑ f, T a (φ (ivl N le x y)[t]!) c f =
      ∑ b, ∑ c, ∑ f, T a b c f := fun a =>
    R.sumI hx hy (fun b => ∑ c, ∑ f, T a b c f) fun z hz => by
      obtain ⟨c, _, hc⟩ := exists_ne_zero_of_sum_ne_zero hz
      obtain ⟨f, _, hf⟩ := exists_ne_zero_of_sum_ne_zero hc
      exact (hT _ _ _ _ hf).2.1
  have e4 : ∑ t ∈ range (ivl N le x y).size, ∑ b, ∑ c, ∑ f, T (φ (ivl N le x y)[t]!) b c f =
      ∑ a, ∑ b, ∑ c, ∑ f, T a b c f :=
    R.sumI hx hy (fun a => ∑ b, ∑ c, ∑ f, T a b c f) fun z hz => by
      obtain ⟨b, _, hb⟩ := exists_ne_zero_of_sum_ne_zero hz
      obtain ⟨c, _, hc⟩ := exists_ne_zero_of_sum_ne_zero hb
      obtain ⟨f, _, hf⟩ := exists_ne_zero_of_sum_ne_zero hc
      exact (hT _ _ _ _ hf).1
  rw [show K (φ x) (φ y) = ∑ a, ∑ b, ∑ c, ∑ f, T a b c f from rfl, ← e4]
  refine sum_congr rfl fun a ha => ?_
  rw [← e3]
  refine sum_congr rfl fun b hb => ?_
  rw [← e2]
  refine sum_congr rfl fun c hc => ?_
  rw [← e1]
  refine sum_congr rfl fun f hf => ?_
  simp only [mem_range] at ha hb hc hf
  rw [step a ha b hb c hc f hf, step a ha b hb f hf c hc]

end Dedekind.Collapse
