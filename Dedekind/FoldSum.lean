import Dedekind.Grid
import DedekindHalf.Fold

/-!
# The compiled sums of `DedekindHalf.Fold` are the sums over the lattice
-/

namespace Dedekind.Collapse

open Finset Dedekind.Gram Dedekind.Grid Dedekind.Fold

/-! ### Loops -/

lemma cntLoop_eq (b : Bool) (X : Array UInt64) (m : UInt64) (k i acc : ℕ) :
    cntLoop b X m k i acc = acc + ∑ t ∈ range k, if leB b X[i + t]! m = true then 1 else 0 := by
  induction k generalizing i acc with
  | zero => simp [cntLoop]
  | succ k ih =>
    rw [cntLoop, ih, sum_range_succ']
    simp only [add_zero, add_assoc, add_comm 1]
    ring_nf

lemma addLoop_eq (b : Bool) (X : Array UInt64) (v : Array ℕ) (m : UInt64) (k i acc : ℕ) :
    addLoop b X v m k i acc = acc + ∑ t ∈ range k, if leB b X[i + t]! m = true then v[i + t]! else 0 := by
  induction k generalizing i acc with
  | zero => simp [addLoop]
  | succ k ih =>
    rw [addLoop, ih, sum_range_succ']
    simp only [add_zero, add_assoc, add_comm 1]
    ring_nf

lemma twLoop_eq (D : Array UInt64) (H F G : Array ℕ) (c : UInt64) (k i acc : ℕ) :
    twLoop D H F G c k i acc = acc + ∑ t ∈ range k, F[posOf H (D[i + t]! &&& c)]! * G[posOf H (D[i + t]! ||| c)]! := by
  induction k generalizing i acc with
  | zero => simp [twLoop]
  | succ k ih =>
    rw [twLoop, ih, sum_range_succ']
    simp only [add_zero, add_assoc, add_comm 1]
    ring_nf

lemma dotLoop_eq (P Q : ByteArray) (l : Array ℕ) (k i acc : ℕ) :
    dotLoop P Q l k i acc = acc + ∑ t ∈ range k, bget P l[i + t]! * bget Q l[i + t]! := by
  induction k generalizing i acc with
  | zero => simp [dotLoop]
  | succ k ih =>
    rw [dotLoop, ih, sum_range_succ']
    simp only [add_zero, add_assoc, add_comm 1]
    ring_nf

lemma rowLoop_eq (P Q : ByteArray) (m j : Array ℕ) (k i acc : ℕ) :
    rowLoop P Q m j k i acc = acc + ∑ t ∈ range k, bget P m[i + t]! * bget Q j[i + t]! := by
  induction k generalizing i acc with
  | zero => simp [rowLoop]
  | succ k ih =>
    rw [rowLoop, ih, sum_range_succ']
    simp only [add_zero, add_assoc, add_comm 1]
    ring_nf

lemma psum_eq (n : ℕ) (f : ℕ → ℕ) : psum n f = ∑ i ∈ range n, f i := by
  unfold psum
  simp only [sumTo_eq]
  have h : ∀ k ∈ range 16, ((Array.ofFn (n := 16) fun k => Task.spawn fun _ =>
      ∑ i ∈ range n, if i % 16 = k.1 then f i else 0)[k]!).get = ∑ i ∈ range n, if i % 16 = k then f i else 0 := by
    intro k hk
    rw [ofFn_get _ (mem_range.1 hk)]; rfl
  rw [sum_congr rfl h, sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_ite_eq, if_pos (mem_range.2 (Nat.mod_lt _ (by norm_num)))]

lemma parr_get {α : Type} [Inhabited α] {n : ℕ} (f : ℕ → α) {i : ℕ} (h : i < n) : (parr n f)[i]! = f i := by
  unfold parr
  simp only
  rw [ofFn_get _ h]
  simp only
  rw [ofFn_get _ (Nat.mod_lt _ (by norm_num))]
  show (Array.ofFn (n := n) fun j => if j.1 % 16 = i % 16 then f j.1 else default)[i]! = _
  rw [ofFn_get _ h]
  simp

lemma bget_brow {n : ℕ} (f : ℕ → ℕ) {i : ℕ} (h : i < n) : bget (brow n f) i = f i % 256 := by
  unfold bget brow
  show ((Array.ofFn (n := n) fun i => (f i.1).toUInt8)[i]!).toNat = _
  rw [ofFn_get _ h]
  simp

lemma filter_sum (N : ℕ) (P : ℕ → Bool) (F : ℕ → ℕ) :
    ∑ t ∈ range ((List.range N).filter P).toArray.size, F ((List.range N).filter P).toArray[t]! =
      ∑ i ∈ range N, if P i = true then F i else 0 := by
  rw [List.size_toArray]
  simp only [List.getElem!_toArray]
  rw [list_sum_get, ← List.sum_toFinset _ (List.nodup_range.filter _), ← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext; simp

lemma map_get {α β : Type*} [Inhabited α] [Inhabited β] (X : Array α) (f : α → β) {t : ℕ} (h : t < X.size) :
    (X.map f)[t]! = f X[t]! := by
  rw [getElem!_pos _ _ (by simpa using h), getElem!_pos X t h]; simp

lemma sum_modEq {ι : Type*} {s : Finset ι} {f g : ι → ℕ} {n : ℕ} (h : ∀ i ∈ s, f i ≡ g i [MOD n]) :
    ∑ i ∈ s, f i ≡ ∑ i ∈ s, g i [MOD n] := by
  show _ % _ = _ % _
  rw [sum_nat_mod, sum_nat_mod s n g]
  exact congrArg (· % n) (sum_congr rfl h)

/-! ### The tables for a lattice -/

/-- the masks `D` describe the lattice in the order chosen by `b` -/
structure MRep {L : Type*} [Lattice L] [Fintype L] (b : Bool) (D : Array UInt64) (H : Array ℕ) (φ : ℕ → L) : Prop where
  bij : Set.BijOn φ (range D.size : Finset ℕ) Set.univ
  hle : ∀ i < D.size, ∀ j < D.size, (leB b D[i]! D[j]! = true ↔ φ i ≤ φ j)
  mtlt : ∀ i < D.size, ∀ j < D.size, posOf H (opB b D[i]! D[j]!) < D.size
  hmt : ∀ i < D.size, ∀ j < D.size, φ (posOf H (opB b D[i]! D[j]!)) = φ i ⊓ φ j

section
variable {L : Type*} [Lattice L] [Fintype L] {b : Bool} {D : Array UInt64} {H : Array ℕ} {φ : ℕ → L}

lemma MRep.sum (R : MRep b D H φ) (F : L → ℕ) : ∑ z, F z = ∑ i ∈ range D.size, F (φ i) := by
  classical
  symm
  refine sum_nbij φ (by simp) R.bij.injOn ?_ fun _ _ => rfl
  simpa using R.bij.surjOn

open Classical in
/-- number of elements between `x` and `u` -/
noncomputable def bt (x u : L) : ℕ := ∑ p : L, if x ≤ p ∧ p ≤ u then 1 else 0

open Classical in
lemma FF_eq (u v : L) : FF u v = ∑ x : L, if x ≤ u ⊓ v then bt x u * bt x v else 0 := by
  unfold FF dn
  have h1 : ∀ x : L, (if x ≤ u ⊓ v then bt x u * bt x v else 0) =
      ∑ q : L, ∑ p : L, if (q ≤ v ∧ p ≤ u) ∧ x ≤ p ⊓ q then 1 else 0 := by
    intro x
    split_ifs with hx
    · unfold bt
      rw [mul_comm, sum_mul_sum]
      refine sum_congr rfl fun q _ => sum_congr rfl fun p _ => ?_
      rw [le_inf_iff]
      by_cases a1 : x ≤ q <;> by_cases a2 : q ≤ v <;> by_cases a3 : x ≤ p <;> by_cases a4 : p ≤ u <;>
        simp [a1, a2, a3, a4]
    · symm
      refine sum_eq_zero fun q _ => sum_eq_zero fun p _ => if_neg ?_
      rintro ⟨⟨h2, h3⟩, h4⟩
      have h4 := le_inf_iff.1 h4
      exact hx (le_inf (h4.1.trans h3) (h4.2.trans h2))
  rw [sum_congr rfl fun x _ => h1 x, sum_comm]
  refine sum_congr rfl fun q _ => ?_
  rw [sum_comm]
  split_ifs with hq
  · refine sum_congr rfl fun p _ => ?_
    split_ifs with hp <;> simp [hq, hp]
  · simp [hq]

lemma quadB_get (R : MRep b D H φ) {u v : ℕ} (hu : u < D.size) (hv : v < D.size) :
    bget (quadB b D H)[u]! v = FF (φ u) (φ v) % 256 := by
  classical
  -- the interval table
  have hI : ∀ u < D.size, ∀ x < D.size, bget (parr D.size fun u =>
      let X := (parr D.size (lst b D))[u]!.map fun i => D[i]!
      brow D.size fun x => if leB b D[x]! D[u]! then cntLoop (!b) X D[x]! X.size 0 0 else 0)[u]! x =
      (if φ x ≤ φ u then bt (φ x) (φ u) else 0) % 256 := by
    intro u hu x hx
    rw [parr_get _ hu]
    simp only
    rw [bget_brow _ hx, parr_get _ hu]
    congr 1
    refine if_congr (R.hle x hx u hu) ?_ rfl
    rw [cntLoop_eq, zero_add, bt, R.sum, Array.size_map]
    have : ∀ t ∈ range (lst b D u).size, (if leB (!b) ((lst b D u).map fun i => D[i]!)[0 + t]! D[x]! = true then 1 else 0) =
        (fun i => if leB (!b) D[i]! D[x]! = true then 1 else 0) (lst b D u)[t]! := by
      intro t ht
      rw [zero_add, map_get _ _ (mem_range.1 ht)]
    rw [sum_congr rfl this]
    refine (filter_sum D.size (fun x => leB b D[x]! D[u]!)
      (fun i => if leB (!b) D[i]! D[x]! = true then 1 else 0)).trans ?_
    refine sum_congr rfl fun p hp => ?_
    have hp := mem_range.1 hp
    have e : leB (!b) D[p]! D[x]! = leB b D[x]! D[p]! := by
      cases b
      · simp only [leB, Bool.not_false, if_true, Bool.false_eq_true, if_false, UInt64.and_comm]
      · simp only [leB, Bool.not_true, if_true, Bool.false_eq_true, if_false, UInt64.and_comm]
    have h1 := R.hle p hp u hu
    have h2 := R.hle x hx p hp
    simp only [e, h1, h2]
    by_cases a1 : φ x ≤ φ p <;> by_cases a2 : φ p ≤ φ u <;> simp [a1, a2]
  unfold quadB
  simp only
  rw [parr_get _ hu]
  simp only at hI
  generalize (parr D.size fun u => brow D.size fun x => _) = I at hI ⊢
  rw [bget_brow _ hv, dotLoop_eq, zero_add, parr_get _ (R.mtlt u hu v hv), FF_eq, R.sum]
  simp only [zero_add]
  unfold lst
  rw [filter_sum D.size (fun x => leB b D[x]! D[posOf H (opB b D[u]! D[v]!)]!)
    (fun x => bget I[u]! x * bget I[v]! x)]
  refine sum_modEq fun x hx => ?_
  have hx := mem_range.1 hx
  have h1 := R.hle x hx _ (R.mtlt u hu v hv)
  rw [R.hmt u hu v hv] at h1
  simp only [h1]
  split_ifs with h2
  · have h3 := le_inf_iff.1 h2
    refine Nat.ModEq.mul ?_ ?_
    · have := hI u hu x hx
      rw [if_pos h3.1] at this
      show _ % _ = _ % _
      rw [this, Nat.mod_mod]
    · have := hI v hv x hx
      rw [if_pos h3.2] at this
      show _ % _ = _ % _
      rw [this, Nat.mod_mod]
  · rfl

/-- **The fast evaluation of `count_grid`.** -/
theorem gridB_modEq (R : MRep true D H φ) (R' : MRep (L := Lᵒᵈ) false D H fun i => OrderDual.toDual (φ i)) :
    gridB D H ≡ Nat.card {g : (Fin 4 → Bool) →o L // Inv4 g} [MOD 256] := by
  classical
  have e : ∑ a : L, ∑ b : L, ∑ c : L, FF (a ⊓ c) (b ⊓ c) * GG (a ⊔ c) (b ⊔ c) =
      ∑ c : L, ∑ a : L, ∑ b : L, FF (a ⊓ c) (b ⊓ c) * GG (a ⊔ c) (b ⊔ c) := by
    rw [sum_congr rfl fun a _ => sum_comm, sum_comm]
  rw [count_grid, e, R.sum]
  unfold gridB
  simp only [psum_eq]
  refine sum_modEq fun c hc => ?_
  have hc := mem_range.1 hc
  rw [sumTo_eq, R.sum]
  refine sum_modEq fun a ha => ?_
  have ha := mem_range.1 ha
  rw [rowLoop_eq, zero_add, R.sum]
  refine sum_modEq fun d hd => ?_
  have hd := mem_range.1 hd
  rw [zero_add, ofFn_get _ ha, ofFn_get _ hd, ofFn_get _ ha, ofFn_get _ hd]
  have m1 := R.mtlt a ha c hc
  have m2 := R.mtlt d hd c hc
  have j1 := R'.mtlt a ha c hc
  have j2 := R'.mtlt d hd c hc
  have q1 := quadB_get R m1 m2
  have q2 := quadB_get R' j1 j2
  rw [R.hmt a ha c hc, R.hmt d hd c hc] at q1
  rw [R'.hmt a ha c hc, R'.hmt d hd c hc] at q2
  refine Nat.ModEq.mul ?_ ?_
  · show _ % _ = _ % _
    exact (congrArg (· % 256) q1).trans (Nat.mod_mod _ _)
  · show _ % _ = _ % _
    exact (congrArg (· % 256) q2).trans (Nat.mod_mod _ _)

/-! ### The twisted sum -/

open Classical in
/-- `∑ p ≤ u, #{x ≤ p ⊓ σ p : σ x = x}` -/
noncomputable def HH (σ : L → L) (u : L) : ℕ :=
  ∑ p : L, if p ≤ u then ∑ x : L, if σ x = x ∧ x ≤ p ⊓ σ p then 1 else 0 else 0

lemma half1_get (R : MRep b D H φ) {σ : L → L} {sg : Array ℕ} (hs : ∀ i < D.size, sg[i]! < D.size)
    (hσ : ∀ i < D.size, φ sg[i]! = σ (φ i)) {u : ℕ} (hu : u < D.size) :
    (half1 b D H sg (fixd D.size sg))[u]! = HH σ (φ u) % 256 := by
  classical
  unfold half1
  simp only
  rw [parr_get _ hu, addLoop_eq, zero_add, HH, R.sum]
  congr 1
  refine sum_congr rfl fun p hp => ?_
  have hp := mem_range.1 hp
  rw [zero_add]
  refine if_congr (R.hle p hp u hu) ?_ rfl
  have hq := R.mtlt p hp _ (hs p hp)
  rw [parr_get _ hp, parr_get _ hq, cntLoop_eq, zero_add, R.sum]
  have : ∀ t ∈ range (fixd D.size sg).size,
      (if leB b ((fixd D.size sg).map fun i => D[i]!)[0 + t]! D[posOf H (opB b D[p]! D[sg[p]!]!)]! = true then 1 else 0) =
        (fun i => if leB b D[i]! D[posOf H (opB b D[p]! D[sg[p]!]!)]! = true then 1 else 0) (fixd D.size sg)[t]! := by
    intro t ht
    rw [zero_add, map_get _ _ (mem_range.1 ht)]
  rw [sum_congr rfl this]
  refine (filter_sum D.size (fun i => sg[i]! == i)
    (fun i => if leB b D[i]! D[posOf H (opB b D[p]! D[sg[p]!]!)]! = true then 1 else 0)).trans ?_
  refine sum_congr rfl fun x hx => ?_
  have hx := mem_range.1 hx
  have h1 := R.hle x hx _ hq
  rw [R.hmt p hp _ (hs p hp), hσ p hp] at h1
  have h2 : (sg[x]! == x) = true ↔ σ (φ x) = φ x := by
    rw [beq_iff_eq, ← hσ x hx]
    exact ⟨fun h => by rw [h], fun h => R.bij.injOn (by simpa using hs x hx) (by simpa using hx) h⟩
  simp only [h1, h2]
  by_cases a1 : σ (φ x) = φ x <;> by_cases a2 : φ x ≤ φ p ⊓ σ (φ p) <;> simp [a1, a2]

open Classical in
theorem twist_modEq (R : MRep true D H φ) (R' : MRep (L := Lᵒᵈ) false D H fun i => OrderDual.toDual (φ i))
    {σ : L → L} {sg : Array ℕ} (hs : ∀ i < D.size, sg[i]! < D.size) (hσ : ∀ i < D.size, φ sg[i]! = σ (φ i)) :
    twist D H sg ≡ ∑ c : L, (if σ c = c then ∑ a : L, HH σ (a ⊓ c) *
      HH (L := Lᵒᵈ) (fun x => OrderDual.toDual (σ (OrderDual.ofDual x))) (OrderDual.toDual (a ⊔ c)) else 0) [MOD 256] := by
  rw [R.sum]
  unfold twist
  simp only [psum_eq]
  have hfix : ∀ F : ℕ → ℕ, ∑ t ∈ range (fixd D.size sg).size, F (fixd D.size sg)[t]! =
      ∑ i ∈ range D.size, if (sg[i]! == i) = true then F i else 0 := fun F => filter_sum _ _ F
  rw [hfix fun i => twLoop D H _ _ D[i]! D.size 0 0]
  refine sum_modEq fun c hc => ?_
  have hc := mem_range.1 hc
  have h2 : (sg[c]! == c) = true ↔ σ (φ c) = φ c := by
    rw [beq_iff_eq, ← hσ c hc]
    exact ⟨fun h => by rw [h], fun h => R.bij.injOn (by simpa using hs c hc) (by simpa using hc) h⟩
  simp only [h2]
  split_ifs
  · rw [twLoop_eq, zero_add, R.sum]
    refine sum_modEq fun a ha => ?_
    have ha := mem_range.1 ha
    rw [zero_add]
    have q1 := half1_get R hs hσ (R.mtlt a ha c hc)
    have q2 := half1_get R' (σ := fun x => OrderDual.toDual (σ (OrderDual.ofDual x))) hs
      (fun i hi => congrArg OrderDual.toDual (hσ i hi)) (R'.mtlt a ha c hc)
    rw [R.hmt a ha c hc] at q1
    rw [R'.hmt a ha c hc] at q2
    refine Nat.ModEq.mul ?_ ?_
    · show _ % _ = _ % _
      exact (congrArg (· % 256) q1).trans (Nat.mod_mod _ _)
    · show _ % _ = _ % _
      exact (congrArg (· % 256) q2).trans (Nat.mod_mod _ _)
  · rfl

end

end Dedekind.Collapse
