import Dedekind.Rot
import DedekindRot

/-!
# The numbered list of masks describes the lattice of monotone functions of six variables
-/

namespace Dedekind.Rot

open Finset Dedekind.Gram Dedekind.Grid Dedekind.Collapse Dedekind.Fold

/-! ### Operations on masks -/

lemma toNat_ofNat64 {k : ℕ} (hk : k < 64) : (k.toUInt64).toNat = k := by
  show (UInt64.ofNat k).toNat = k
  rw [UInt64.toNat_ofNat']; omega

lemma pt_zero {x : ℕ} (hx : x < 64) : pt 0 x = false := by
  rw [pt_eq _ hx]; exact Nat.zero_testBit x

lemma pt_not (m : UInt64) {x : ℕ} (hx : x < 64) : pt (~~~m) x = !pt m x := by
  have h : ∀ y, y < 64 → pt (~~~(0 : UInt64)) y = true := by decide
  have e : ~~~m = m ^^^ ~~~0 := UInt64.eq_of_toBitVec_eq (by ext i hi; simp)
  rw [e, pt_eq _ hx, UInt64.toNat_xor, Nat.testBit_xor, ← pt_eq _ hx, ← pt_eq _ hx, h x hx]; simp

lemma pt_shr (m : UInt64) {k x : ℕ} (hk : k < 64) (hx : x < 64) :
    pt (m >>> k.toUInt64) x = (decide (x + k < 64) && pt m (x + k)) := by
  rw [pt_eq _ hx, UInt64.toNat_shiftRight, toNat_ofNat64 hk, Nat.mod_eq_of_lt hk, Nat.testBit_shiftRight, Nat.add_comm k x]
  by_cases h : x + k < 64
  · rw [pt_eq _ h]; simp [h]
  · simp only [h, decide_false, Bool.false_and]
    exact Nat.testBit_lt_two_pow (lt_of_lt_of_le m.toNat_lt (Nat.pow_le_pow_right (by norm_num) (by omega)))

lemma pt_shl (m : UInt64) {k x : ℕ} (hk : k < 64) (hx : x < 64) :
    pt (m <<< k.toUInt64) x = (decide (k ≤ x) && pt m (x - k)) := by
  rw [pt_eq _ hx, UInt64.toNat_shiftLeft, toNat_ofNat64 hk, Nat.mod_eq_of_lt hk, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft,
    pt_eq _ (by omega : x - k < 64)]
  simp [hx]

lemma pt_one {k x : ℕ} (hk : k < 64) (hx : x < 64) : pt ((1 : UInt64) <<< k.toUInt64) x = decide (x = k) := by
  rw [pt_shl _ hk hx]
  have h : ∀ y < 64, pt 1 y = decide (y = 0) := by decide
  rw [h _ (by omega)]
  by_cases h1 : k ≤ x <;> by_cases h2 : x = k <;> simp [h1, h2] <;> omega

lemma pt_mkM (f : ℕ → Bool) {x : ℕ} (hx : x < 64) : ∀ (k : ℕ) (a : UInt64), k ≤ 64 →
    pt (mkM f k a) x = (pt a x || (decide (x < k) && f x))
  | 0, a, _ => by simp [mkM]
  | k + 1, a, hk => by
    rw [mkM, pt_mkM f hx k _ (by omega)]
    have h1 : decide (x < k + 1) = (decide (x < k) || decide (x = k)) := by
      by_cases h1 : x < k <;> by_cases h2 : x = k <;> simp [h1, h2] <;> omega
    rw [h1]
    by_cases h2 : x = k
    · subst h2
      cases hf : f x <;> simp [pt_or _ _ hx, pt_one hx hx]
    · split_ifs with h
      · rw [pt_or _ _ hx, pt_one (by omega) hx]; simp [h2]
      · simp [h2]

lemma pt_mkM' (f : ℕ → Bool) {x : ℕ} (hx : x < 64) : pt (mkM f 64 0) x = f x := by
  rw [pt_mkM f hx 64 0 le_rfl, pt_zero hx]; simp [hx]

lemma swT_get {e x : ℕ} (he : e < 64) (hx : x < 64) : pt swT[e]! x = (x.testBit (e / 8) && !x.testBit (e % 8)) := by
  unfold swT; rw [ofFn_get _ he, pt_mkM' _ hx]

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 100000 in
lemma sw_facts : ∀ j < 6, ∀ i < 6, i < j → 2 ^ j - 2 ^ i < 64 ∧ ∀ x < 64,
    ((x.testBit i = true ∧ x.testBit j = false) → x + (2 ^ j - 2 ^ i) < 64 ∧ swapP i j x = x + (2 ^ j - 2 ^ i)) ∧
    ((x.testBit i = false ∧ x.testBit j = true) → 2 ^ j - 2 ^ i ≤ x ∧ swapP i j x = x - (2 ^ j - 2 ^ i) ∧
      (x - (2 ^ j - 2 ^ i)).testBit i = true ∧ (x - (2 ^ j - 2 ^ i)).testBit j = false) ∧
    (x.testBit i = x.testBit j → swapP i j x = x ∧ (2 ^ j - 2 ^ i ≤ x →
      ((x - (2 ^ j - 2 ^ i)).testBit i && !(x - (2 ^ j - 2 ^ i)).testBit j) = false)) ∧
    ((x.testBit i = true ∧ x.testBit j = false) → 2 ^ j - 2 ^ i ≤ x →
      ((x - (2 ^ j - 2 ^ i)).testBit i && !(x - (2 ^ j - 2 ^ i)).testBit j) = false) := by decide +kernel

lemma pt_swM {i j : ℕ} (hij : i < j) (hj : j < 6) (m : UInt64) {x : ℕ} (hx : x < 64) :
    pt (swM (i, j) m) x = pt m (swapP i j x) := by
  have he : 8 * i + j < 64 := by omega
  have h1 : (8 * i + j) / 8 = i := by omega
  have h2 : (8 * i + j) % 8 = j := by omega
  have hT : ∀ y < 64, pt swT[8 * i + j]! y = (y.testBit i && !y.testBit j) := fun y hy => by rw [swT_get he hy, h1, h2]
  have hK : swK[8 * i + j]! = (2 ^ j - 2 ^ i).toUInt64 := by unfold swK; rw [ofFn_get _ he]; simp only [h1, h2]
  obtain ⟨hk, hf⟩ := sw_facts j hj i (by omega) hij
  obtain ⟨f1, f2, f3, f4⟩ := hf x hx
  show pt ((m &&& ~~~(swT[8 * i + j]! ||| (swT[8 * i + j]! <<< swK[8 * i + j]!))) |||
    ((m &&& swT[8 * i + j]!) <<< swK[8 * i + j]!) ||| ((m >>> swK[8 * i + j]!) &&& swT[8 * i + j]!)) x = _
  rw [hK]
  generalize 2 ^ j - 2 ^ i = k at *
  rw [pt_or _ _ hx, pt_or _ _ hx, pt_and _ _ hx, pt_and _ _ hx, pt_not _ hx, pt_or _ _ hx, pt_shl _ hk hx, pt_shl _ hk hx,
    pt_shr _ hk hx, hT x hx, pt_and _ _ (by omega), hT _ (by omega)]
  cases a : x.testBit i <;> cases b : x.testBit j
  · obtain ⟨g1, g2⟩ := f3 (by rw [a, b])
    rw [g1]
    by_cases h : k ≤ x
    · rw [g2 h]; simp
    · simp [h]
  · obtain ⟨g1, g2, g3, g4⟩ := f2 ⟨a, b⟩
    rw [g2, g3, g4]; simp [g1]
  · obtain ⟨g1, g2⟩ := f1 ⟨a, b⟩
    rw [g2]
    by_cases h : k ≤ x
    · rw [f4 ⟨a, b⟩ h]; simp [g1]
    · simp [h, g1]
  · obtain ⟨g1, g2⟩ := f3 (by rw [a, b])
    rw [g1]
    by_cases h : k ≤ x
    · rw [g2 h]; simp
    · simp [h]

/-- words with ordered transpositions -/
def Up (w : Word) : Prop := ∀ t ∈ w, t.1 < t.2

lemma pt_permM {w : Word} (hw : WOk 6 w) (hu : Up w) (m : UInt64) {x : ℕ} (hx : x < 64) : pt (permM w m) x = pt m (wP w x) := by
  induction w generalizing x with
  | nil => rfl
  | cons t w ih =>
    have ht := hw t (by simp)
    show pt (swM t (permM w m)) x = pt m (wP w (swapP t.1 t.2 x))
    rw [pt_swM (hu t (by simp)) ht.2 _ hx]
    exact ih (fun s hs => hw s (by simp [hs])) (fun s hs => hu s (by simp [hs])) (swapP_lt (n := 6) ht.1 ht.2 hx)

lemma nb_facts : ∀ b < 6, ∀ x < 64, (x.testBit b = false → x + 2 ^ b < 64 ∧ x ^^^ 2 ^ b = x + 2 ^ b ∧
      (2 ^ b ≤ x → (x - 2 ^ b).testBit b = true)) ∧
    (x.testBit b = true → 2 ^ b ≤ x ∧ x ^^^ 2 ^ b = x - 2 ^ b ∧ (x - 2 ^ b).testBit b = false) := by decide

lemma pt_flipM {b : ℕ} (hb : b < 6) (m : UInt64) {x : ℕ} (hx : x < 64) :
    pt (Fold.flipM b (2 ^ b).toUInt64 m) x = pt m (x ^^^ 2 ^ b) := by
  have hk : 2 ^ b < 64 := by interval_cases b <;> norm_num
  have hT : ∀ y < 64, pt nbT[b]! y = !y.testBit b := fun y hy => by unfold nbT; rw [ofFn_get _ hb, pt_mkM' _ hy]
  show pt (((m >>> _) &&& nbT[b]!) ||| ((m &&& nbT[b]!) <<< _)) x = _
  rw [pt_or _ _ hx, pt_and _ _ hx, pt_shr _ hk hx, pt_shl _ hk hx,
    pt_and _ _ (lt_of_le_of_lt (Nat.sub_le _ _) hx), hT _ hx, hT _ (lt_of_le_of_lt (Nat.sub_le _ _) hx)]
  obtain ⟨f1, f2⟩ := nb_facts b hb x hx
  cases a : x.testBit b
  · obtain ⟨g1, g2, g3⟩ := f1 a
    rw [g2]
    by_cases h : 2 ^ b ≤ x
    · rw [g3 h]; simp [g1]
    · simp [h, g1]
  · obtain ⟨g1, g2, g3⟩ := f2 a
    rw [g2, g3]; simp [g1]

lemma pt_dualM (m : UInt64) {x : ℕ} (hx : x < 64) : pt (dualM m) x = !pt m (x ^^^ 63) := by
  have hl : ∀ b < 6, ∀ x < 64, x ^^^ 2 ^ b < 64 := by decide
  have e : ∀ x < 64, x ^^^ 2 ^ 0 ^^^ 2 ^ 1 ^^^ 2 ^ 2 ^^^ 2 ^ 3 ^^^ 2 ^ 4 ^^^ 2 ^ 5 = x ^^^ 63 := by decide
  unfold dualM
  rw [pt_not _ hx, ← e x hx]
  have h0 := hl 0 (by norm_num) x hx
  have h1 := hl 1 (by norm_num) _ h0
  have h2 := hl 2 (by norm_num) _ h1
  have h3 := hl 3 (by norm_num) _ h2
  have h4 := hl 4 (by norm_num) _ h3
  congr 1
  refine (pt_flipM (b := 0) (by norm_num) _ hx).trans ?_
  refine (pt_flipM (b := 1) (by norm_num) _ h0).trans ?_
  refine (pt_flipM (b := 2) (by norm_num) _ h1).trans ?_
  refine (pt_flipM (b := 3) (by norm_num) _ h2).trans ?_
  refine (pt_flipM (b := 4) (by norm_num) _ h3).trans ?_
  exact pt_flipM (b := 5) (by norm_num) _ h4

/-! ### Masks of elements -/

/-- `m` is the mask of `z` -/
def IsM (m : UInt64) (z : E 6) : Prop := ∀ v, pt m (enc v) = z v

lemma IsM.ext {m m' : UInt64} {z : E 6} (h : IsM m z) (h' : IsM m' z) : m = m' :=
  mask_ext fun x hx => by have h1 := h (dec 6 x); have h2 := h' (dec 6 x); rw [enc_dec hx] at h1 h2; rw [h1, h2]

lemma IsM.inj {m : UInt64} {z z' : E 6} (h : IsM m z) (h' : IsM m z') : z = z' :=
  OrderHom.ext _ _ (funext fun v => (h v).symm.trans (h' v))

lemma IsM.inf {m m' : UInt64} {z z' : E 6} (h : IsM m z) (h' : IsM m' z') : IsM (m &&& m') (z ⊓ z') := fun v => by
  rw [pt_and _ _ (enc_lt v), h v, h' v]; rfl

lemma IsM.sup {m m' : UInt64} {z z' : E 6} (h : IsM m z) (h' : IsM m' z') : IsM (m ||| m') (z ⊔ z') := fun v => by
  rw [pt_or _ _ (enc_lt v), h v, h' v]; rfl

lemma IsM.perm {m : UInt64} {z : E 6} (h : IsM m z) {w : Word} (hw : WOk 6 w) (hu : Up w) :
    IsM (permM w m) (permIso (wPerm 6 w) z) := fun v => by
  rw [pt_permM hw hu _ (enc_lt v), ← enc_perm hw]; exact h _

lemma rot_enc_not (v : Fin 6 → Bool) : enc (fun i => !v i) = enc v ^^^ 63 := by
  have h := dec_neg (n := 6) true (enc v)
  rw [dec_enc] at h
  have h2 : (fun i => v i ^^ true) = fun i => !v i := by funext i; simp
  rw [h2] at h
  rw [← h]
  exact enc_dec (negP_lt (n := 6) (enc_lt v))

lemma IsM.dual {m : UInt64} {z : E 6} (h : IsM m z) : IsM (dualM m) (neg z) := fun v => by
  rw [pt_dualM _ (enc_lt v), ← rot_enc_not, h]; rfl

lemma IsM.le {m m' : UInt64} {z z' : E 6} (h : IsM m z) (h' : IsM m' z') : leB true m m' = true ↔ z ≤ z' := by
  simp only [leB, if_true, beq_iff_eq]
  rw [← inf_eq_left]
  constructor
  · intro e; exact (h.inf h').inj (by rw [e]; exact h)
  · intro e; exact (h.inf h').ext (by rw [e]; exact h)

/-! ### The list -/

lemma pall_iff {n : ℕ} {f : ℕ → Bool} : pall n f = true ↔ ∀ i < n, f i = true := by
  unfold pall
  rw [beq_iff_eq, psum_eq, sum_eq_zero_iff]
  refine forall_congr' fun i => ?_
  rw [mem_range]
  cases f i <;> simp

open Classical in
/-- the element with number `t` -/
noncomputable def Ψ (A : Lt6) (t : ℕ) : E 6 :=
  if h : Monotone (fun v => pt (A.msk t) (enc v)) then ⟨fun v => pt (A.msk t) (enc v), h⟩ else ⟨fun _ => false, monotone_const⟩

structure LOk (A : Lt6) (N : ℕ) : Prop where
  isM : ∀ t < N, IsM (A.msk t) (Ψ A t)
  idx : ∀ t < N, A.idx (A.msk t) = t
  loP : ∀ t < N, loP A (A.msk t) = A.lo[t]!
  hiP : ∀ t < N, hiP A (A.msk t) = A.hi[t]!
  lo : ∀ t < N, A.lo[t]! < A.D.size
  hi : ∀ t < N, A.hi[t]! < A.D.size
  Dlo : ∀ t < N, A.D[A.lo[t]!]! = A.msk t &&& 0xffffffff
  Dhi : ∀ t < N, A.D[A.hi[t]!]! = A.msk t >>> (32 : UInt64)
  eqN : A.N = N
  card : Fintype.card (E 6) = N
  ord : ∀ t < N, leB true A.D[A.lo[t]!]! A.D[A.hi[t]!]! = true
  dsz : A.D.size ≤ 8192
  cnt : (∑ j ∈ range A.D.size, ∑ i ∈ range A.D.size, if leB true A.D[i]! A.D[j]! = true then 1 else 0) = N

lemma lok {A : Lt6} {N : ℕ} (h : A.ok N = true) (hN : Fintype.card (E 6) = N) : LOk A N := by
  unfold Lt6.ok at h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, pall_iff, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true', sumTo_eq] at h
  obtain ⟨⟨⟨h0, h8⟩, h9⟩, h⟩ := h
  have g : ∀ t < N, _ := fun t ht => (h t ht).1
  refine ⟨fun t ht => ?_, fun t ht => (g t ht).1.1.1.1.1.1.1, fun t ht => (g t ht).1.1.1.1.1.1.2, fun t ht => (g t ht).1.1.1.1.1.2,
    fun t ht => (g t ht).1.1.1.1.2, fun t ht => (g t ht).1.1.1.2, fun t ht => (g t ht).1.1.2, fun t ht => (g t ht).1.2, h0, hN,
    fun t ht => (g t ht).2, h8, h9⟩
  have hm : Monotone (fun v => pt (A.msk t) (enc v)) := by
    refine (mono_iff _).2 fun x hx b hb hxb hp => ?_
    rw [enc_dec hx] at hp
    rw [enc_dec (xor_two_pow_lt hb hx)]
    rcases (h t ht).2 x hx with h6 | h6
    · rw [hp] at h6; simp at h6
    · rcases h6 b hb with h7 | h7
      · rw [hxb] at h7; simp at h7
      · exact h7
  intro v
  unfold Ψ
  rw [dif_pos hm]; rfl

section
variable {A : Lt6} {N : ℕ} (h : LOk A N)
include h

lemma LOk.inj {t t' : ℕ} (ht : t < N) (ht' : t' < N) (e : Ψ A t = Ψ A t') : t = t' := by
  rw [← h.idx t ht, ← h.idx t' ht', (h.isM t ht).ext (e ▸ h.isM t' ht')]

lemma LOk.surj (z : E 6) : ∃ t < N, Ψ A t = z := by
  classical
  have : (range N).image (Ψ A) = univ := by
    refine eq_univ_of_card _ ?_
    rw [card_image_of_injOn fun t ht t' ht' e => h.inj (by simpa using ht) (by simpa using ht') e, card_range, h.card]
  have hz : z ∈ (range N).image (Ψ A) := this ▸ mem_univ z
  obtain ⟨t, ht, e⟩ := mem_image.1 hz
  exact ⟨t, mem_range.1 ht, e⟩

lemma LOk.sum (F : E 6 → ℕ) : ∑ z, F z = ∑ t ∈ range N, F (Ψ A t) := by
  classical
  refine (sum_nbij (Ψ A) (fun _ _ => mem_univ _) (fun t ht t' ht' e => h.inj (by simpa using ht) (by simpa using ht') e)
    (fun z _ => ?_) fun _ _ => rfl).symm
  obtain ⟨t, ht, e⟩ := h.surj z
  exact ⟨t, by simpa using ht, e⟩

lemma LOk.get {m : UInt64} {z : E 6} (hm : IsM m z) : A.idx m < N ∧ Ψ A (A.idx m) = z ∧ A.msk (A.idx m) = m := by
  obtain ⟨t, ht, rfl⟩ := h.surj z
  rw [hm.ext (h.isM t ht), h.idx t ht]
  exact ⟨ht, rfl, rfl⟩

/-- the halves of a mask, by their numbers -/
lemma LOk.halves {m : UInt64} {z : E 6} (hm : IsM m z) : Fold.loP A m < A.D.size ∧ Fold.hiP A m < A.D.size ∧
    A.D[Fold.loP A m]! = m &&& 0xffffffff ∧ A.D[Fold.hiP A m]! = m >>> (32 : UInt64) := by
  obtain ⟨h1, -, h3⟩ := h.get hm
  have a := h.loP _ h1
  have b := h.hiP _ h1
  rw [h3] at a b
  rw [a, b, h.Dlo _ h1, h.Dhi _ h1, h3]
  exact ⟨h.lo _ h1, h.hi _ h1, rfl, rfl⟩

/-- the number of a meet, from two rows -/
lemma LOk.meet {m w : UInt64} {z z' : E 6} (hm : IsM m z) (hw : IsM w z') :
    A.T[(rowB A w)[Fold.hiP A m]! + (rowA A w)[Fold.loP A m]!]! = A.idx (m &&& w) := by
  obtain ⟨h1, h2, h3, h4⟩ := h.halves hm
  unfold rowA rowB Lt6.idx
  simp only
  rw [ofFn_get _ h1, ofFn_get _ h2]
  simp only [h3, h4]
  have e1 : m &&& 0xffffffff &&& (w &&& 0xffffffff) = m &&& w &&& 0xffffffff := by
    refine mask_ext fun x hx => ?_
    simp only [pt_and _ _ hx]
    cases pt m x <;> cases pt w x <;> cases pt 0xffffffff x <;> rfl
  have e2 : m >>> (32 : UInt64) &&& w >>> (32 : UInt64) = (m &&& w) >>> (32 : UInt64) := by
    refine mask_ext fun x hx => ?_
    have h32 : (32 : UInt64) = (32 : ℕ).toUInt64 := rfl
    rw [h32, pt_and _ _ hx, pt_shr _ (by norm_num) hx, pt_shr _ (by norm_num) hx, pt_shr _ (by norm_num) hx]
    by_cases h5 : x + 32 < 64
    · rw [pt_and _ _ h5]; simp [h5]
    · simp [h5]
  rw [e1, e2]; rfl

lemma LOk.T_get {t : ℕ} (ht : t < N) : A.T[A.hi[t]! * A.D.size + A.lo[t]!]! = t := by
  have := h.idx t ht
  unfold Lt6.idx at this
  rwa [h.loP t ht, h.hiP t ht] at this

lemma LOk.valid {i j : ℕ} (hi : i < A.D.size) (hj : j < A.D.size) (hv : leB true A.D[i]! A.D[j]! = true) :
    ∃ t < N, A.lo[t]! = i ∧ A.hi[t]! = j := by
  classical
  let S := ((range A.D.size) ×ˢ (range A.D.size)).filter fun p : ℕ × ℕ => leB true A.D[p.2]! A.D[p.1]! = true
  have hsub : (range N).image (fun t => (A.hi[t]!, A.lo[t]!)) ⊆ S := by
    intro p hp
    obtain ⟨t, ht, rfl⟩ := mem_image.1 hp
    have ht := mem_range.1 ht
    simp only [S, mem_filter, mem_product, mem_range]
    exact ⟨⟨h.hi t ht, h.lo t ht⟩, h.ord t ht⟩
  have hinj : Set.InjOn (fun t => (A.hi[t]!, A.lo[t]!)) (range N : Set ℕ) := by
    intro t ht t' ht' e
    have ht : t < N := by simpa using ht
    have ht' : t' < N := by simpa using ht'
    have e := Prod.ext_iff.1 e
    rw [← h.T_get ht, ← h.T_get ht']
    simp only at e
    rw [e.1, e.2]
  have hc : S.card = N := by
    have := h.cnt
    rw [← this, card_eq_sum_ones, sum_filter, sum_product]
  have himg := eq_of_subset_of_card_le hsub (by rw [card_image_of_injOn hinj, card_range, hc])
  have : (j, i) ∈ S := by simp only [S, mem_filter, mem_product, mem_range]; exact ⟨⟨hj, hi⟩, hv⟩
  rw [← himg] at this
  obtain ⟨t, ht, e⟩ := mem_image.1 this
  have e := Prod.ext_iff.1 e
  exact ⟨t, mem_range.1 ht, e.2, e.1⟩

/-- sums over the elements as sums over pairs -/
lemma LOk.pairs (G : ℕ → ℕ → ℕ) : ∑ j ∈ range A.D.size, ∑ i ∈ range A.D.size, (if leB true A.D[i]! A.D[j]! = true then G i j else 0) =
    ∑ t ∈ range N, G A.lo[t]! A.hi[t]! := by
  classical
  let S := ((range A.D.size) ×ˢ (range A.D.size)).filter fun p : ℕ × ℕ => leB true A.D[p.2]! A.D[p.1]! = true
  have hS : ∀ G : ℕ → ℕ → ℕ, ∑ j ∈ range A.D.size, ∑ i ∈ range A.D.size, (if leB true A.D[i]! A.D[j]! = true then G i j else 0) =
      ∑ p ∈ S, G p.2 p.1 := by intro G; rw [sum_filter, sum_product]
  have hinj : Set.InjOn (fun t => (A.hi[t]!, A.lo[t]!)) (range N : Set ℕ) := by
    intro t ht t' ht' e
    have ht : t < N := by simpa using ht
    have ht' : t' < N := by simpa using ht'
    have e := Prod.ext_iff.1 e
    rw [← h.T_get ht, ← h.T_get ht']
    simp only at e
    rw [e.1, e.2]
  have himg : (range N).image (fun t => (A.hi[t]!, A.lo[t]!)) = S := by
    refine eq_of_subset_of_card_le (fun p hp => ?_) ?_
    · obtain ⟨t, ht, rfl⟩ := mem_image.1 hp
      have ht := mem_range.1 ht
      simp only [S, mem_filter, mem_product, mem_range]
      exact ⟨⟨h.hi t ht, h.lo t ht⟩, h.ord t ht⟩
    · have := h.cnt
      rw [hS fun _ _ => 1, sum_const, smul_eq_mul, mul_one] at this
      rw [card_image_of_injOn hinj, card_range, this]
  rw [hS, ← himg, sum_image hinj]

/-- the order, in the two halves -/
lemma LOk.le {t t' : ℕ} (ht : t < N) (ht' : t' < N) : Ψ A t ≤ Ψ A t' ↔
    leB true A.D[A.lo[t]!]! A.D[A.lo[t']!]! = true ∧ leB true A.D[A.hi[t]!]! A.D[A.hi[t']!]! = true := by
  rw [← (h.isM t ht).le (h.isM t' ht'), h.Dlo t ht, h.Dlo t' ht', h.Dhi t ht, h.Dhi t' ht']
  generalize A.msk t = a
  generalize A.msk t' = b
  have hF : ∀ x < 64, pt 0xffffffff x = decide (x < 32) := by decide
  have h32 : (32 : UInt64) = (32 : ℕ).toUInt64 := rfl
  have key : ∀ m m' : UInt64, leB true m m' = true ↔ ∀ x < 64, pt m x = true → pt m' x = true := by
    intro m m'
    simp only [leB, if_true, beq_iff_eq]
    constructor
    · intro e x hx hp
      rw [← e, pt_and _ _ hx, Bool.and_eq_true] at hp; exact hp.2
    · intro e
      refine mask_ext fun x hx => ?_
      rw [pt_and _ _ hx]
      have := e x hx
      cases h1 : pt m x
      · rfl
      · rw [this h1]; rfl
  rw [key, key, key, h32]
  constructor
  · intro e
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · rw [pt_and _ _ hx, pt_and _ _ hx, Bool.and_eq_true, Bool.and_eq_true]
      exact fun hp => ⟨e x hx hp.1, hp.2⟩
    · rw [pt_shr _ (by norm_num) hx, pt_shr _ (by norm_num) hx, Bool.and_eq_true, Bool.and_eq_true]
      exact fun hp => ⟨hp.1, e _ (of_decide_eq_true hp.1) hp.2⟩
  · rintro ⟨e1, e2⟩ x hx hp
    by_cases h5 : x < 32
    · have := e1 x hx
      rw [pt_and _ _ hx, pt_and _ _ hx, hF x hx, hp] at this
      simpa [h5] using this
    · have := e2 (x - 32) (by omega)
      rw [pt_shr _ (by norm_num) (by omega), pt_shr _ (by norm_num) (by omega), Nat.sub_add_cancel (by omega), hp] at this
      simpa [hx] using this

open Classical in
/-- the sums that `zetaC` computes are sums over everything below -/
lemma LOk.below (F : E 6 → ℕ) {t : ℕ} (ht : t < N) :
    ∑ j ∈ range A.D.size, (if leB true A.D[j]! A.D[A.hi[t]!]! = true then
      ∑ i ∈ range A.D.size, (if leB true A.D[i]! A.D[A.lo[t]!]! = true then
        (if leB true A.D[i]! A.D[j]! = true then F (Ψ A A.T[j * A.D.size + i]!) else 0) else 0) else 0) =
    ∑ z : E 6, if z ≤ Ψ A t then F z else 0 := by
  rw [h.sum]
  have e := h.pairs fun i j => if leB true A.D[i]! A.D[A.lo[t]!]! = true ∧ leB true A.D[j]! A.D[A.hi[t]!]! = true then
    F (Ψ A A.T[j * A.D.size + i]!) else 0
  refine Eq.trans (sum_congr rfl fun j _ => ?_) (e.trans (sum_congr rfl fun t' ht' => ?_))
  · by_cases c : leB true A.D[j]! A.D[A.hi[t]!]! = true
    · rw [if_pos c]
      refine sum_congr rfl fun i _ => ?_
      by_cases c1 : leB true A.D[i]! A.D[A.lo[t]!]! = true <;> by_cases c2 : leB true A.D[i]! A.D[j]! = true <;> simp [c, c1, c2]
    · rw [if_neg c]
      exact (sum_eq_zero fun i _ => by simp [c]).symm
  · have ht' := mem_range.1 ht'
    rw [h.T_get ht']
    exact if_congr (h.le ht' ht).symm rfl rfl

end

lemma card_E6 : Fintype.card (E 6) = M 6 := by
  rw [M, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr { toFun := fun z => ⟨z, z.monotone⟩, invFun := fun f => ⟨f.1, f.2⟩, left_inv := fun _ => rfl, right_inv := fun _ => rfl }

end Dedekind.Rot
