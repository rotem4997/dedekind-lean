import Dedekind.TwoSym
import DedekindMore.Cube

/-!
# Monotone maps from `[3]²`: a sum over the centre of a sum of squares

Given the centre `c`, the bottom `x` and the top `y`, the two halves of the square are independent and have the same number
of values, `KQ c x y`.  So the maps are counted by `∑ c, ∑ x, ∑ y, KQ c x y ^ 2` (`count_cube`).  The program `cube`
evaluates this sum modulo 256.
-/

namespace Dedekind.Collapse

open Finset Dedekind.Gram Dedekind.Grid Dedekind.Fold

/-! ### The formula -/

section
variable {L : Type*} [Lattice L]

/-- one half: `a` in a corner with its two neighbours -/
def Hlf (c x y : L) : Type _ := Σ a : L, {p : L // x ≤ p ∧ p ≤ a ⊓ c} × {s : L // a ⊔ c ≤ s ∧ s ≤ y}

def cubeSig : V9 L ≃ Σ c : L, Σ x : L, Σ y : L, Hlf c x y × Hlf c x y where
  toFun v := ⟨v.c, v.x, v.y, ⟨v.a, ⟨v.p, (le_inf_iff.1 v.x.2).1, v.p.2⟩, ⟨v.s, v.s.2, (sup_le_iff.1 v.y.2).1⟩⟩,
    ⟨v.b, ⟨v.q, (le_inf_iff.1 v.x.2).2, v.q.2⟩, ⟨v.t, v.t.2, (sup_le_iff.1 v.y.2).2⟩⟩⟩
  invFun z := match z with
    | ⟨c, x, y, ⟨a, p, s⟩, ⟨b, q, t⟩⟩ =>
      { a := a, b := b, c := c, p := ⟨p.1, p.2.2⟩, q := ⟨q.1, q.2.2⟩, x := ⟨x, le_inf p.2.1 q.2.1⟩
        s := ⟨s.1, s.2.1⟩, t := ⟨t.1, t.2.1⟩, y := ⟨y, sup_le s.2.2 t.2.2⟩ }
  left_inv _ := rfl
  right_inv _ := rfl

variable [Fintype L]

/-- the number of values of one half -/
noncomputable def KQ (c x y : L) : ℕ := ∑ a : L, bt x (a ⊓ c) * bt (a ⊔ c) y

/-- the term of the centre `c` -/
noncomputable def UU (c : L) : ℕ := ∑ x : L, ∑ y : L, KQ c x y * KQ c x y

lemma card_bt (x u : L) : Nat.card {p : L // x ≤ p ∧ p ≤ u} = bt x u := by
  classical
  unfold bt
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, card_filter]

instance (c x y : L) : Finite (Hlf c x y) := by unfold Hlf; infer_instance

lemma card_Hlf (c x y : L) : Nat.card (Hlf c x y) = KQ c x y := by
  unfold Hlf KQ
  rw [Nat.card_sigma]
  exact sum_congr rfl fun a _ => by rw [Nat.card_prod, card_bt, card_bt]

/-- **Maps from `[3]²`, by the centre, the bottom and the top.** -/
theorem count_cube : Nat.card {g : (Fin 4 → Bool) →o L // Inv4 g} = ∑ c : L, UU c := by
  rw [Nat.card_congr (gridEquiv.trans cubeSig), Nat.card_sigma]
  refine sum_congr rfl fun c _ => ?_
  rw [Nat.card_sigma]
  refine sum_congr rfl fun x _ => ?_
  rw [Nat.card_sigma]
  exact sum_congr rfl fun y _ => by rw [Nat.card_prod, card_Hlf]

lemma bt_iso (ρ : L ≃o L) (x u : L) : bt (ρ x) (ρ u) = bt x u := by
  classical
  unfold bt
  rw [← ρ.toEquiv.sum_comp]
  exact sum_congr rfl fun p _ => if_congr (and_congr ρ.le_iff_le ρ.le_iff_le) rfl rfl

lemma KQ_iso (ρ : L ≃o L) (c x y : L) : KQ (ρ c) (ρ x) (ρ y) = KQ c x y := by
  unfold KQ
  rw [← ρ.toEquiv.sum_comp]
  refine sum_congr rfl fun a _ => ?_
  show bt (ρ x) (ρ a ⊓ ρ c) * bt (ρ a ⊔ ρ c) (ρ y) = _
  rw [← map_inf, ← map_sup, bt_iso, bt_iso]

lemma UU_iso (ρ : L ≃o L) (c : L) : UU (ρ c) = UU c := by
  unfold UU
  rw [← ρ.toEquiv.sum_comp]
  refine sum_congr rfl fun x _ => ?_
  rw [← ρ.toEquiv.sum_comp]
  exact sum_congr rfl fun y _ => congrArg₂ (· * ·) (KQ_iso ρ c x y) (KQ_iso ρ c x y)

lemma bt_dual (x u : L) : bt (L := Lᵒᵈ) (OrderDual.toDual u) (OrderDual.toDual x) = bt x u := by
  classical
  unfold bt
  exact sum_congr rfl fun p _ => if_congr ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩ rfl rfl

lemma UU_dual (c : L) : UU (L := Lᵒᵈ) (OrderDual.toDual c) = UU c := by
  have h : ∀ x y : L, KQ (L := Lᵒᵈ) (OrderDual.toDual c) (OrderDual.toDual y) (OrderDual.toDual x) = KQ c x y := by
    intro x y
    unfold KQ
    refine sum_congr rfl fun a _ => ?_
    show bt (L := Lᵒᵈ) (OrderDual.toDual y) (OrderDual.toDual (a ⊔ c)) *
      bt (L := Lᵒᵈ) (OrderDual.toDual (a ⊓ c)) (OrderDual.toDual x) = _
    rw [bt_dual, bt_dual, mul_comm]
  unfold UU
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => congrArg₂ (· * ·) (h x y) (h x y)

lemma KQ_zero {c x y : L} (h : ¬ x ≤ c ∨ ¬ c ≤ y) : KQ c x y = 0 := by
  classical
  unfold KQ
  refine sum_eq_zero fun a _ => ?_
  unfold bt
  rcases h with h | h
  · rw [sum_eq_zero, zero_mul]
    exact fun p _ => if_neg fun hp => h ((hp.1.trans hp.2).trans inf_le_right)
  · rw [mul_comm, sum_eq_zero, zero_mul]
    exact fun p _ => if_neg fun hp => h (le_sup_right.trans (hp.1.trans hp.2))

end

/-! ### Sums over everything above, one join-prime element at a time -/

section
variable {L : Type*} [Lattice L]

/-- `J k` is join-prime, `M k` is the largest element not above it, smaller ones come later, and they separate -/
structure Prims (J M : ℕ → L) (r : ℕ) : Prop where
  h1 : ∀ k < r, ¬ J k ≤ M k
  h2 : ∀ k < r, ∀ x, J k ≤ x ∨ x ≤ M k
  h3 : ∀ k < r, ∀ l < r, l = k ∨ ¬ J l ≤ J k ∨ k < l
  h4 : ∀ x p, (∀ k < r, J k ≤ p → J k ≤ x) → p ≤ x

lemma Prims.prime {J M : ℕ → L} {r : ℕ} (h : Prims J M r) {k : ℕ} (hk : k < r) {x y : L} (hxy : J k ≤ x ⊔ y) :
    J k ≤ x ∨ J k ≤ y := by
  rcases h.h2 k hk x with h1 | h1
  · exact .inl h1
  rcases h.h2 k hk y with h2 | h2
  · exact .inr h2
  exact absurd (hxy.trans (sup_le h1 h2)) (h.h1 k hk)

/-- above `x`, and larger only at the first `k` of them -/
def SAb (J : ℕ → L) (r k : ℕ) (x p : L) : Prop := x ≤ p ∧ ∀ i, k ≤ i → i < r → J i ≤ p → J i ≤ x

/-- step `k` changes the entry of `x` -/
def Ab (J : ℕ → L) (r k : ℕ) (x : L) : Prop := ¬ J k ≤ x ∧ ∀ l < r, l = k ∨ ¬ J l ≤ J k ∨ J l ≤ x

variable [Fintype L]

open Classical in
noncomputable def FS (J : ℕ → L) (r k : ℕ) (f : L → ℕ) (x : L) : ℕ := ∑ p : L, if SAb J r k x p then f p else 0

variable {J M : ℕ → L} {r : ℕ}

lemma FS_zero (h : Prims J M r) (f : L → ℕ) (x : L) : FS J r 0 f x = f x := by
  classical
  unfold FS
  rw [sum_eq_single x]
  · rw [if_pos ⟨le_rfl, fun _ _ _ h => h⟩]
  · exact fun p _ hp => if_neg fun hs => hp (le_antisymm (h.h4 x p fun k hk => hs.2 k (Nat.zero_le _) hk) hs.1)
  · simp

open Classical in
lemma FS_end (f : L → ℕ) (x : L) : FS J r r f x = ∑ p : L, if x ≤ p then f p else 0 := by
  unfold FS
  exact sum_congr rfl fun p _ => if_congr ⟨fun h => h.1, fun h => ⟨h, fun i h1 h2 => absurd h1 (by omega)⟩⟩ rfl rfl

open Classical in
lemma FS_succ (h : Prims J M r) {k : ℕ} (hk : k < r) (f : L → ℕ) (x : L) :
    FS J r (k + 1) f x = FS J r k f x + if Ab J r k x then FS J r k f (x ⊔ J k) else 0 := by
  have key : ∀ p, (if SAb J r (k + 1) x p then f p else 0) = (if SAb J r k x p then f p else 0) +
      if Ab J r k x ∧ SAb J r k (x ⊔ J k) p then f p else 0 := by
    intro p
    by_cases h1 : SAb J r k x p
    · have h2 : SAb J r (k + 1) x p := ⟨h1.1, fun i hi => h1.2 i (by omega)⟩
      have h3 : ¬ (Ab J r k x ∧ SAb J r k (x ⊔ J k) p) := fun h3 =>
        h3.1.1 (h1.2 k le_rfl hk (le_sup_right.trans h3.2.1))
      rw [if_pos h1, if_pos h2, if_neg h3, add_zero]
    · rw [if_neg h1, zero_add]
      refine if_congr ⟨fun h2 => ?_, fun h2 => ?_⟩ rfl rfl
      · have h3 : J k ≤ p ∧ ¬ J k ≤ x := by
          by_contra h3
          refine h1 ⟨h2.1, fun i hi hr hp => ?_⟩
          rcases Nat.eq_or_lt_of_le hi with rfl | hi
          · by_contra h4; exact h3 ⟨hp, h4⟩
          · exact h2.2 i hi hr hp
        refine ⟨⟨h3.2, fun l hl => ?_⟩, sup_le h2.1 h3.1, fun i hi hr hp => ?_⟩
        · rcases h.h3 k hk l hl with h4 | h4 | h4
          · exact .inl h4
          · exact .inr (.inl h4)
          · by_cases h5 : J l ≤ J k
            · exact .inr (.inr (h2.2 l h4 hl (h5.trans h3.1)))
            · exact .inr (.inl h5)
        · rcases Nat.eq_or_lt_of_le hi with rfl | hi
          · exact le_sup_right
          · exact (h2.2 i hi hr hp).trans le_sup_left
      · obtain ⟨h3, h4⟩ := h2
        refine ⟨le_sup_left.trans h4.1, fun i hi hr hp => ?_⟩
        rcases h.prime hr (h4.2 i (by omega) hr hp) with h5 | h5
        · exact h5
        · rcases h3.2 i hr with h6 | h6 | h6
          · omega
          · exact absurd h5 h6
          · exact h6
  unfold FS
  rw [sum_congr rfl fun p _ => key p, sum_add_distrib]
  congr 1
  by_cases hA : Ab J r k x
  · simp only [hA, true_and, if_true]
  · simp [hA]

lemma FS_eq_zero {P : L → Prop} {f : L → ℕ} (hf : ∀ p, ¬ P p → f p = 0) {u : L} (hu : ∀ p, u ≤ p → ¬ P p) (k : ℕ) :
    FS J r k f u = 0 := by
  classical
  unfold FS
  refine sum_eq_zero fun p _ => ?_
  split_ifs with h
  · exact hf p (hu p h.1)
  · rfl

end

/-! ### Rows packed in one number -/

/-- the numbers `f q % 128`, `q < s`, with 8 bits for each -/
def pk : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | s + 1, f => f 0 % 128 + 256 * pk s fun q => f (q + 1)

lemma pk_congr : ∀ {s : ℕ} {f g : ℕ → ℕ}, (∀ q < s, f q ≡ g q [MOD 128]) → pk s f = pk s g
  | 0, _, _, _ => rfl
  | s + 1, f, g, h => by
    have h0 : f 0 % 128 = g 0 % 128 := h 0 (by omega)
    rw [pk, pk, h0, pk_congr (s := s) fun q hq => h (q + 1) (by omega)]

lemma pk_zero : ∀ s : ℕ, pk s (fun _ => 0) = 0
  | 0 => rfl
  | s + 1 => by rw [pk, pk_zero s]

lemma and_split {a b x y : ℕ} (ha : a < 256) (hb : b < 256) : (a + 256 * x) &&& (b + 256 * y) = (a &&& b) + 256 * (x &&& y) := by
  have h1 := Nat.and_mod_two_pow (a := a + 256 * x) (b := b + 256 * y) (n := 8)
  have h2 := Nat.and_div_two_pow (a := a + 256 * x) (b := b + 256 * y) (n := 8)
  rw [show (2 : ℕ) ^ 8 = 256 from rfl] at h1 h2
  rw [show (a + 256 * x) % 256 = a by omega, show (b + 256 * y) % 256 = b by omega] at h1
  rw [show (a + 256 * x) / 256 = x by omega, show (b + 256 * y) / 256 = y by omega] at h2
  rw [← h1, ← h2]
  omega

lemma pk_add : ∀ (s : ℕ) (f g : ℕ → ℕ), (pk s f + pk s g) &&& pk s (fun _ => 127) = pk s fun q => f q + g q
  | 0, _, _ => by simp [pk]
  | s + 1, f, g => by
    have h1 : f 0 % 128 < 128 := Nat.mod_lt _ (by norm_num)
    have h2 : g 0 % 128 < 128 := Nat.mod_lt _ (by norm_num)
    rw [pk, pk, pk, pk, show f 0 % 128 + 256 * pk s (fun q => f (q + 1)) + (g 0 % 128 + 256 * pk s fun q => g (q + 1)) =
      (f 0 % 128 + g 0 % 128) + 256 * (pk s (fun q => f (q + 1)) + pk s fun q => g (q + 1)) by ring,
      and_split (by omega) (by norm_num), pk_add s]
    congr 1
    rw [show 127 % 128 = 2 ^ 7 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega

lemma maskL_eq (s : ℕ) : maskL s = pk s fun _ => 127 := by
  have : ∀ s, ∃ t, 2 ^ (8 * s) = 255 * t + 1 ∧ pk s (fun _ => 127) = t * 127 := by
    intro s
    induction s with
    | zero => exact ⟨0, rfl, rfl⟩
    | succ s ih =>
      obtain ⟨t, h1, h2⟩ := ih
      refine ⟨256 * t + 1, ?_, ?_⟩
      · rw [show 8 * (s + 1) = 8 * s + 8 by ring, pow_add, h1]; ring
      · rw [pk, h2]; ring
  obtain ⟨t, h1, h2⟩ := this s
  rw [maskL, h1, h2, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ (by norm_num)]

lemma pk_single : ∀ {s q : ℕ}, q < s → 1 <<< (8 * q) = pk s fun y => if q = y then 1 else 0
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | s + 1, 0, _ => by
    rw [pk, pk_congr (g := fun _ => 0) fun q _ => by simp [Nat.ModEq], pk_zero]; rfl
  | s + 1, q + 1, h => by
    rw [pk]
    have := pk_single (s := s) (q := q) (by omega)
    simp only [Nat.add_right_cancel_iff]
    rw [← this, Nat.shiftLeft_eq, Nat.shiftLeft_eq, show 8 * (q + 1) = 8 * q + 8 by ring, pow_add]
    simp; ring

/-- the sum of the squares of the `n` lowest entries -/
def DS (n v : ℕ) : ℕ := ∑ i ∈ range n, (v / 256 ^ i % 256) * (v / 256 ^ i % 256)

lemma DS_succ (n v : ℕ) : DS (n + 1) v = v % 256 * (v % 256) + DS n (v / 256) := by
  unfold DS
  rw [sum_range_succ', add_comm]
  simp only [pow_zero, Nat.div_one, pow_succ', Nat.div_div_eq_div_mul]

lemma DS_split : ∀ (n m v : ℕ), DS (n + m) v = DS n (v % 256 ^ n) + DS m (v / 256 ^ n)
  | 0, m, v => by simp [DS]
  | n + 1, m, v => by
    rw [show n + 1 + m = (n + m) + 1 by ring, DS_succ, DS_split n m, DS_succ, Nat.div_div_eq_div_mul, ← pow_succ']
    rw [show v % 256 ^ (n + 1) % 256 = v % 256 from Nat.mod_mod_of_dvd _ (dvd_pow_self _ (by omega)),
      pow_succ', Nat.mod_mul_right_div_self]
    ring

lemma DS_zero (n : ℕ) : DS n 0 = 0 := by simp [DS]

lemma sq8_eq : ∀ (k : ℕ) (x : UInt64) (acc : ℕ), sq8 k x acc = acc + DS k x.toNat
  | 0, _, _ => rfl
  | k + 1, x, acc => by
    have h1 : (x &&& 255).toNat = x.toNat % 256 := by
      rw [UInt64.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod x.toNat 8
    have h2 : (x >>> 8).toNat = x.toNat / 256 := by
      rw [UInt64.toNat_shiftRight]; exact Nat.shiftRight_eq_div_pow _ _
    rw [sq8, sq8_eq k, h2, DS_succ, h1]; ring

lemma sq8_low (v acc : ℕ) : sq8 8 v.toUInt64 acc = acc + DS 8 (v % 256 ^ 8) := by
  rw [sq8_eq]; rfl

lemma sqN_eq : ∀ k v : ℕ, sqN (cuts k) v = DS (32 * 2 ^ k) (v % 256 ^ (32 * 2 ^ k))
  | 0, v => by
    have e : ∀ a b : ℕ, v / 2 ^ a % 256 ^ b = v % 256 ^ 32 / 2 ^ a % 256 ^ b ∨ True := fun _ _ => .inr trivial
    have s1 : ∀ n w, DS (8 + n) w = DS 8 (w % 256 ^ 8) + DS n (w / 256 ^ 8) := fun n w => DS_split 8 n w
    show sq8 8 (v >>> 192).toUInt64 (sq8 8 (v >>> 128).toUInt64 (sq8 8 (v >>> 64).toUInt64 (sq8 8 v.toUInt64 0))) = _
    rw [sq8_low, sq8_low, sq8_low, sq8_low]
    simp only [Nat.shiftRight_eq_div_pow]
    rw [show 32 * 2 ^ 0 = 8 + (8 + (8 + 8)) from rfl, s1, s1, s1]
    have a0 : v % 256 ^ (8 + (8 + (8 + 8))) % 256 ^ 8 = v % 256 ^ 8 := Nat.mod_mod_of_dvd _ (pow_dvd_pow _ (by omega))
    have a1 : v % 256 ^ (8 + (8 + (8 + 8))) / 256 ^ 8 = v / 2 ^ 64 % 256 ^ (8 + (8 + 8)) := by
      rw [pow_add 256 8, Nat.mod_mul_right_div_self]; rfl
    have a2 : v / 2 ^ 64 % 256 ^ (8 + (8 + 8)) % 256 ^ 8 = v / 2 ^ 64 % 256 ^ 8 :=
      Nat.mod_mod_of_dvd _ (pow_dvd_pow _ (by omega))
    have a3 : v / 2 ^ 64 % 256 ^ (8 + (8 + 8)) / 256 ^ 8 = v / 2 ^ 128 % 256 ^ (8 + 8) := by
      rw [pow_add 256 8, Nat.mod_mul_right_div_self, Nat.div_div_eq_div_mul]; rfl
    have a4 : v / 2 ^ 128 % 256 ^ (8 + 8) % 256 ^ 8 = v / 2 ^ 128 % 256 ^ 8 :=
      Nat.mod_mod_of_dvd _ (pow_dvd_pow _ (by omega))
    have a5 : v / 2 ^ 128 % 256 ^ (8 + 8) / 256 ^ 8 = v / 2 ^ 192 % 256 ^ 8 := by
      rw [pow_add 256 8, Nat.mod_mul_right_div_self, Nat.div_div_eq_div_mul]; rfl
    rw [a0, a1, a2, a3, a4, a5]
    ring
  | k + 1, v => by
    have e : 2 ^ (256 * 2 ^ k) = 256 ^ (32 * 2 ^ k) := by
      rw [show 256 * 2 ^ k = 8 * (32 * 2 ^ k) by ring, pow_mul]; norm_num
    show (if v = 0 then 0 else sqN (cuts k) (v >>> (256 * 2 ^ k)) + sqN (cuts k) (v &&& (2 ^ (256 * 2 ^ k) - 1))) = _
    split_ifs with h0
    · rw [h0, Nat.zero_mod, DS_zero]
    rw [sqN_eq k, sqN_eq k, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, e,
      show 32 * 2 ^ (k + 1) = 32 * 2 ^ k + 32 * 2 ^ k by ring, DS_split, pow_add, Nat.mod_mul_right_mod,
      Nat.mod_mul_right_div_self, Nat.mod_mod]
    ring

lemma pk_lt : ∀ (s : ℕ) (f : ℕ → ℕ), pk s f < 256 ^ s
  | 0, _ => by simp [pk]
  | s + 1, f => by
    have h1 : f 0 % 128 < 128 := Nat.mod_lt _ (by norm_num)
    have := pk_lt s fun q => f (q + 1)
    rw [pk, pow_succ']; omega

lemma DS_pk : ∀ (n s : ℕ) (f : ℕ → ℕ), s ≤ n → DS n (pk s f) = ∑ q ∈ range s, f q % 128 * (f q % 128)
  | n, 0, f, _ => by simp [pk, DS_zero]
  | 0, s + 1, _, h => absurd h (by omega)
  | n + 1, s + 1, f, h => by
    have h1 : f 0 % 128 < 128 := Nat.mod_lt _ (by norm_num)
    rw [DS_succ, pk, show (f 0 % 128 + 256 * pk s fun q => f (q + 1)) % 256 = f 0 % 128 by omega,
      show (f 0 % 128 + 256 * pk s fun q => f (q + 1)) / 256 = pk s fun q => f (q + 1) by omega,
      DS_pk n s _ (by omega), sum_range_succ', add_comm]

lemma sq_mod (a : ℕ) : a % 128 * (a % 128) ≡ a * a [MOD 256] := by
  have h := Nat.div_add_mod a 128
  set q := a / 128
  set t := a % 128
  rw [← h, show (128 * q + t) * (128 * q + t) = t * t + 256 * (64 * q * q + q * t) by ring]
  exact (Nat.add_mul_mod_self_left _ _ _).symm

lemma sqN_pk {k s : ℕ} (h : s ≤ 32 * 2 ^ k) (f : ℕ → ℕ) : sqN (cuts k) (pk s f) ≡ ∑ q ∈ range s, f q * f q [MOD 256] := by
  rw [sqN_eq, Nat.mod_eq_of_lt ((pk_lt s f).trans_le (Nat.pow_le_pow_right (by norm_num) h)), DS_pk _ _ _ h]
  exact sum_modEq fun q _ => sq_mod _

/-! ### The program -/

lemma aget_set {α : Type*} [Inhabited α] {a : Array α} {i x : ℕ} (hi : i < a.size) (y : α) :
    (a.set! i y)[x]! = if x = i then y else a[x]! := by
  rw [Array.set!_eq_setIfInBounds]
  split_ifs with h
  · subst h
    rw [getElem!_pos _ _ (by simpa using hi)]
    simp
  · by_cases hx : x < a.size
    · rw [getElem!_pos (a.setIfInBounds i y) x (by simpa using hx), getElem!_pos a x hx, Array.getElem_setIfInBounds_ne _ (Ne.symm h)]
    · rw [getElem!_neg (a.setIfInBounds i y) x (by simpa using hx), getElem!_neg a x hx]

lemma asize_set {α : Type*} {a : Array α} {i : ℕ} (y : α) : (a.set! i y).size = a.size := by simp

lemma arep_get {α : Type*} [Inhabited α] {n i : ℕ} (y : α) (h : i < n) : (Array.replicate n y)[i]! = y := by
  rw [getElem!_pos _ _ (by simpa using h)]; simp

lemma placeL_spec {f : Array ℕ} {n : ℕ} (hf : ∀ t < f.size, f[t]! < n) :
    ∀ (k i : ℕ), i + k = f.size → ∀ a : Array ℕ, a.size = n → (placeL f k i a).size = n ∧
      ∀ j, ((∀ t, i ≤ t → t < f.size → f[t]! ≠ j) → (placeL f k i a)[j]! = a[j]!) ∧
        ∀ t, i ≤ t → t < f.size → f[t]! = j → (∀ t' < f.size, f[t']! = j → t' = t) → (placeL f k i a)[j]! = t
  | 0, i, h, a, ha => ⟨ha, fun _ => ⟨fun _ => rfl, fun t h1 h2 => by omega⟩⟩
  | k + 1, i, h, a, ha => by
    have hi : f[i]! < a.size := ha ▸ hf i (by omega)
    obtain ⟨h1, h2⟩ := placeL_spec hf k (i + 1) (by omega) (a.set! f[i]! i) ((asize_set _).trans ha)
    refine ⟨h1, fun j => ⟨fun h3 => ?_, fun t h3 h4 h5 h6 => ?_⟩⟩
    · show (placeL f k (i + 1) (a.set! f[i]! i))[j]! = _
      rw [(h2 j).1 fun t h4 => h3 t (by omega), aget_set hi, if_neg (Ne.symm (h3 i le_rfl (by omega)))]
    · show (placeL f k (i + 1) (a.set! f[i]! i))[j]! = _
      rcases Nat.eq_or_lt_of_le h3 with rfl | h3
      · rw [(h2 j).1 fun t' h7 h8 h9 => by have := h6 t' h8 h9; omega, aget_set hi, if_pos h5.symm]
      · exact (h2 j).2 t h3 h4 h5 h6

section
variable {L : Type*} [Lattice L] [Fintype L] {b : Bool} {D : Array UInt64} {H : Array ℕ} {φ : ℕ → L}

/-- `f` lists the elements with `P`, and `ix` gives the places in `f` -/
structure Loc (D : Array UInt64) (φ : ℕ → L) (P : L → Prop) (f ix : Array ℕ) : Prop where
  lt : ∀ t < f.size, f[t]! < D.size
  mem : ∀ t < f.size, P (φ f[t]!)
  ixf : ∀ t < f.size, ix[f[t]!]! = t
  out : ∀ j, j = D.size ∨ (j < D.size ∧ ¬ P (φ j)) → ix[j]! = f.size
  ex : ∀ j < D.size, P (φ j) → ix[j]! < f.size ∧ f[ix[j]!]! = j

lemma sel_inj {N : ℕ} {P : ℕ → Bool} {t t' : ℕ} (h : t < (sel N P).size) (h' : t' < (sel N P).size)
    (e : (sel N P)[t]! = (sel N P)[t']!) : t = t' := by
  rw [getElem!_pos (sel N P) t h, getElem!_pos (sel N P) t' h'] at e
  have hn : ((List.range N).filter P).Nodup := List.nodup_range.filter _
  have h1 : t < ((List.range N).filter P).length := by simpa [sel] using h
  have h2 : t' < ((List.range N).filter P).length := by simpa [sel] using h'
  exact (hn.getElem_inj_iff (hi := h1) (hj := h2)).1 (by simpa [sel] using e)

lemma loc_mk {Q : ℕ → Bool} {P : L → Prop} (hQ : ∀ i < D.size, Q i = true ↔ P (φ i)) :
    Loc D φ P (sel D.size Q) (placeL (sel D.size Q) (sel D.size Q).size 0 (Array.replicate (D.size + 1) (sel D.size Q).size)) := by
  have hlt : ∀ t < (sel D.size Q).size, (sel D.size Q)[t]! < D.size + 1 := fun t ht => by have := (sel_get ht).1; omega
  obtain ⟨-, h2⟩ := placeL_spec hlt (sel D.size Q).size 0 (by omega) (Array.replicate (D.size + 1) (sel D.size Q).size) (by simp)
  have h3 : ∀ t < (sel D.size Q).size, (placeL (sel D.size Q) (sel D.size Q).size 0
      (Array.replicate (D.size + 1) (sel D.size Q).size))[(sel D.size Q)[t]!]! = t :=
    fun t ht => (h2 _).2 t (Nat.zero_le _) ht rfl fun t' h4 h5 => sel_inj h4 ht h5
  refine ⟨fun t ht => (sel_get ht).1, fun t ht => (hQ _ (sel_get ht).1).1 (sel_get ht).2, h3, fun j hj => ?_, fun j hj hP => ?_⟩
  · rw [(h2 j).1, arep_get _ (by omega)]
    rintro t - ht rfl
    rcases hj with hj | hj
    · have := (sel_get ht).1; omega
    · exact hj.2 ((hQ _ hj.1).1 (sel_get ht).2)
  · obtain ⟨t, ht, rfl⟩ := sel_ex hj ((hQ j hj).2 hP)
    rw [h3 t ht]; exact ⟨ht, rfl⟩

/-- the rows of `v` are the packed rows of `F` -/
def Rows (φ : ℕ → L) (f v : Array ℕ) (s : ℕ) (F : L → ℕ → ℕ) : Prop :=
  v.size = f.size ∧ ∀ t < f.size, v[t]! = pk s (F (φ f[t]!))

/-- the table of the steps is right -/
def NxOk (D : Array UInt64) (φ : ℕ → L) (J : ℕ → L) (r : ℕ) (nx : Array (Array ℕ)) : Prop :=
  ∀ k < r, ∀ i < D.size, (Ab J r k (φ i) → (nx[k]!)[i]! < D.size ∧ φ (nx[k]!)[i]! = φ i ⊔ J k) ∧
    (¬ Ab J r k (φ i) → (nx[k]!)[i]! = D.size)

variable {J M : ℕ → L} {r : ℕ} {P : L → Prop} {f ix : Array ℕ} {s : ℕ}

lemma stepR_spec (hJ : Prims J M r) {nx : Array (Array ℕ)} (hnx : NxOk D φ J r nx) (hl : Loc D φ P f ix)
    (hP : ∀ x u p, P x → x ≤ u → ¬ P u → u ≤ p → ¬ P p) {F : L → ℕ → ℕ} (hF : ∀ p q, ¬ P p → F p q = 0) {k : ℕ} (hk : k < r) :
    ∀ (m t : ℕ), t + m = f.size → ∀ v : Array ℕ, v.size = f.size →
      (∀ t' < f.size, v[t']! = pk s fun q => FS J r (if t' < t then k + 1 else k) (F · q) (φ f[t']!)) →
      Rows φ f (stepR nx[k]! f ix f.size (maskL s) m t v) s fun x q => FS J r (k + 1) (F · q) x
  | 0, t, ht, v, hv, h => ⟨hv, fun t' ht' => by rw [stepR, h t' ht', if_pos (by omega)]⟩
  | m + 1, t, ht, v, hv, h => by
    have htf : t < f.size := by omega
    have hi := hl.lt t htf
    obtain ⟨n1, n2⟩ := hnx k hk f[t]! hi
    rw [stepR]
    have key : (if ix[(nx[k]!)[f[t]!]!]! < f.size then v.set! t ((v[t]! + v[ix[(nx[k]!)[f[t]!]!]!]!) &&& maskL s) else v).size = f.size ∧
        ∀ t' < f.size, (if ix[(nx[k]!)[f[t]!]!]! < f.size then v.set! t ((v[t]! + v[ix[(nx[k]!)[f[t]!]!]!]!) &&& maskL s) else v)[t']! =
          pk s fun q => FS J r (if t' < t + 1 then k + 1 else k) (F · q) (φ f[t']!) := by
      have old : ∀ t' < f.size, t' ≠ t → v[t']! = pk s fun q => FS J r (if t' < t + 1 then k + 1 else k) (F · q) (φ f[t']!) := by
        intro t' ht' hne
        rw [h t' ht']
        have : (t' < t) ↔ (t' < t + 1) := by omega
        simp only [this]
      by_cases hA : Ab J r k (φ f[t]!)
      · obtain ⟨n3, n4⟩ := n1 hA
        by_cases hu : P (φ (nx[k]!)[f[t]!]!)
        · obtain ⟨n5, n6⟩ := hl.ex _ n3 hu
          rw [if_pos n5]
          refine ⟨(asize_set _).trans hv, fun t' ht' => ?_⟩
          rw [aget_set (by omega)]
          by_cases e : t' = t
          · rw [if_pos e]
            subst e
            rw [h t' htf, h _ n5, maskL_eq, pk_add]
            refine pk_congr fun q _ => ?_
            rw [n6, n4, if_neg (lt_irrefl _), if_pos (Nat.lt_succ_self _), FS_succ hJ hk _ (φ f[t']!), if_pos hA]
            have : FS J r (k + 1) (F · q) (φ f[t']! ⊔ J k) = FS J r k (F · q) (φ f[t']! ⊔ J k) := by
              rw [FS_succ hJ hk, if_neg fun hB => hB.1 le_sup_right, add_zero]
            split_ifs
            · rw [this]
            · rfl
          · rw [if_neg e]
            exact old t' ht' e
        · rw [if_neg (by rw [hl.out _ (.inr ⟨n3, hu⟩)]; exact lt_irrefl _)]
          refine ⟨hv, fun t' ht' => ?_⟩
          by_cases e : t' = t
          · subst e
            rw [h t' ht']
            refine pk_congr fun q _ => ?_
            rw [if_neg (lt_irrefl _), if_pos (Nat.lt_succ_self _), FS_succ hJ hk, if_pos hA, ← n4,
              FS_eq_zero (P := P) (fun p hp => hF p q hp) (fun p hp => hP _ _ p (hl.mem t' ht') (n4 ▸ le_sup_left) hu hp), add_zero]
          · exact old t' ht' e
      · rw [if_neg (by rw [n2 hA, hl.out _ (.inl rfl)]; exact lt_irrefl _)]
        refine ⟨hv, fun t' ht' => ?_⟩
        by_cases e : t' = t
        · subst e
          rw [h t' ht']
          refine pk_congr fun q _ => ?_
          rw [if_neg (lt_irrefl _), if_pos (Nat.lt_succ_self _), FS_succ hJ hk, if_neg hA, add_zero]
        · exact old t' ht' e
    exact stepR_spec hJ hnx hl hP hF hk m (t + 1) (by omega) _ key.1 key.2

lemma zetaR_aux (hJ : Prims J M r) {nx : Array (Array ℕ)} (hnx : NxOk D φ J r nx) (hl : Loc D φ P f ix)
    (hP : ∀ x u p, P x → x ≤ u → ¬ P u → u ≤ p → ¬ P p) {F : L → ℕ → ℕ} (hF : ∀ p q, ¬ P p → F p q = 0) :
    ∀ (m k : ℕ), k + m = r → ∀ v : Array ℕ, Rows φ f v s (fun x q => FS J r k (F · q) x) →
      Rows φ f (zetaR nx f ix f.size (maskL s) m k v) s fun x q => FS J r r (F · q) x
  | 0, k, h, v, hv => by obtain rfl : k = r := by omega
                         exact hv
  | m + 1, k, h, v, hv => by
    rw [zetaR]
    exact zetaR_aux hJ hnx hl hP hF m (k + 1) (by omega) _
      (stepR_spec hJ hnx hl hP hF (by omega) f.size 0 (by omega) v hv.1 fun t' ht' => by simpa using hv.2 t' ht')

open Classical in
lemma zetaR_spec (hJ : Prims J M r) {nx : Array (Array ℕ)} (hnx : NxOk D φ J r nx) (hr : nx.size = r) (hl : Loc D φ P f ix)
    (hP : ∀ x u p, P x → x ≤ u → ¬ P u → u ≤ p → ¬ P p) {F : L → ℕ → ℕ} (hF : ∀ p q, ¬ P p → F p q = 0)
    {v : Array ℕ} (hv : Rows φ f v s F) :
    Rows φ f (zetaR nx f ix f.size (maskL s) nx.size 0 v) s fun x q => ∑ p : L, if x ≤ p then F p q else 0 := by
  have h := zetaR_aux (s := s) hJ hnx hl hP hF r 0 (by omega) v
    ⟨hv.1, fun t ht => (hv.2 t ht).trans (pk_congr fun q _ => by
      show F (φ f[t]!) q ≡ FS J r 0 (F · q) (φ f[t]!) [MOD 128]
      rw [FS_zero hJ])⟩
  rw [hr]
  exact ⟨h.1, fun t ht => (h.2 t ht).trans (pk_congr fun q _ => by
    show FS J r r (F · q) (φ f[t]!) ≡ _ [MOD 128]
    rw [FS_end])⟩

open Classical in
/-- twice: the number of steps in between -/
lemma zeta_two (hJ : Prims J M r) {nx : Array (Array ℕ)} (hnx : NxOk D φ J r nx) (hr : nx.size = r) (hl : Loc D φ P f ix)
    (hP : ∀ x u p, P x → x ≤ u → ¬ P u → u ≤ p → ¬ P p) {F : L → ℕ → ℕ} (hF : ∀ p q, ¬ P p → F p q = 0)
    {v : Array ℕ} (hv : Rows φ f v s F) :
    Rows φ f (zetaR nx f ix f.size (maskL s) nx.size 0 (zetaR nx f ix f.size (maskL s) nx.size 0 v)) s
      fun x q => ∑ p : L, bt x p * F p q := by
  have h1 := zetaR_spec hJ hnx hr hl hP hF hv
  have h2 := zetaR_spec (s := s) hJ hnx hr hl hP (F := fun x q => if P x then ∑ p : L, if x ≤ p then F p q else 0 else 0)
    (fun x q hx => if_neg hx) ⟨h1.1, fun t ht => (h1.2 t ht).trans (by simp only [if_pos (hl.mem t ht)])⟩
  refine ⟨h2.1, fun t ht => (h2.2 t ht).trans (pk_congr fun q _ => ?_)⟩
  refine congrArg (· % 128) ?_
  simp only
  have : ∀ m : L, (if φ f[t]! ≤ m then (if P m then ∑ p : L, (if m ≤ p then F p q else 0) else 0) else 0) =
      ∑ p : L, if φ f[t]! ≤ m ∧ m ≤ p then F p q else 0 := by
    intro m
    split_ifs with h h'
    · simp [h]
    · refine (sum_eq_zero fun p _ => ?_).symm
      split_ifs with h3
      · exact hF p q (hP _ m p (hl.mem t ht) h h' h3.2)
      · rfl
    · simp [h]
  rw [sum_congr rfl fun m _ => this m, sum_comm]
  refine sum_congr rfl fun p _ => ?_
  unfold bt
  rw [sum_mul]
  exact sum_congr rfl fun m _ => by rw [ite_mul, one_mul, zero_mul]

lemma cenT_spec {ix1 ix2 R : Array ℕ} {c : UInt64} {n : ℕ} {G : ℕ → ℕ → ℕ}
    (h1 : ∀ t < D.size, ix1[posOf H (opB b D[t]! c)]! < n)
    (h2 : ∀ t < D.size, R[ix2[posOf H (opB (!b) D[t]! c)]!]! = pk s (G t)) :
    ∀ (k t : ℕ), t + k = D.size → ∀ v : Array ℕ, v.size = n → ∀ F : ℕ → ℕ → ℕ, (∀ p < n, v[p]! = pk s (F p)) →
      (cenT b D H ix1 ix2 R c (maskL s) k t v).size = n ∧ ∀ p < n, (cenT b D H ix1 ix2 R c (maskL s) k t v)[p]! =
        pk s fun q => F p q + ∑ i ∈ range k, if ix1[posOf H (opB b D[t + i]! c)]! = p then G (t + i) q else 0
  | 0, t, _, v, hv, F, h => ⟨hv, fun p hp => by simpa [cenT] using h p hp⟩
  | k + 1, t, ht, v, hv, F, h => by
    rw [cenT]
    have a1 := h1 t (by omega)
    obtain ⟨h3, h4⟩ := cenT_spec h1 h2 k (t + 1) (by omega)
      (v.set! ix1[posOf H (opB b D[t]! c)]! ((v[ix1[posOf H (opB b D[t]! c)]!]! + R[ix2[posOf H (opB (!b) D[t]! c)]!]!) &&& maskL s))
      ((asize_set _).trans hv) (fun p q => F p q + if ix1[posOf H (opB b D[t]! c)]! = p then G t q else 0) (fun p hp => by
        rw [aget_set (by omega)]
        split_ifs with e e' e'
        · rw [h _ a1, h2 t (by omega), maskL_eq, pk_add, e]
        · exact absurd e.symm e'
        · exact absurd e'.symm e
        · simpa using h p hp)
    refine ⟨h3, fun p hp => (h4 p hp).trans (pk_congr fun q _ => ?_)⟩
    rw [sum_range_succ', add_assoc]
    simp only [Nat.add_zero, Nat.add_assoc, Nat.add_comm 1]
    exact congrArg (· % 128) (congrArg (F p q + ·) (Nat.add_comm _ _))

/-- a sum over the lattice of a function that is zero without `P` -/
lemma Loc.sum (R : MRep b D H φ) (hl : Loc D φ P f ix) {G : L → ℕ} (hG : ∀ x, ¬ P x → G x = 0) :
    ∑ x : L, G x = ∑ t ∈ range f.size, G (φ f[t]!) := by
  classical
  rw [R.sum]
  symm
  refine sum_of_injOn (fun t => f[t]!) ?_ (fun t ht => ?_) (fun i hi h0 => ?_) fun _ _ => rfl
  · intro t ht t' ht' e
    have e : f[t]! = f[t']! := e
    rw [← hl.ixf t (by simpa using ht), e, hl.ixf t' (by simpa using ht')]
  · simpa using hl.lt t (by simpa using ht)
  · refine hG _ fun hP => h0 ?_
    obtain ⟨h1, h2⟩ := hl.ex i (mem_range.1 hi) hP
    exact ⟨ix[i]!, by simpa using h1, h2⟩

lemma cubeB_modEq (R : MRep b D H φ) (hj : ∀ i < D.size, ∀ j < D.size, posOf H (opB (!b) D[i]! D[j]!) < D.size ∧
      φ (posOf H (opB (!b) D[i]! D[j]!)) = φ i ⊔ φ j) (hJ : Prims J M r) {nx : Array (Array ℕ)} (hnx : NxOk D φ J r nx)
    (hr : nx.size = r) {k : ℕ} (hk : D.size ≤ 32 * 2 ^ k) {c : ℕ} (hc : c < D.size) :
    cubeB b D H nx (cuts k) D[c]! (sel D.size fun i => leB b D[i]! D[c]!) (sel D.size fun i => leB (!b) D[i]! D[c]!) ≡
      UU (φ c) [MOD 256] := by
  classical
  have hle' : ∀ x y : UInt64, leB (!b) x y = leB b y x := by
    intro x y; cases b <;> simp [leB, UInt64.and_comm]
  have l1 := loc_mk (D := D) (φ := φ) (Q := fun i => leB b D[i]! D[c]!) (P := fun x => x ≤ φ c) fun i hi => R.hle i hi c hc
  have l2 := loc_mk (D := D) (φ := φ) (Q := fun i => leB (!b) D[i]! D[c]!) (P := fun x => φ c ≤ x) fun i hi => by
    rw [hle']; exact R.hle c hc i hi
  unfold cubeB
  simp only
  generalize sel D.size (fun i => leB b D[i]! D[c]!) = f1 at l1
  have hs2 : (sel D.size fun i => leB (!b) D[i]! D[c]!).size ≤ 32 * 2 ^ k := by
    refine le_trans ?_ hk
    have : ((List.range D.size).filter fun i => leB (!b) D[i]! D[c]!).length ≤ (List.range D.size).length := List.length_filter_le _ _
    simpa [sel] using this
  generalize sel D.size (fun i => leB (!b) D[i]! D[c]!) = f2 at l2 hs2
  generalize placeL f1 f1.size 0 (Array.replicate (D.size + 1) f1.size) = ix1 at l1
  generalize placeL f2 f2.size 0 (Array.replicate (D.size + 1) f2.size) = ix2 at l2
  -- the table of the intervals above the centre
  have t1 := zeta_two (s := f2.size) hJ hnx hr l2 (fun x u p h1 h2 h3 _ => absurd (h1.trans h2) h3)
    (F := fun p q => if p = φ f2[q]! ∧ q < f2.size then 1 else 0)
    (fun p q hp => if_neg fun (h : p = φ f2[q]! ∧ q < f2.size) => hp (h.1 ▸ l2.mem q h.2))
    (v := Array.ofFn (n := f2.size) fun q => 1 <<< (8 * q.1)) ⟨by simp, fun t ht => by
      rw [ofFn_get _ ht, pk_single ht]
      refine pk_congr fun q hq => ?_
      have : t = q ↔ φ f2[t]! = φ f2[q]! := by
        refine ⟨fun h => h ▸ rfl, fun h => ?_⟩
        have := R.bij.injOn (by simpa using l2.lt t ht) (by simpa using l2.lt q hq) h
        rw [← l2.ixf t ht, this, l2.ixf q hq]
      simp only [this, hq, and_true]
      rfl⟩
  generalize zetaR nx f2 ix2 f2.size (maskL f2.size) nx.size 0 _ = R2 at t1 ⊢
  have hcc : ∀ i < D.size, ix1[posOf H (opB b D[i]! D[c]!)]! < f1.size ∧ ∀ p < f1.size,
      (ix1[posOf H (opB b D[i]! D[c]!)]! = p ↔ φ i ⊓ φ c = φ f1[p]!) := by
    intro i hi
    have e1 := R.mtlt i hi c hc
    have e2 := R.hmt i hi c hc
    obtain ⟨e3, e4⟩ := l1.ex _ e1 (by rw [e2]; exact inf_le_right)
    refine ⟨e3, fun p hp => ⟨?_, fun h => ?_⟩⟩
    · rintro rfl
      rw [e4, e2]
    · rw [← e2] at h
      have := R.bij.injOn (by simpa using e1) (by simpa using l1.lt p hp) h
      rw [this, l1.ixf p hp]
  have hR2 : ∀ i < D.size, R2[ix2[posOf H (opB (!b) D[i]! D[c]!)]!]! = pk f2.size fun q => bt (φ i ⊔ φ c) (φ f2[q]!) := by
    intro i hi
    obtain ⟨e1, e2⟩ := hj i hi c hc
    obtain ⟨e3, e4⟩ := l2.ex _ e1 (by rw [e2]; exact le_sup_right)
    rw [t1.2 _ e3]
    refine pk_congr fun q hq => ?_
    simp only [hq, and_true, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, if_true]
    rw [e4, e2]
  obtain ⟨t2, t3⟩ := cenT_spec (b := b) (H := H) (c := D[c]!) (n := f1.size) (fun i hi => (hcc i hi).1) hR2 D.size 0 (by omega)
    (Array.replicate f1.size 0) (by simp) (fun _ _ => 0) (fun p hp => by rw [arep_get _ hp, pk_zero])
  generalize cenT b D H ix1 ix2 R2 D[c]! (maskL f2.size) D.size 0 (Array.replicate f1.size 0) = v at t2 t3 ⊢
  have t4 := zeta_two (s := f2.size) hJ hnx hr l1 (fun x u p h1 h2 h3 h4 h5 => h3 (h4.trans h5))
    (F := fun p q => ∑ a : L, if a ⊓ φ c = p then bt (a ⊔ φ c) (φ f2[q]!) else 0)
    (fun p q hp => sum_eq_zero fun a _ => if_neg fun (h : a ⊓ φ c = p) => hp (h ▸ inf_le_right)) (v := v) ⟨t2, fun t ht => by
      rw [t3 t ht]
      refine pk_congr fun q _ => ?_
      refine congrArg (· % 128) ?_
      simp only [zero_add]
      rw [R.sum]
      exact sum_congr rfl fun i hi => if_congr ((hcc i (mem_range.1 hi)).2 t ht) rfl rfl⟩
  have t5 : ∀ (x : L) (q : ℕ), (∑ p : L, bt x p * ∑ a : L, if a ⊓ φ c = p then bt (a ⊔ φ c) (φ f2[q]!) else 0) = KQ (φ c) x (φ f2[q]!) := by
    intro x q
    unfold KQ
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    simp only [mul_ite, mul_zero, sum_ite_eq, mem_univ, if_true]
  rw [sumTo_eq]
  unfold UU
  rw [l1.sum R fun x hx => sum_eq_zero fun y _ => by rw [KQ_zero (.inl hx), zero_mul]]
  refine sum_modEq fun t ht => ?_
  rw [t4.2 t (mem_range.1 ht), l2.sum R fun y hy => by rw [KQ_zero (.inr hy), zero_mul]]
  simp only [t5]
  exact sqN_pk hs2 _

/-! ### The checks -/

lemma nxT_spec (hj : ∀ i < D.size, ∀ j < D.size, posOf H (opB (!b) D[i]! D[j]!) < D.size ∧
      φ (posOf H (opB (!b) D[i]! D[j]!)) = φ i ⊔ φ j) (hle : ∀ i < D.size, ∀ j < D.size, (leB b D[i]! D[j]! = true ↔ φ i ≤ φ j))
    {J : Array ℕ} (hJ : ∀ k < J.size, J[k]! < D.size) : NxOk D φ (fun k => φ J[k]!) J.size (nxT b D H J) ∧ (nxT b D H J).size = J.size := by
  refine ⟨fun k hk i hi => ?_, by unfold nxT parr; simp⟩
  unfold nxT
  rw [parr_get _ hk, ofFn_get _ hi]
  have hA : (!leB b D[J[k]!]! D[i]! && (List.range J.size).all (fun l => l == k || !leB b D[J[l]!]! D[J[k]!]! ||
      leB b D[J[l]!]! D[i]!)) = true ↔ Ab (fun k => φ J[k]!) J.size k (φ i) := by
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true', Ab]
    refine and_congr ?_ (forall₂_congr fun l hl => ?_)
    · rw [← hle _ (hJ k hk) i hi, Bool.not_eq_true]
    · rw [← hle _ (hJ l hl) i hi, ← hle _ (hJ l hl) _ (hJ k hk), Bool.not_eq_true, or_assoc]
  constructor
  · intro h
    rw [if_pos (hA.2 h)]
    exact hj i hi _ (hJ k hk)
  · intro h
    rw [if_neg (mt hA.1 h)]

lemma leB_op {b : Bool} {x y X : UInt64} (h1 : leB b x X = true) (h2 : leB b y X = true) : leB b (opB (!b) x y) X = true := by
  cases b
  · simp only [leB, opB, Bool.false_eq_true, if_false, beq_iff_eq, Bool.not_false, if_true] at *
    rw [UInt64.and_assoc, h2, h1]
  · simp only [leB, opB, Bool.not_true, Bool.false_eq_true, if_false, beq_iff_eq, if_true] at *
    refine mask_ext fun t ht => ?_
    have e1 := congrArg (pt · t) h1
    have e2 := congrArg (pt · t) h2
    simp only [pt_and _ _ ht, pt_or _ _ ht] at *
    revert e1 e2
    cases pt x t <;> cases pt y t <;> cases pt X t <;> decide

lemma fold_le {b : Bool} {D : Array UInt64} {X Y : UInt64} : ∀ (l : List ℕ) (m : UInt64), leB b m X = true →
    (∀ j ∈ l, leB b D[j]! Y = true → leB b D[j]! X = true) →
    leB b (l.foldl (fun m j => if leB b D[j]! Y then opB (!b) m D[j]! else m) m) X = true
  | [], _, h, _ => h
  | j :: l, m, h, hl => by
    rw [List.foldl_cons]
    refine fold_le l _ ?_ fun j' hj' => hl j' (List.mem_cons_of_mem _ hj')
    split_ifs with h1
    · exact leB_op h (hl j (by simp) h1)
    · exact h

lemma primOk_spec (R : MRep b D H φ) {J M : Array ℕ} (h : primOk b D J M = true) :
    (∀ k < J.size, J[k]! < D.size) ∧ Prims (fun k => φ J[k]!) (fun k => φ M[k]!) J.size := by
  simp only [primOk, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq, Bool.not_eq_true', Bool.or_eq_true,
    beq_iff_eq] at h
  obtain ⟨h1, h2⟩ := h
  have hJ : ∀ k < J.size, J[k]! < D.size := fun k hk => (h1 k hk).1.1.1.1
  have hM : ∀ k < J.size, M[k]! < D.size := fun k hk => (h1 k hk).1.1.1.2
  have ex : ∀ x : L, ∃ i < D.size, φ i = x := fun x => by
    obtain ⟨i, hi, e⟩ := R.bij.surjOn (Set.mem_univ x)
    exact ⟨i, by simpa using hi, e⟩
  refine ⟨hJ, fun k hk => ?_, fun k hk x => ?_, fun k hk l hl => ?_, fun x p hxp => ?_⟩
  · rw [← R.hle _ (hJ k hk) _ (hM k hk), Bool.not_eq_true]; exact (h1 k hk).1.1.2
  · obtain ⟨i, hi, rfl⟩ := ex x
    rw [← R.hle _ (hJ k hk) i hi, ← R.hle i hi _ (hM k hk)]; exact (h1 k hk).2 i hi
  · rw [← R.hle _ (hJ l hl) _ (hJ k hk), Bool.not_eq_true, ← or_assoc]; exact (h1 k hk).1.2 l hl
  · obtain ⟨i, hi, rfl⟩ := ex x
    obtain ⟨j, hj, rfl⟩ := ex p
    rw [← R.hle j hj i hi, ← h2 j hj, ← Array.foldl_toList]
    refine fold_le _ _ ?_ fun t ht h3 => ?_
    · cases b
      · simp only [leB, Bool.false_eq_true, if_false, beq_iff_eq]
        refine mask_ext fun t ht => ?_
        rw [pt_and _ _ ht, (by decide : ∀ t < 64, pt 18446744073709551615 t = true) t ht, Bool.true_and]
      · simp [leB]
    · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 ht
      have hk' : k < J.size := by simpa using hk
      have e : J.toList[k] = J[k]! := by rw [getElem!_pos J k hk']; simp
      rw [e] at h3 ⊢
      rw [R.hle _ (hJ k hk') _ hi]
      exact hxp k hk' ((R.hle _ (hJ k hk') _ hj).1 h3)

end

/-- **Three swaps and the group of `ws`, modulo 256.** -/
theorem card_cube {ws sy : List Word} {N v : ℕ} (h : cube ws sy N = some v)
    (hN : Nat.card {f : Dedekind.D 6 // ∀ g ∈ wg ws, gEl 6 g • f = f} = N) :
    Nat.card {f : Dedekind.D 10 // ∀ g ∈ gridGens ws, gEl 10 g • f = f} ≡ v [MOD 256] := by
  unfold cube at h
  simp only at h
  generalize mkD ws = D at h
  generalize mkH D = H at h
  generalize mkRed D.size (sy.map (sgT D H)) = Rd at h
  generalize (mkPrim D H).1 = J at h
  generalize (mkPrim D H).2 = M at h
  split_ifs at h with hl hs
  simp only [Bool.and_eq_true] at hl
  obtain ⟨⟨⟨⟨hl, hy⟩, hR⟩, hp⟩, hp'⟩ := hl
  simp only [List.all_eq_true] at hy
  simp only [Option.some.injEq] at h
  have R := mrep hl hN
  have R' := mrep' hl hN
  have hj : ∀ i < D.size, ∀ j < D.size, posOf H (opB (!true) D[i]! D[j]!) < D.size ∧
      φw ws D (posOf H (opB (!true) D[i]! D[j]!)) = φw ws D i ⊔ φw ws D j := fun i hi j hj => ⟨R'.mtlt i hi j hj, R'.hmt i hi j hj⟩
  have hj' : ∀ i < D.size, ∀ j < D.size, posOf H (opB (!false) D[i]! D[j]!) < D.size ∧
      OrderDual.toDual (φw ws D (posOf H (opB (!false) D[i]! D[j]!))) =
        OrderDual.toDual (φw ws D i) ⊔ OrderDual.toDual (φw ws D j) :=
    fun i hi j hj => ⟨R.mtlt i hi j hj, congrArg OrderDual.toDual (R.hmt i hi j hj)⟩
  obtain ⟨p1, p2⟩ := primOk_spec R hp
  obtain ⟨p3, p4⟩ := primOk_spec R' hp'
  obtain ⟨n1, n2⟩ := nxT_spec hj R.hle p1
  obtain ⟨n3, n4⟩ := nxT_spec hj' R'.hle p3
  rw [Nat.card_congr (((splitEquiv 6).subtypeEquiv (fix_grid (latOk_spec hl).2.1)).trans (liftS (Lw ws))), ← h, count_cube, R.sum]
  refine (Nat.ModEq.trans (redSum_modEq hR (G := fun m => UU (φw ws D m)) ?_ fun m hm => ?_).symm (Nat.mod_modEq _ _).symm)
  · intro s hs'
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hs'
    obtain ⟨-, r1, ρ, -, -, r2⟩ := sg_iso hl hN (hy w hw)
    refine fun i hi => ⟨r1 i hi, ?_⟩
    show UU (φw ws D _) = UU (φw ws D i)
    rw [r2 i hi, UU_iso]
  · unfold cubeIn
    simp only
    split_ifs
    · exact cubeB_modEq R hj p2 n1 n2 hs hm
    · exact (cubeB_modEq R' hj' p4 n3 n4 hs hm).trans (congrArg (· % 256) (UU_dual _))

/-- the same modulo 128 -/
theorem card_cube128 {ws sy : List Word} {N v : ℕ} (h : (cube ws sy N).map (· % 128) = some v)
    (hN : Nat.card {f : Dedekind.D 6 // ∀ g ∈ wg ws, gEl 6 g • f = f} = N) :
    Nat.card {f : Dedekind.D 10 // ∀ g ∈ gridGens ws, gEl 10 g • f = f} ≡ v [MOD 128] := by
  obtain ⟨u, h1, rfl⟩ := Option.map_eq_some_iff.1 h
  exact ((card_cube h1 hN).of_dvd (by norm_num)).trans (Nat.mod_modEq _ _).symm

end Dedekind.Collapse
