import Dedekind.Branch
import DedekindCompute

/-!
# Bitmask arithmetic on subsets of the cube

A point of the `n`-cube is a natural number `< 2^n`; a set of points is a natural number
`< 2^(2^n)`. All operations are plain `Nat` operations, so they run fast natively and in the kernel.
-/

namespace Dedekind

lemma testBit_fullM (n x : ℕ) : (fullM n).testBit x = decide (x < 2 ^ n) := by
  simp [fullM, Nat.testBit_two_pow_sub_one]

lemma testBit_zM {n b x : ℕ} (hb : b < n) : (zM n b).testBit x = (decide (x < 2 ^ n) && !x.testBit b) := by
  induction n generalizing x with
  | zero => omega
  | succ n ih =>
    unfold zM
    have hp : (2:ℕ)^(n+1) = 2^n + 2^n := by ring
    split_ifs with h
    · subst h
      rw [testBit_fullM]
      by_cases h1 : x < 2^b
      · have : x < 2^(b+1) := by omega
        simp [h1, this, Nat.testBit_lt_two_pow h1]
      · by_cases h2 : x < 2^(b+1)
        · have : x.testBit b = true := by
            rw [Nat.testBit_eq_decide_div_mod_eq]
            have : x / 2^b = 1 := by
              rw [Nat.div_eq_iff (by positivity)]; omega
            simp [this]
          simp [h1, this]
        · simp [h1, h2]
    · have hb' : b < n := by omega
      rw [Nat.testBit_or, Nat.testBit_shiftLeft, ih hb', ih hb']
      by_cases h1 : x < 2^n
      · have h2 : x < 2^(n+1) := by omega
        have h3 : ¬ (2^n ≤ x) := by omega
        simp [h1, h2]
      · have h4 : 2^n ≤ x := by omega
        obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le h4
        have h5 : (2^n + y).testBit b = y.testBit b := by
          rw [Nat.testBit_two_pow_add_gt hb']
        have h6 : (2^n + y < 2^(n+1)) ↔ y < 2^n := by omega
        simp [h5, h6]

lemma xor_two_pow_of_false {x b : ℕ} (h : x.testBit b = false) : x ^^^ 2^b = x + 2^b := by
  have h0 : x &&& 2^b = 0 := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.testBit_two_pow]
    by_cases hi : b = i
    · subst hi; simp [h]
    · simp [hi]
  have hx : x < 2^(x+b+1) := lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hb : 2^b < 2^(x+b+1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have h1 : BitVec.ofNat (x+b+1) x &&& BitVec.ofNat (x+b+1) (2^b) = 0#(x+b+1) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hb, h0, Nat.zero_mod]
  have h2 := BitVec.toNat_add_of_and_eq_zero h1
  rw [BitVec.add_eq_or_of_and_eq_zero _ _ h1] at h2
  simp only [BitVec.toNat_or, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hb] at h2
  rw [← h2]
  apply Nat.eq_of_testBit_eq
  intro i
  have h3 := congrArg (fun m => m.testBit i) h0
  simp only [Nat.testBit_and, Nat.zero_testBit] at h3
  rw [Nat.testBit_xor, Nat.testBit_or]
  cases h4 : x.testBit i <;> cases h5 : (2^b).testBit i <;> simp_all

lemma xor_two_pow_of_true {x b : ℕ} (h : x.testBit b = true) : 2^b ≤ x ∧ x ^^^ 2^b = x - 2^b := by
  have h1 : (x ^^^ 2^b).testBit b = false := by simp [h, Nat.testBit_two_pow_self]
  have h2 := xor_two_pow_of_false h1
  rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] at h2
  omega

lemma xor_two_pow_lt {n b x : ℕ} (hb : b < n) (hx : x < 2^n) : x ^^^ 2^b < 2^n :=
  Nat.xor_lt_two_pow hx (Nat.pow_lt_pow_right (by norm_num) hb)

lemma testBit_flipM {n b A x : ℕ} (hb : b < n) (hx : x < 2^n) :
    (flipM n b A).testBit x = A.testBit (x ^^^ 2^b) := by
  unfold flipM
  rw [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_and, Nat.testBit_and, Nat.testBit_shiftRight,
    testBit_zM hb, testBit_zM hb]
  cases h : x.testBit b
  · rw [xor_two_pow_of_false h, Nat.add_comm x]
    have : (decide (x ≥ 2^b) && (A.testBit (x - 2^b) && (decide (x - 2^b < 2^n) && !(x - 2^b).testBit b))) = false := by
      by_cases h1 : 2^b ≤ x
      · have : (x - 2^b).testBit b = true := by
          by_contra h2
          have h3 := xor_two_pow_of_false (Bool.eq_false_iff.2 h2)
          rw [Nat.sub_add_cancel h1] at h3
          have : x.testBit b = true := by
            rw [← h3, Nat.testBit_xor, Bool.eq_false_iff.2 h2]; simp [Nat.testBit_two_pow_self]
          rw [h] at this; simp at this
        simp [this]
      · simp [h1]
    rw [this]; simp [hx]
  · obtain ⟨h1, h2⟩ := xor_two_pow_of_true h
    have h3 : (x - 2^b).testBit b = false := by rw [← h2]; simp [h, Nat.testBit_two_pow_self]
    have h4 : x - 2^b < 2^n := lt_of_le_of_lt (Nat.sub_le _ _) hx
    simp [h1, h2, h3, h4]

lemma testBit_upM {n b A x : ℕ} (hb : b < n) (hx : x < 2^n) :
    (upM n b A).testBit x = (A.testBit x || (x.testBit b && A.testBit (x ^^^ 2^b))) := by
  have key := testBit_flipM (A := A) hb hx
  unfold flipM at key
  unfold upM
  rw [Nat.testBit_or] at key ⊢
  cases h : x.testBit b
  · have h0 : ((A &&& zM n b) <<< 2^b).testBit x = false := by
      by_contra hc
      rw [Nat.testBit_shiftLeft, Nat.testBit_and, testBit_zM hb] at hc
      simp only [ge_iff_le, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', Bool.not_eq_false] at hc
      obtain ⟨h1, -, -, h2⟩ := hc
      have h3 := xor_two_pow_of_false h2
      rw [Nat.sub_add_cancel h1] at h3
      have : x.testBit b = true := by
        rw [← h3, Nat.testBit_xor, h2]; simp [Nat.testBit_two_pow_self]
      rw [h] at this; simp at this
    simp [h0]
  · have h0 : ((A >>> 2^b) &&& zM n b).testBit x = false := by
      rw [Nat.testBit_and, testBit_zM hb, h]; simp
    rw [h0, Bool.or_false] at key
    rw [key]; simp

lemma testBit_dnM {n b A x : ℕ} (hb : b < n) (hx : x < 2^n) :
    (dnM n b A).testBit x = (A.testBit x || (!x.testBit b && A.testBit (x ^^^ 2^b))) := by
  unfold dnM
  rw [Nat.testBit_or, Nat.testBit_and, testBit_zM hb, Nat.testBit_shiftRight]
  cases h : x.testBit b
  · rw [xor_two_pow_of_false h, Nat.add_comm x]; simp [hx]
  · simp

lemma testBit_negAuxM {n k A x : ℕ} (hk : k ≤ n) (hx : x < 2^n) :
    (negAuxM n k A).testBit x = A.testBit (x ^^^ (2^k - 1)) := by
  induction k generalizing A with
  | zero => simp [negAuxM]
  | succ k ih =>
    unfold negAuxM
    have h1 : 2^k - 1 < 2^n := by
      have := Nat.pow_le_pow_right (n := 2) (by norm_num) (show k ≤ n by omega)
      have := Nat.two_pow_pos k
      omega
    rw [ih (by omega), testBit_flipM (by omega) (Nat.xor_lt_two_pow hx h1), Nat.xor_assoc]
    congr 2
    rw [xor_two_pow_of_false (by simp [Nat.testBit_two_pow_sub_one])]
    have := Nat.two_pow_pos k
    rw [pow_succ]; omega

lemma testBit_negM {n A x : ℕ} (hx : x < 2^n) :
    (negM n A).testBit x = A.testBit (x ^^^ (2^n - 1)) := testBit_negAuxM le_rfl hx

lemma swapP_lt {n i j x : ℕ} (hi : i < n) (hj : j < n) (hx : x < 2^n) : swapP i j x < 2^n := by
  unfold swapP
  split_ifs
  · exact hx
  · exact xor_two_pow_lt hj (xor_two_pow_lt hi hx)

lemma testBit_swapP (i j x k : ℕ) :
    (swapP i j x).testBit k = x.testBit (if k = i then j else if k = j then i else k) := by
  unfold swapP
  by_cases hij : i = j
  · subst hij; simp only [if_true]
    by_cases h : k = i <;> simp [h]
  · by_cases h : x.testBit i = x.testBit j
    · rw [if_pos h]
      split_ifs with h1 h2
      · subst h1; exact h
      · subst h2; exact h.symm
      · rfl
    · rw [if_neg h]
      split_ifs with h1 h2
      · subst h1
        rw [Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_two_pow_self, Nat.testBit_two_pow_of_ne (Ne.symm hij)]
        cases h5 : x.testBit k <;> cases h6 : x.testBit j <;> simp_all
      · subst h2
        rw [Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_two_pow_self, Nat.testBit_two_pow_of_ne hij]
        cases h5 : x.testBit k <;> cases h6 : x.testBit i <;> simp_all
      · rw [Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_two_pow_of_ne (Ne.symm h1), Nat.testBit_two_pow_of_ne (Ne.symm h2)]
        simp

lemma swapP_swapP (i j x : ℕ) : swapP i j (swapP i j x) = x := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [testBit_swapP, testBit_swapP]
  congr 1
  split_ifs <;> simp_all

lemma testBit_swapM {n i j A x : ℕ} (hi : i < n) (hj : j < n) (hx : x < 2^n) :
    (swapM n i j A).testBit x = A.testBit (swapP i j x) := by
  unfold swapM
  have hxi := xor_two_pow_lt hi hx
  have hxij := xor_two_pow_lt hj hxi
  simp only [Nat.testBit_or, Nat.testBit_xor, Nat.testBit_and]
  rw [testBit_flipM hi hx, testBit_flipM hj hxi, Nat.testBit_and, Nat.testBit_xor,
    testBit_zM hi, testBit_zM hj, testBit_zM hi, testBit_zM hj]
  unfold swapP
  by_cases hij : i = j
  · subst hij; simp
  · have e1 : (x ^^^ 2^i ^^^ 2^j).testBit i = !x.testBit i := by
      rw [Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_two_pow_self, Nat.testBit_two_pow_of_ne (Ne.symm hij)]; simp
    have e2 : (x ^^^ 2^i ^^^ 2^j).testBit j = !x.testBit j := by
      rw [Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_two_pow_self, Nat.testBit_two_pow_of_ne hij]; simp
    rw [e1, e2]
    simp only [hx, hxij, decide_true, Bool.true_and]
    cases h5 : x.testBit i <;> cases h6 : x.testBit j <;> simp

end Dedekind
