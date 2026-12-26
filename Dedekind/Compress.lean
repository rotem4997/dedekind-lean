import Dedekind.Dual
import DedekindFast

/-!
# Correctness of the count on classes of points
-/

namespace Dedekind

/-! ### Bits -/

lemma testBit_orLoop (f : ℕ → ℕ) (m i acc x : ℕ) :
    (orLoop f m i acc).testBit x = true ↔ acc.testBit x = true ∨ ∃ j < m, (f (i + j)).testBit x = true := by
  induction m generalizing i acc with
  | zero => simp [orLoop]
  | succ m ih =>
    rw [orLoop, ih, Nat.testBit_or, Bool.or_eq_true]
    constructor
    · rintro ((h | h) | ⟨j, hj, h⟩)
      · exact Or.inl h
      · exact Or.inr ⟨0, by omega, h⟩
      · exact Or.inr ⟨j + 1, by omega, by rwa [show i + (j + 1) = i + 1 + j by omega]⟩
    · rintro (h | ⟨j, hj, h⟩)
      · exact Or.inl (Or.inl h)
      · rcases j with _ | j
        · exact Or.inl (Or.inr h)
        · exact Or.inr ⟨j, by omega, by rwa [show i + 1 + j = i + (j + 1) by omega]⟩

lemma testBit_classMask (V : ℕ) (q : ℕ → Bool) (x : ℕ) :
    (classMask V q).testBit x = (decide (x < V) && q x) := by
  rw [Bool.eq_iff_iff, classMask, orTo, testBit_orLoop]
  simp only [Nat.zero_testBit, Bool.false_eq_true, false_or, zero_add, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨j, hj, h⟩
    split_ifs at h with hq
    · rw [Nat.one_shiftLeft, Nat.testBit_two_pow, decide_eq_true_eq] at h
      subst h; exact ⟨hj, hq⟩
    · simp at h
  · rintro ⟨hx, hq⟩
    exact ⟨x, hx, by simp [hq, Nat.one_shiftLeft, Nat.testBit_two_pow_self]⟩

namespace W4

lemma bit_or (s t : W4) (i : ℕ) : (s.or t).bit i = (s.bit i || t.bit i) := by
  unfold bit word or
  split_ifs <;> simp

lemma bit_diff (s t : W4) (i : ℕ) : (s.diff t).bit i = (s.bit i && !t.bit i) := by
  unfold bit word diff
  have key : ∀ (x y : UInt64) (j : ℕ), (x ^^^ (x &&& y)).toNat.testBit j =
      (x.toNat.testBit j && !y.toNat.testBit j) := by
    intro x y j
    rw [UInt64.toNat_xor, UInt64.toNat_and, Nat.testBit_xor, Nat.testBit_and]
    cases x.toNat.testBit j <;> cases y.toNat.testBit j <;> rfl
  split_ifs <;> first | exact key _ _ _ | simp

lemma testBit_u64 (m i : ℕ) (h : i < 64) : (m.toUInt64).toNat.testBit i = m.testBit i := by
  show (UInt64.ofNat m).toNat.testBit i = _
  rw [UInt64.toNat_ofNat', Nat.testBit_mod_two_pow]; simp [h]

lemma bit_ofNat (m i : ℕ) (h : i < 256) : (ofNat m).bit i = m.testBit i := by
  have h64 : i % 64 < 64 := Nat.mod_lt _ (by norm_num)
  have hi := Nat.div_add_mod i 64
  have hq : i / 64 < 4 := by omega
  unfold bit word ofNat
  interval_cases hk : i / 64 <;> simp only [if_true, if_false, one_ne_zero, OfNat.ofNat_ne_zero,
    OfNat.ofNat_ne_one, Nat.reduceEqDiff] <;> rw [testBit_u64 _ _ h64]
  · exact congrArg _ (by omega)
  all_goals rw [Nat.testBit_shiftRight]; exact congrArg _ (by omega)

lemma isZero_iff {s : W4} (h : s.isZero = true) (i : ℕ) : s.bit i = false := by
  simp only [isZero, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  unfold bit word
  split_ifs <;> simp [h1, h2, h3, h4]

end W4

lemma bit_orWord (t : Array W4) (m b : ℕ) (w : UInt64) (acc : W4) (i : ℕ) :
    (orWord t m b w acc).bit i = true ↔ acc.bit i = true ∨
      ∃ j < m, (t[b + 256 * j + w.toNat / 2 ^ (8 * j) % 256]!).bit i = true := by
  induction m generalizing b w acc with
  | zero => simp [orWord]
  | succ m ih =>
    have e0 : (w &&& 255).toNat = w.toNat % 256 := by
      rw [UInt64.toNat_and]
      exact Nat.and_two_pow_sub_one_eq_mod w.toNat 8
    have e1 : (w >>> 8).toNat = w.toNat / 256 := by
      rw [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]; rfl
    have e2 : ∀ j, w.toNat / 256 / 2 ^ (8 * j) = w.toNat / 2 ^ (8 * (j + 1)) := by
      intro j
      rw [Nat.div_div_eq_div_mul, show 8 * (j + 1) = 8 + 8 * j by ring, pow_add]; norm_num
    rw [orWord, ih, W4.bit_or, Bool.or_eq_true, e0, e1]
    constructor
    · rintro ((h | h) | ⟨j, hj, h⟩)
      · exact Or.inl h
      · exact Or.inr ⟨0, by omega, by simpa using h⟩
      · refine Or.inr ⟨j + 1, by omega, ?_⟩
        rw [e2] at h
        rwa [show b + 256 * (j + 1) = b + 256 + 256 * j by ring]
    · rintro (h | ⟨j, hj, h⟩)
      · exact Or.inl (Or.inl h)
      · rcases j with _ | j
        · exact Or.inl (Or.inr (by simpa using h))
        · refine Or.inr ⟨j, by omega, ?_⟩
          rw [e2]
          rwa [show b + 256 + 256 * j = b + 256 * (j + 1) by ring]

lemma ofFn_get' {α : Type*} [Inhabited α] {n : ℕ} (f : Fin n → α) {i : ℕ} (h : i < n) :
    (Array.ofFn f)[i]! = f ⟨i, h⟩ := by
  rw [getElem!_pos _ _ (by simpa using h)]; simp

lemma bit_applyT {V : ℕ} (hV : V ≤ 256) (π : ℕ → ℕ) (hπ : ∀ c < V, π c < V) (s : W4) {c : ℕ} (hc : c < V) :
    (applyT (permTab V π) s).bit c = s.bit (π c) := by
  have hp := hπ c hc
  -- entry of the table
  have ent : ∀ b < 32, ∀ w < 256, ((permTab V π)[256 * b + w]!).bit c =
      (decide (π c / 8 = b) && w.testBit (π c % 8)) := by
    intro b hb w hw
    unfold permTab
    rw [ofFn_get' _ (by omega)]
    simp only []
    rw [W4.bit_ofNat _ _ (by omega), testBit_classMask]
    rw [show (256 * b + w) / 256 = b by omega, show (256 * b + w) % 256 = w by omega]
    simp only [hc, decide_true, Bool.true_and]
    rfl
  -- one word
  have wd : ∀ k < 4, ∀ (w : UInt64), (∃ j < 8,
      ((permTab V π)[2048 * k + 256 * j + w.toNat / 2 ^ (8 * j) % 256]!).bit c = true) ↔
      (π c / 64 = k ∧ w.toNat.testBit (π c % 64) = true) := by
    intro k hk w
    have hb : ∀ j < 8, ((permTab V π)[2048 * k + 256 * j + w.toNat / 2 ^ (8 * j) % 256]!).bit c =
        (decide (π c / 8 = 8 * k + j) && w.toNat.testBit (8 * j + π c % 8)) := by
      intro j hj
      rw [show 2048 * k + 256 * j = 256 * (8 * k + j) by ring,
        ent _ (by omega) _ (Nat.mod_lt _ (by norm_num))]
      congr 1
      rw [show (256 : ℕ) = 2 ^ 8 from rfl, Nat.testBit_mod_two_pow, ← Nat.shiftRight_eq_div_pow,
        Nat.testBit_shiftRight]
      simp [show π c % 8 < 8 from Nat.mod_lt _ (by norm_num)]
    constructor
    · rintro ⟨j, hj, h⟩
      rw [hb j hj, Bool.and_eq_true, decide_eq_true_eq] at h
      refine ⟨by omega, ?_⟩
      rw [show π c % 64 = 8 * j + π c % 8 by omega]; exact h.2
    · rintro ⟨h1, h2⟩
      refine ⟨π c % 64 / 8, by omega, ?_⟩
      rw [hb _ (by omega), Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨by omega, ?_⟩
      rwa [show 8 * (π c % 64 / 8) + π c % 8 = π c % 64 by omega]
  have w0 := wd 0 (by norm_num) s.a
  have w1 := wd 1 (by norm_num) s.b
  have w2 := wd 2 (by norm_num) s.c
  have w3 := wd 3 (by norm_num) s.d
  simp only [Nat.mul_zero, Nat.reduceMul] at w0 w1 w2 w3
  have hz : (⟨0, 0, 0, 0⟩ : W4).bit c = false := W4.isZero_iff rfl c
  rw [Bool.eq_iff_iff]
  unfold applyT
  rw [bit_orWord, bit_orWord, bit_orWord, bit_orWord, w0, w1, w2, w3, hz]
  unfold W4.bit W4.word
  have hq : π c / 64 < 4 := by omega
  interval_cases hk : π c / 64 <;> simp

/-! ### The classes -/

variable {n : ℕ} {gens : Gens}

/-- the points in the classes of `s` -/
def CTab.set (T : CTab) (n : ℕ) (s : W4) : Finset (Fin (2^n)) :=
  Finset.univ.filter fun x => s.bit T.cls[x.1]! = true

lemma exists_nat (T : CTab) (n : ℕ) (s : W4) : ∃ S : ℕ, (∀ x < 2^n, S.testBit x = s.bit T.cls[x]!) ∧
    toSet n S = T.set n s := by
  refine ⟨classMask (2^n) fun x => s.bit T.cls[x]!, fun x hx => by rw [testBit_classMask]; simp [hx], ?_⟩
  ext x
  simp only [toSet, CTab.set, Finset.mem_filter, Finset.mem_univ, true_and, testBit_classMask, x.2,
    decide_true, Bool.true_and]

lemma stepPt_lt (hok : gensOk n gens = true) {s : SymStep} (hs : stepOk n gens s = true) {x : ℕ} (hx : x < 2^n) :
    stepPt n s x < 2^n := by
  cases s with
  | none =>
    show x ^^^ (2^n - 1) < 2^n
    exact Nat.xor_lt_two_pow hx (by have := Nat.two_pow_pos n; omega)
  | some w => exact wPi_lt (symOk_spec hs).1 hx

structure CTab.Good (T : CTab) (n : ℕ) (gens : Gens) : Prop where
  hV : T.V ≤ 256
  hcls : ∀ x < 2^n, T.cls[x]! < T.V
  hrow : ∀ p < T.V, rowOk n (acts n gens) T p = true

lemma CTab.good {T : CTab} (h : T.ok n gens = true) : T.Good n gens := by
  simp only [CTab.ok, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

lemma N_apply (hok : gensOk n gens = true) {T : CTab} (hT : T.Good n gens) {s : SymStep}
    (hs : stepOk n gens s = true) (hp : piOk n T s = true) (u : W4) :
    (sys n gens hok).N (T.set n (applyT (permTab T.V fun c => (stepPi n T s)[c]!) u)) =
      (sys n gens hok).N (T.set n u) := by
  obtain ⟨S, hS, hS'⟩ := exists_nat T n u
  rw [← hS']
  -- the same step on point masks
  let S1 := match s with
    | none => negM n S
    | some w => wM n w S
  have h1 : (sys n gens hok).N (toSet n S1) = (sys n gens hok).N (toSet n S) := by
    cases s with
    | none => exact N_negM hok S
    | some w => exact N_wM hok hs S
  rw [← h1]
  congr 1
  simp only [piOk, List.all_eq_true, List.mem_range, beq_iff_eq] at hp
  have hπ : ∀ c < T.V, (stepPi n T s)[c]! < T.V := by
    intro c hc
    unfold stepPi
    rw [ofFn_get' _ hc]
    have hr := hT.hrow c hc
    simp only [rowOk, Bool.and_eq_true, decide_eq_true_eq] at hr
    exact hT.hcls _ (stepPt_lt hok hs hr.1.1)
  ext x
  simp only [CTab.set, toSet, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [bit_applyT hT.hV _ hπ _ (hT.hcls x x.2), hp x x.2, ← hS _ (stepPt_lt hok hs x.2)]
  have : S1.testBit x = S.testBit (stepPt n s x) := by
    cases s with
    | none => exact testBit_negM x.2
    | some w => exact testBit_wM (symOk_spec hs).1 x.2
  rw [this]

lemma N_walkC (hok : gensOk n gens = true) {T : CTab} (hT : T.Good n gens) (u : W4) : ∀ (sy : List SymStep),
    (∀ s ∈ sy, stepOk n gens s = true ∧ piOk n T s = true) → ∀ c b,
    (sys n gens hok).N (T.set n c) = (sys n gens hok).N (T.set n u) →
    (sys n gens hok).N (T.set n b) = (sys n gens hok).N (T.set n u) →
    (sys n gens hok).N (T.set n (walkC (sy.map fun s => permTab T.V fun c => (stepPi n T s)[c]!) c b)) =
      (sys n gens hok).N (T.set n u) := by
  intro sy
  induction sy with
  | nil => intro _ c b _ hb; exact hb
  | cons s sy ih =>
    intro h c b hc hb
    have hs := h s (by simp)
    have hc' := (N_apply hok hT hs.1 hs.2 c).trans hc
    simp only [List.map_cons, walkC]
    refine ih (fun w hw => h w (by simp [hw])) _ _ hc' ?_
    split_ifs
    · exact hc'
    · exact hb

/-- the memo is correct -/
def InvC (hok : gensOk n gens = true) (T : CTab) (m : MemoW) : Prop :=
  ∀ (s : W4) v, m[s]? = some v → v = (sys n gens hok).N (T.set n s)

lemma set_diff (hok : gensOk n gens = true) {T : CTab} (s r : W4) (R : ℕ) (x : Fin (2^n)) (a : Bool)
    (h1 : ∀ y : Fin (2^n), R.testBit y.1 = true ↔ ∃ b, (sys n gens hok).imp (x, a) (y, b))
    (h2 : ∀ y < 2^n, R.testBit y = r.bit T.cls[y]!) :
    T.set n (s.diff r) = T.set n s \ (sys n gens hok).R x a := by
  classical
  ext y
  simp only [CTab.set, ImpSys.R, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
    W4.bit_diff, Bool.and_eq_true, Bool.not_eq_true', ← h1, h2 y y.2, Bool.not_eq_true]

lemma cntC_sound (hok : gensOk n gens = true) {T : CTab} (hT : T.Good n gens) {ts : List (Array W4)}
    (hts : ∀ s, (sys n gens hok).N (T.set n (walkC ts s s)) = (sys n gens hok).N (T.set n s))
    (k : ℕ) (s0 : W4) (m : MemoW) (hm : InvC hok T m) {v m'}
    (h : cntC ts T k s0 m = some (v, m')) :
    v = (sys n gens hok).N (T.set n s0) ∧ InvC hok T m' := by
  classical
  induction k generalizing s0 m v m' with
  | zero => simp [cntC] at h
  | succ k ih =>
    unfold cntC at h
    split_ifs at h with h0
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨?_, hm⟩
      have : T.set n s0 = ∅ := by
        ext x; simp [CTab.set, W4.isZero_iff h0]
      rw [this, ImpSys.N_empty]
    · simp only at h
      rw [← hts s0]
      generalize walkC ts s0 s0 = S at h ⊢
      split at h
      · next v0 hv =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨hm S _ hv, hm⟩
      · by_cases hp : (S.bit S.top && decide (S.top < T.V)) = true
        swap
        · rw [if_neg hp] at h; simp at h
        rw [if_pos hp] at h
        rw [Bool.and_eq_true, decide_eq_true_eq] at hp
        obtain ⟨hp, hpV⟩ := hp
        generalize S.top = p at h hp hpV
        have hr := hT.hrow p hpV
        unfold rowOk at hr
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hr
        obtain ⟨⟨hx, hcl⟩, hr⟩ := hr
        split at hr
        · simp at hr
        next r hr' =>
        simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hr
        obtain ⟨⟨hb1, hb0⟩, hbits⟩ := hr
        obtain ⟨s1, s0', b1, b0⟩ := mkRow_spec hok hx hr'
        have hmem : (⟨T.rep[p]!, hx⟩ : Fin (2^n)) ∈ T.set n S := by simp [CTab.set, hcl, hp]
        have hbr := ImpSys.card_branch (I := sys n gens hok) hmem
        rw [← hb1, ← hb0] at h
        have d1 := set_diff hok S T.r1[p]! r.r1 ⟨T.rep[p]!, hx⟩ true s1 fun y hy => (hbits y hy).1
        have d0 := set_diff hok S T.r0[p]! r.r0 ⟨T.rep[p]!, hx⟩ false s0' fun y hy => (hbits y hy).2
        split at h
        · simp at h
        · next v1 m1 h1 =>
          split at h
          · simp at h
          · next v0 m0 h2 =>
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            have e1 : v1 = (if (sys n gens hok).imp (⟨T.rep[p]!, hx⟩, true) (⟨T.rep[p]!, hx⟩, false) then 0
                else (sys n gens hok).N (T.set n S \ (sys n gens hok).R ⟨T.rep[p]!, hx⟩ true)) ∧ InvC hok T m1 := by
              by_cases hb : r.bad1 = true
              · rw [if_pos hb] at h1
                simp only [Option.some.injEq, Prod.mk.injEq] at h1
                rw [if_pos (b1.1 hb)]
                exact ⟨h1.1.symm, h1.2 ▸ hm⟩
              · rw [if_neg hb] at h1
                rw [if_neg (fun h => hb (b1.2 h)), ← d1]
                exact ih _ _ hm h1
            have e0 : v0 = (if (sys n gens hok).imp (⟨T.rep[p]!, hx⟩, false) (⟨T.rep[p]!, hx⟩, true) then 0
                else (sys n gens hok).N (T.set n S \ (sys n gens hok).R ⟨T.rep[p]!, hx⟩ false)) ∧ InvC hok T m0 := by
              by_cases hb : r.bad0 = true
              · rw [if_pos hb] at h2
                simp only [Option.some.injEq, Prod.mk.injEq] at h2
                rw [if_pos (b0.1 hb)]
                exact ⟨h2.1.symm, h2.2 ▸ e1.2⟩
              · rw [if_neg hb] at h2
                rw [if_neg (fun h => hb (b0.2 h)), ← d0]
                exact ih _ _ e1.2 h2
            have hv : v1 + v0 = (sys n gens hok).N (T.set n S) := by rw [hbr, ← e1.1, ← e0.1]
            refine ⟨hv, fun S' v' h' => ?_⟩
            rw [Std.HashMap.getElem?_insert] at h'
            split_ifs at h' with hS
            · simp only [beq_iff_eq] at hS
              subst hS
              simp only [Option.some.injEq] at h'
              rw [← h', hv]
            · exact e0.2 S' v' h'

/-- **Certified fixed-point count on classes, up to symmetry and duality.** -/
theorem card_fixed_class {sy : List SymStep} {v : ℕ} (h : countC n gens sy = some v) :
    Nat.card {f : D n // ∀ g ∈ gens, gEl n g • f = f} = v := by
  unfold countC at h
  simp only at h
  generalize mkCTab n gens = T at h
  split_ifs at h with h1
  simp only [Bool.and_eq_true, List.all_eq_true] at h1
  obtain ⟨⟨hok, hT⟩, hsy⟩ := h1
  have hT := CTab.good hT
  rw [Option.map_eq_some_iff] at h
  obtain ⟨⟨v', m'⟩, h, rfl⟩ := h
  have := (cntC_sound hok hT (fun s => N_walkC hok hT s sy hsy s s rfl rfl) _ _ _
    (fun S v h => by simp at h) h).1
  simp only at this ⊢
  rw [← N_univ hok, this]
  congr 1
  ext x
  have hc := hT.hcls x x.2
  have hV := hT.hV
  simp only [CTab.set, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [W4.bit_ofNat _ _ (by omega), testBit_classMask]
  simp [hc]

end Dedekind
