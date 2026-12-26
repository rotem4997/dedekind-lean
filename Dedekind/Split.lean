import Dedekind.Compress
import DedekindSplit

/-!
# Correctness of the count that splits into independent components
-/

namespace Dedekind

/-! ### Independent parts multiply -/

section Product

variable {α : Type*} [Fintype α] [DecidableEq α] {I : ImpSys α}

open Classical in
/-- If no value on `S` that is not contradictory in itself forces anything on `S'`, the counts multiply. -/
theorem ImpSys.N_mul {S S' : Finset α} (hd : Disjoint S S')
    (h : ∀ x ∈ S, ∀ y ∈ S', ∀ a b, I.imp (x, a) (y, b) → I.imp (x, a) (x, !a)) :
    I.N (S ∪ S') = I.N S * I.N S' := by
  unfold ImpSys.N
  rw [← Finset.card_product]
  refine Finset.card_bij' (fun f _ => (fun x => if x ∈ S then f x else false, fun x => if x ∈ S' then f x else false))
    (fun g _ x => if x ∈ S then g.1 x else g.2 x) ?_ ?_ ?_ ?_
  · intro f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product] at hf ⊢
    refine ⟨⟨fun x hx => by simp [hx], fun x hx y hy a b hi hb => ?_⟩,
      ⟨fun x hx => by simp [hx], fun x hx y hy a b hi hb => ?_⟩⟩
    · simp only [hx, hy, if_true] at hb ⊢
      exact hf.2 x (Finset.mem_union_left _ hx) y (Finset.mem_union_left _ hy) a b hi hb
    · simp only [hx, hy, if_true] at hb ⊢
      exact hf.2 x (Finset.mem_union_right _ hx) y (Finset.mem_union_right _ hy) a b hi hb
  · rintro ⟨g, g'⟩ hg
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product] at hg ⊢
    obtain ⟨⟨h0, h1⟩, ⟨h0', h1'⟩⟩ := hg
    have hn : ∀ x ∈ S', x ∉ S := fun x hx hx' => Finset.disjoint_left.1 hd hx' hx
    refine ⟨fun x hx => ?_, fun x hx y hy a b hi hb => ?_⟩
    · rw [Finset.mem_union, not_or] at hx
      simp only [hx.1, if_false]; exact h0' x hx.2
    · rw [Finset.mem_union] at hx hy
      rcases hx with hx | hx <;> rcases hy with hy | hy
      · simp only [hx, hy, if_true] at hb ⊢
        exact h1 x hx y hy a b hi hb
      · simp only [hx, if_true] at hb
        have := h1 x hx x hx a (!a) (h x hx y hy a b hi) hb
        rw [hb] at this; cases a <;> simp at this
      · simp only [hn x hx, if_false, hy, if_true] at hb ⊢
        by_contra hc
        have hc : g y = !b := by cases b <;> cases h2 : g y <;> simp_all
        have := h1 y hy y hy (!b) (!!b) (h y hy x hx (!b) (!a) (I.contra hi)) hc
        rw [hc] at this; cases b <;> simp at this
      · simp only [hn x hx, hn y hy, if_false] at hb ⊢
        exact h1' x hx y hy a b hi hb
  · intro f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
    funext x
    by_cases hx : x ∈ S
    · simp [hx]
    · by_cases hx' : x ∈ S'
      · simp [hx, hx']
      · simp [hx, hx', hf.1 x (by simp [hx, hx'])]
  · rintro ⟨g, g'⟩ hg
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product] at hg
    obtain ⟨⟨h0, -⟩, ⟨h0', -⟩⟩ := hg
    refine Prod.ext (funext fun x => ?_) (funext fun x => ?_)
    · by_cases hx : x ∈ S
      · simp [hx]
      · simp [hx, h0 x hx]
    · by_cases hx' : x ∈ S'
      · have : x ∉ S := fun hx => Finset.disjoint_left.1 hd hx hx'
        simp [this, hx']
      · simp [hx', h0' x hx']

end Product

/-! ### Bits -/

namespace W6

lemma bit_or (s t : W6) (i : ℕ) : (s.or t).bit i = (s.bit i || t.bit i) := by
  unfold bit word or
  split_ifs <;> simp

lemma bit_diff (s t : W6) (i : ℕ) : (s.diff t).bit i = (s.bit i && !t.bit i) := by
  unfold bit word diff
  have key : ∀ (x y : UInt64) (j : ℕ), (x ^^^ (x &&& y)).toNat.testBit j =
      (x.toNat.testBit j && !y.toNat.testBit j) := by
    intro x y j
    rw [UInt64.toNat_xor, UInt64.toNat_and, Nat.testBit_xor, Nat.testBit_and]
    cases x.toNat.testBit j <;> cases y.toNat.testBit j <;> rfl
  split_ifs <;> first | exact key _ _ _ | simp

lemma bit_and (s t : W6) (i : ℕ) : (s.and t).bit i = (s.bit i && t.bit i) := by
  unfold bit word and
  split_ifs <;> simp

lemma bit_ofNat (m i : ℕ) (h : i < 384) : (ofNat m).bit i = m.testBit i := by
  have h64 : i % 64 < 64 := Nat.mod_lt _ (by norm_num)
  have hi := Nat.div_add_mod i 64
  have hq : i / 64 < 6 := by omega
  unfold bit word ofNat
  interval_cases hk : i / 64 <;> simp only [if_true, if_false, one_ne_zero, OfNat.ofNat_ne_zero,
    OfNat.ofNat_ne_one, Nat.reduceEqDiff] <;> rw [W4.testBit_u64 _ _ h64]
  · exact congrArg _ (by omega)
  all_goals rw [Nat.testBit_shiftRight]; exact congrArg _ (by omega)

lemma isZero_iff {s : W6} (h : s.isZero = true) (i : ℕ) : s.bit i = false := by
  simp only [isZero, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  unfold bit word
  split_ifs <;> simp [h1, h2, h3, h4, h5, h6]

end W6

lemma bit_orWord6 (t : Array W6) (m b : ℕ) (w : UInt64) (acc : W6) (i : ℕ) :
    (orWord6 t m b w acc.a acc.b acc.c acc.d acc.e acc.f).bit i = true ↔ acc.bit i = true ∨
      ∃ j < m, (t[b + 256 * j + w.toNat / 2 ^ (8 * j) % 256]!).bit i = true := by
  induction m generalizing b w acc with
  | zero => simp [orWord6]
  | succ m ih =>
    have e0 : (w &&& 255).toNat = w.toNat % 256 := by
      rw [UInt64.toNat_and]
      exact Nat.and_two_pow_sub_one_eq_mod w.toNat 8
    have e1 : (w >>> 8).toNat = w.toNat / 256 := by
      rw [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]; rfl
    have e2 : ∀ j, w.toNat / 256 / 2 ^ (8 * j) = w.toNat / 2 ^ (8 * (j + 1)) := by
      intro j
      rw [Nat.div_div_eq_div_mul, show 8 * (j + 1) = 8 + 8 * j by ring, pow_add]; norm_num
    rw [orWord6]
    have := ih (b + 256) (w >>> 8) (acc.or t[b + (w &&& 255).toNat]!)
    simp only [W6.or] at this
    rw [this, ← W6.or.eq_1, W6.bit_or, Bool.or_eq_true, e0, e1]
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

lemma bit_applyT6 {V : ℕ} (hV : V ≤ 384) (π : ℕ → ℕ) (hπ : ∀ c < V, π c < V) (s : W6) {c : ℕ} (hc : c < V) :
    (applyT6 (permTab6 V π) s).bit c = s.bit (π c) := by
  have hp := hπ c hc
  -- entry of the table
  have ent : ∀ b < 48, ∀ w < 256, ((permTab6 V π)[256 * b + w]!).bit c =
      (decide (π c / 8 = b) && w.testBit (π c % 8)) := by
    intro b hb w hw
    unfold permTab6
    rw [ofFn_get' _ (by omega)]
    simp only []
    rw [W6.bit_ofNat _ _ (by omega), testBit_classMask]
    rw [show (256 * b + w) / 256 = b by omega, show (256 * b + w) % 256 = w by omega]
    simp only [hc, decide_true, Bool.true_and]
    rfl
  -- one word
  have wd : ∀ k < 6, ∀ (w : UInt64), (∃ j < 8,
      ((permTab6 V π)[2048 * k + 256 * j + w.toNat / 2 ^ (8 * j) % 256]!).bit c = true) ↔
      (π c / 64 = k ∧ w.toNat.testBit (π c % 64) = true) := by
    intro k hk w
    have hb : ∀ j < 8, ((permTab6 V π)[2048 * k + 256 * j + w.toNat / 2 ^ (8 * j) % 256]!).bit c =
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
  have w4 := wd 4 (by norm_num) s.e
  have w5 := wd 5 (by norm_num) s.f
  simp only [Nat.mul_zero, Nat.reduceMul] at w0 w1 w2 w3 w4 w5
  have hz : (⟨0, 0, 0, 0, 0, 0⟩ : W6).bit c = false := W6.isZero_iff rfl c
  rw [Bool.eq_iff_iff]
  unfold applyT6 orW
  rw [bit_orWord6, bit_orWord6, bit_orWord6, bit_orWord6, bit_orWord6, bit_orWord6, w0, w1, w2, w3, w4, w5, hz]
  unfold W6.bit W6.word
  have hq : π c / 64 < 6 := by omega
  interval_cases hk : π c / 64 <;> simp

/-! ### The classes -/

variable {n : ℕ} {gens : Gens}

/-- the points in the classes of `s` -/
def DTab.set (T : DTab) (n : ℕ) (s : W6) : Finset (Fin (2^n)) :=
  Finset.univ.filter fun x => s.bit T.cls[x.1]! = true

lemma exists_nat6 (T : DTab) (n : ℕ) (s : W6) : ∃ S : ℕ, (∀ x < 2^n, S.testBit x = s.bit T.cls[x]!) ∧
    toSet n S = T.set n s := by
  refine ⟨classMask (2^n) fun x => s.bit T.cls[x]!, fun x hx => by rw [testBit_classMask]; simp [hx], ?_⟩
  ext x
  simp only [toSet, DTab.set, Finset.mem_filter, Finset.mem_univ, true_and, testBit_classMask, x.2,
    decide_true, Bool.true_and]

structure DTab.Good (T : DTab) (n : ℕ) (gens : Gens) : Prop where
  hV : T.V ≤ 384
  hcls : ∀ x < 2^n, T.cls[x]! < T.V
  hrow : ∀ p < T.V, rowOk6 n (acts n gens) T p = true
  hadj : adjOk T = true

lemma DTab.good {T : DTab} (h : T.ok n gens = true) : T.Good n gens := by
  simp only [DTab.ok, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

lemma N_apply6 (hok : gensOk n gens = true) {T : DTab} (hT : T.Good n gens) {s : SymStep}
    (hs : stepOk n gens s = true) (hp : piOk6 n T s = true) (u : W6) :
    (sys n gens hok).N (T.set n (applyT6 (permTab6 T.V fun c => (stepPi6 n T s)[c]!) u)) =
      (sys n gens hok).N (T.set n u) := by
  obtain ⟨S, hS, hS'⟩ := exists_nat6 T n u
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
  simp only [piOk6, List.all_eq_true, List.mem_range, beq_iff_eq] at hp
  have hπ : ∀ c < T.V, (stepPi6 n T s)[c]! < T.V := by
    intro c hc
    unfold stepPi6
    rw [ofFn_get' _ hc]
    have hr := hT.hrow c hc
    simp only [rowOk6, Bool.and_eq_true, decide_eq_true_eq] at hr
    exact hT.hcls _ (stepPt_lt hok hs hr.1.1)
  ext x
  simp only [DTab.set, toSet, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [bit_applyT6 hT.hV _ hπ _ (hT.hcls x x.2), hp x x.2, ← hS _ (stepPt_lt hok hs x.2)]
  have : S1.testBit x = S.testBit (stepPt n s x) := by
    cases s with
    | none => exact testBit_negM x.2
    | some w => exact testBit_wM (symOk_spec hs).1 x.2
  rw [this]

lemma N_walk6 (hok : gensOk n gens = true) {T : DTab} (hT : T.Good n gens) (u : W6) : ∀ (sy : List SymStep),
    (∀ s ∈ sy, stepOk n gens s = true ∧ piOk6 n T s = true) → ∀ c b,
    (sys n gens hok).N (T.set n c) = (sys n gens hok).N (T.set n u) →
    (sys n gens hok).N (T.set n b) = (sys n gens hok).N (T.set n u) →
    (sys n gens hok).N (T.set n (walk6 (sy.map fun s => permTab6 T.V fun c => (stepPi6 n T s)[c]!) c b)) =
      (sys n gens hok).N (T.set n u) := by
  intro sy
  induction sy with
  | nil => intro _ c b _ hb; exact hb
  | cons s sy ih =>
    intro h c b hc hb
    have hs := h s (by simp)
    have hb' := (N_apply6 hok hT hs.1 hs.2 b).trans hb
    simp only [List.map_cons, walk6]
    refine ih (fun w hw => h w (by simp [hw])) _ _ hc ?_
    split_ifs
    · exact hb'
    · exact hb

lemma set_diff6 (hok : gensOk n gens = true) {T : DTab} (s r : W6) (R : ℕ) (x : Fin (2^n)) (a : Bool)
    (h1 : ∀ y : Fin (2^n), R.testBit y.1 = true ↔ ∃ b, (sys n gens hok).imp (x, a) (y, b))
    (h2 : ∀ y < 2^n, R.testBit y = r.bit T.cls[y]!) :
    T.set n (s.diff r) = T.set n s \ (sys n gens hok).R x a := by
  classical
  ext y
  simp only [DTab.set, ImpSys.R, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
    W6.bit_diff, Bool.and_eq_true, Bool.not_eq_true', ← h1, h2 y y.2, Bool.not_eq_true]


/-! ### Components -/

/-- every neighbour in `s` of a class of `c` outside `f` is in `c` -/
structure CInv (T : DTab) (s c f : W6) : Prop where
  sub : ∀ i, c.bit i = true → s.bit i = true
  nb : ∀ i < T.V, c.bit i = true → f.bit i = true ∨ ∀ j < T.V, T.adj[i]!.bit j = true → s.bit j = true → c.bit j = true

lemma comp_sound {T : DTab} (hT : adjOk T = true) (s : W6) (k : ℕ) : ∀ (c f : W6), CInv T s c f → ∀ {c' : W6},
    comp T s k c.a c.b c.c c.d c.e c.f f.a f.b f.c f.d f.e f.f = some c' →
    ∃ f', CInv T s c' f' ∧ (f'.isZero = true ∨ (s.diff c').isZero = true) := by
  simp only [adjOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true'] at hT
  obtain ⟨hsz, hT⟩ := hT
  induction k with
  | zero => intro c f _ c' h; simp [comp] at h
  | succ k ih =>
    intro c f hI c' h
    rw [comp] at h
    simp only at h
    split_ifs at h with h0
    · simp only [Option.some.injEq] at h
      subst h
      exact ⟨f, hI, by simpa using h0⟩
    · refine ih _ _ ⟨fun i hi => ?_, fun i hi hc => ?_⟩ h
      · rw [W6.bit_or, Bool.or_eq_true, W6.bit_diff, W6.bit_and] at hi
        rcases hi with hi | hi
        · exact hI.sub i hi
        · simp only [Bool.and_eq_true] at hi; exact hi.1.2
      · rw [W6.bit_or, Bool.or_eq_true] at hc
        rw [W6.bit_or, Bool.or_eq_true]
        rcases hc with hc | hc
        · rcases hI.nb i hi hc with h1 | h1
          · by_cases ho : (T.one[f.top]!).bit i = true
            · right
              have hp : f.top < T.V := by
                by_contra hp
                rw [getElem!_neg _ _ (by omega)] at ho
                rw [W6.isZero_iff (s := default) rfl] at ho; simp at ho
              have hpi : f.top = i := by
                rcases (hT _ hp i hi).2 with h2 | h2
                · rw [h2] at ho; simp at ho
                · exact h2
              intro j hj ha hs
              rw [W6.bit_or, W6.bit_diff, W6.bit_and, hpi, ha, hs]
              cases c.bit j <;> simp
            · left; left
              rw [W6.bit_diff, h1]; simpa using ho
          · right
            intro j hj ha hs
            rw [W6.bit_or, h1 j hj ha hs]; rfl
        · left; right; exact hc

/-- the memo is correct modulo `2 ^ 30` -/
def InvD (hok : gensOk n gens = true) (T : DTab) (m : MemoV) : Prop :=
  ∀ (s : W6) v, m[s]? = some v → v ≡ (sys n gens hok).N (T.set n s) [MOD modV]

lemma split_sound (hok : gensOk n gens = true) {T : DTab} (hT : T.Good n gens) {s c f : W6} (hI : CInv T s c f)
    (h0 : f.isZero = true) : (sys n gens hok).N (T.set n s) =
      (sys n gens hok).N (T.set n c) * (sys n gens hok).N (T.set n (s.diff c)) := by
  classical
  have hu : T.set n s = T.set n c ∪ T.set n (s.diff c) := by
    ext x
    simp only [DTab.set, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, W6.bit_diff]
    have := hI.sub T.cls[x.1]!
    cases h1 : c.bit T.cls[x.1]! <;> cases h2 : s.bit T.cls[x.1]! <;> simp_all
  rw [hu]
  refine ImpSys.N_mul ?_ ?_
  · rw [Finset.disjoint_left]
    intro x h1 h2
    simp only [DTab.set, Finset.mem_filter, Finset.mem_univ, true_and, W6.bit_diff, Bool.and_eq_true,
      Bool.not_eq_true'] at h1 h2
    rw [h1] at h2; simp at h2
  · intro x hx y hy a b hi
    simp only [DTab.set, Finset.mem_filter, Finset.mem_univ, true_and, W6.bit_diff, Bool.and_eq_true,
      Bool.not_eq_true'] at hx hy
    have hpV := hT.hcls x x.2
    have hqV := hT.hcls y y.2
    have hcl : ∀ j < T.V, T.adj[T.cls[x.1]!]!.bit j = true → s.bit j = true → c.bit j = true := by
      rcases hI.nb _ hpV hx with h1 | h1
      · rw [W6.isZero_iff h0] at h1; simp at h1
      · exact h1
    have hA := hT.hadj
    simp only [adjOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true,
      Bool.not_eq_true'] at hA
    have hA := (hA.2 _ hpV _ hqV).1
    have hr := hT.hrow _ hpV
    unfold rowOk6 at hr
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hr
    obtain ⟨⟨hz, hcz⟩, hr⟩ := hr
    split at hr
    · simp at hr
    next r hr' =>
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hr
    obtain ⟨-, hbits⟩ := hr
    obtain ⟨s1, s0, -, -⟩ := mkRow_spec hok hz hr'
    set z : Fin (2^n) := ⟨T.rep[T.cls[x.1]!]!, hz⟩ with hzdef
    have hzz1 := (s1 z).2 ⟨true, (sys n gens hok).refl _⟩
    have hzz0 := (s0 z).2 ⟨false, (sys n gens hok).refl _⟩
    rw [(hbits z.1 z.2).1, show T.cls[z.1]! = T.cls[x.1]! from hcz, ← (hbits x x.2).1, s1] at hzz1
    rw [(hbits z.1 z.2).2, show T.cls[z.1]! = T.cls[x.1]! from hcz, ← (hbits x x.2).2, s0] at hzz0
    obtain ⟨b1, hb1⟩ := hzz1
    obtain ⟨b0, hb0⟩ := hzz0
    -- a value at the representative forces `y` only if `y` is a neighbour
    have key : ∀ d, ¬ (sys n gens hok).imp (z, d) (x, a) := by
      intro d hd
      have h1 := (sys n gens hok).trans hd hi
      have h2 : (T.r1[T.cls[x.1]!]!.bit T.cls[y.1]! || T.r0[T.cls[x.1]!]!.bit T.cls[y.1]!) = true := by
        cases d
        · rw [← (hbits y y.2).2, (s0 y).2 ⟨b, h1⟩]; simp
        · rw [← (hbits y y.2).1, (s1 y).2 ⟨b, h1⟩]; simp
      rcases hA with h3 | h3
      · rw [h2] at h3; simp at h3
      · have := hcl _ hqV h3 hy.1
        rw [this] at hy; simp at hy
    have e1 : b1 = !a := by by_contra hc; exact key true (by rwa [show b1 = a by cases a <;> cases b1 <;> simp_all] at hb1)
    have e0 : b0 = !a := by by_contra hc; exact key false (by rwa [show b0 = a by cases a <;> cases b0 <;> simp_all] at hb0)
    subst e1 e0
    have := (sys n gens hok).contra hb1
    rw [Bool.not_not] at this
    exact (sys n gens hok).trans this hb0

lemma N_normS (hok : gensOk n gens = true) {T : DTab} {ts : List (Array W6)}
    (hts : ∀ s, (sys n gens hok).N (T.set n (walk6 ts s s)) = (sys n gens hok).N (T.set n s)) (s : W6) :
    (sys n gens hok).N (T.set n (normS ts s)) = (sys n gens hok).N (T.set n s) := by
  unfold normS
  generalize s.size = z
  by_cases hc : z < 64
  · rw [if_pos hc]
  · rw [if_neg hc]; exact hts s

lemma cntD_sound (hok : gensOk n gens = true) {T : DTab} (hT : T.Good n gens) {nf : W6 → W6}
    (hts : ∀ s, (sys n gens hok).N (T.set n (nf s)) = (sys n gens hok).N (T.set n s))
    (k : ℕ) (b : Bool) (s0 : W6) (m : MemoV) (hm : InvD hok T m) {v m'}
    (h : cntD nf T k b s0 m = some (v, m')) :
    v ≡ (sys n gens hok).N (T.set n s0) [MOD modV] ∧ InvD hok T m' := by
  classical
  induction k generalizing b s0 m v m' with
  | zero => simp [cntD] at h
  | succ k ih =>
    cases b
    · unfold cntD at h
      split_ifs at h with h0
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨?_, hm⟩
        have : T.set n s0 = ∅ := by
          ext x; simp [DTab.set, W6.isZero_iff h0]
        rw [this, ImpSys.N_empty]
      · simp only at h
        split at h
        · simp at h
        · next c hc =>
          obtain ⟨f', hI, hor⟩ := comp_sound hT.hadj s0 400 _ _ ⟨fun i hi => by
            rw [W6.bit_and, Bool.and_eq_true] at hi; exact hi.2, fun i _ hi => Or.inl hi⟩ hc
          split at h
          · simp at h
          · next v1 m1 h1 =>
            have e1 := ih _ _ _ hm h1
            split_ifs at h with hz
            · simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              refine ⟨?_, e1.2⟩
              by_cases hr : (s0.diff c).isZero = true
              · have : T.set n s0 = T.set n c := by
                  ext x
                  simp only [DTab.set, Finset.mem_filter, Finset.mem_univ, true_and]
                  have h2 := W6.isZero_iff hr T.cls[x.1]!
                  have h3 := hI.sub T.cls[x.1]!
                  rw [W6.bit_diff] at h2
                  cases h4 : c.bit T.cls[x.1]! <;> cases h5 : s0.bit T.cls[x.1]! <;> simp_all
                rw [this]; exact e1.1
              · have hv : v1 = 0 := by simpa [hr] using hz
                rw [split_sound hok hT hI (hor.resolve_right hr)]
                have h2 := e1.1
                rw [hv] at h2 ⊢
                simpa using h2.mul_right ((sys n gens hok).N (T.set n (s0.diff c)))
            · split at h
              · simp at h
              · next v2 m2 h2 =>
                simp only [Option.some.injEq, Prod.mk.injEq] at h
                obtain ⟨rfl, rfl⟩ := h
                have e2 := ih _ _ _ e1.2 h2
                refine ⟨?_, e2.2⟩
                have hr : ¬ (s0.diff c).isZero = true := by
                  intro hr; simp [hr] at hz
                rw [split_sound hok hT hI (hor.resolve_right hr)]
                exact (Nat.mod_modEq _ _).trans (e1.1.mul e2.1)
    · unfold cntD at h
      simp only at h
      rw [← hts s0]
      generalize nf s0 = S at h ⊢
      split at h
      · next v0 hv =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨hm S _ hv, hm⟩
      · generalize pick T S 400 S.a S.b S.c S.d S.e S.f 0 S.top = p at h
        by_cases hp : (S.bit p && decide (p < T.V)) = true
        swap
        · rw [if_neg hp] at h; simp at h
        rw [if_pos hp] at h
        rw [Bool.and_eq_true, decide_eq_true_eq] at hp
        obtain ⟨hp, hpV⟩ := hp
        have hr := hT.hrow p hpV
        unfold rowOk6 at hr
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hr
        obtain ⟨⟨hx, hcl⟩, hr⟩ := hr
        split at hr
        · simp at hr
        next r hr' =>
        simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hr
        obtain ⟨⟨hb1, hb0⟩, hbits⟩ := hr
        obtain ⟨s1, s0', b1, b0⟩ := mkRow_spec hok hx hr'
        have hmem : (⟨T.rep[p]!, hx⟩ : Fin (2^n)) ∈ T.set n S := by simp [DTab.set, hcl, hp]
        have hbr := ImpSys.card_branch (I := sys n gens hok) hmem
        rw [← hb1, ← hb0] at h
        have d1 := set_diff6 hok S T.r1[p]! r.r1 ⟨T.rep[p]!, hx⟩ true s1 fun y hy => (hbits y hy).1
        have d0 := set_diff6 hok S T.r0[p]! r.r0 ⟨T.rep[p]!, hx⟩ false s0' fun y hy => (hbits y hy).2
        split at h
        · simp at h
        · next v1 m1 h1 =>
          split at h
          · simp at h
          · next v0 m0 h2 =>
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            have e1 : v1 ≡ (if (sys n gens hok).imp (⟨T.rep[p]!, hx⟩, true) (⟨T.rep[p]!, hx⟩, false) then 0
                else (sys n gens hok).N (T.set n S \ (sys n gens hok).R ⟨T.rep[p]!, hx⟩ true)) [MOD modV] ∧ InvD hok T m1 := by
              by_cases hb : r.bad1 = true
              · rw [if_pos hb] at h1
                simp only [Option.some.injEq, Prod.mk.injEq] at h1
                rw [if_pos (b1.1 hb)]
                exact ⟨by rw [← h1.1], h1.2 ▸ hm⟩
              · rw [if_neg hb] at h1
                rw [if_neg (fun h => hb (b1.2 h)), ← d1]
                exact ih _ _ _ hm h1
            have e0 : v0 ≡ (if (sys n gens hok).imp (⟨T.rep[p]!, hx⟩, false) (⟨T.rep[p]!, hx⟩, true) then 0
                else (sys n gens hok).N (T.set n S \ (sys n gens hok).R ⟨T.rep[p]!, hx⟩ false)) [MOD modV] ∧ InvD hok T m0 := by
              by_cases hb : r.bad0 = true
              · rw [if_pos hb] at h2
                simp only [Option.some.injEq, Prod.mk.injEq] at h2
                rw [if_pos (b0.1 hb)]
                exact ⟨by rw [← h2.1], h2.2 ▸ e1.2⟩
              · rw [if_neg hb] at h2
                rw [if_neg (fun h => hb (b0.2 h)), ← d0]
                exact ih _ _ _ e1.2 h2
            have hv : (v1 + v0) % modV ≡ (sys n gens hok).N (T.set n S) [MOD modV] := by
              rw [hbr]; exact (Nat.mod_modEq _ _).trans (e1.1.add e0.1)
            refine ⟨hv, fun S' v' h' => ?_⟩
            rw [Std.HashMap.getElem?_insert] at h'
            split_ifs at h' with hS
            · simp only [beq_iff_eq] at hS
              subst hS
              simp only [Option.some.injEq] at h'
              rw [← h']; exact hv
            · exact e0.2 S' v' h'

/-- **Certified fixed-point count modulo `2 ^ 30`.** -/
theorem card_fixed_split {sy : List SymStep} {v : ℕ} (h : countD n gens sy = some v) :
    Nat.card {f : D n // ∀ g ∈ gens, gEl n g • f = f} ≡ v [MOD modV] := by
  unfold countD at h
  simp only at h
  generalize mkDTab n gens = T at h
  split_ifs at h with h1
  simp only [Bool.and_eq_true, List.all_eq_true] at h1
  obtain ⟨⟨hok, hT⟩, hsy⟩ := h1
  have hT := DTab.good hT
  rw [Option.map_eq_some_iff] at h
  obtain ⟨⟨v', m'⟩, h, rfl⟩ := h
  have := (cntD_sound hok hT (N_normS hok fun s => N_walk6 hok hT s sy hsy s s rfl rfl) _ _ _ _
    (fun S v h => by simp at h) h).1
  simp only at this ⊢
  rw [← N_univ hok]
  refine Nat.ModEq.trans ?_ this.symm
  have e : T.set n (W6.ofNat (classMask T.V fun _ => true)) = Finset.univ := by
    ext x
    have hc := hT.hcls x x.2
    have hV := hT.hV
    simp only [DTab.set, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [W6.bit_ofNat _ _ (by omega), testBit_classMask]
    simp [hc]
  rw [e]

end Dedekind
