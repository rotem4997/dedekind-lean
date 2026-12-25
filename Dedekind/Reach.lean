import Dedekind.Mask
import Mathlib.Logic.Relation

/-!
# Closure of a literal under monotonicity and (possibly dualising) symmetries

A *generator* is a word of coordinate transpositions together with a bit `d`; `d = true` means that
the permutation is followed by the duality `f ↦ ¬ f (¬ ·)`.
-/

namespace Dedekind

/-- the point map of a word of transpositions (first letter acts first) -/
def wP (w : List (ℕ × ℕ)) (x : ℕ) : ℕ := w.foldl (fun x t => swapP t.1 t.2 x) x
/-- its inverse -/
def wPi (w : List (ℕ × ℕ)) (x : ℕ) : ℕ := w.foldr (fun t x => swapP t.1 t.2 x) x
/-- complement of a point, if `d` -/
def negP (n : ℕ) (d : Bool) (x : ℕ) : ℕ := if d then x ^^^ (2^n - 1) else x

def Act.ok (n : ℕ) : Act → Bool
  | .up b => decide (b < n)
  | .gen w _ => w.all fun t => decide (t.1 < n) && decide (t.2 < n)

/-- one implication step between literals -/
def Act.rel (n : ℕ) : Act → ℕ × Bool → ℕ × Bool → Prop
  | .up b, l, m => l.2 = m.2 ∧ m.1 = l.1 ^^^ 2^b ∧ m.1.testBit b = m.2
  | .gen w d, l, m => m = (negP n d (wP w l.1), l.2 ^^ d)

def LSet.mem (s : LSet) (l : ℕ × Bool) : Bool := if l.2 then s.T.testBit l.1 else s.F.testBit l.1

lemma wP_wPi (w : List (ℕ × ℕ)) (x : ℕ) : wP w (wPi w x) = x := by
  induction w generalizing x with
  | nil => rfl
  | cons t w ih =>
    simp only [wP, wPi, List.foldr_cons, List.foldl_cons] at ih ⊢
    rw [swapP_swapP]; exact ih x

lemma wPi_wP (w : List (ℕ × ℕ)) (x : ℕ) : wPi w (wP w x) = x := by
  induction w generalizing x with
  | nil => rfl
  | cons t w ih =>
    simp only [wP, wPi, List.foldr_cons, List.foldl_cons] at ih ⊢
    rw [ih, swapP_swapP]

lemma wP_reverse (w : List (ℕ × ℕ)) (x : ℕ) : wP w.reverse x = wPi w x := by
  simp [wP, wPi, List.foldl_reverse]

abbrev WOk (n : ℕ) (w : List (ℕ × ℕ)) : Prop := ∀ t ∈ w, t.1 < n ∧ t.2 < n

lemma wPi_lt {n : ℕ} {w : List (ℕ × ℕ)} (hw : WOk n w) {x : ℕ} (hx : x < 2^n) : wPi w x < 2^n := by
  induction w with
  | nil => exact hx
  | cons t w ih =>
    simp only [wPi, List.foldr_cons]
    exact swapP_lt (hw t (by simp)).1 (hw t (by simp)).2 (ih fun s hs => hw s (by simp [hs]))

lemma wP_lt {n : ℕ} {w : List (ℕ × ℕ)} (hw : WOk n w) {x : ℕ} (hx : x < 2^n) : wP w x < 2^n := by
  have := wPi_lt (w := w.reverse) (fun t ht => hw t (by simpa using ht)) hx
  rwa [← wP_reverse, List.reverse_reverse] at this

lemma testBit_wM {n : ℕ} {w : List (ℕ × ℕ)} (hw : WOk n w) {A x : ℕ} (hx : x < 2^n) :
    (wM n w A).testBit x = A.testBit (wPi w x) := by
  induction w generalizing A with
  | nil => rfl
  | cons t w ih =>
    have hw' : WOk n w := fun s hs => hw s (by simp [hs])
    simp only [wM, wPi, List.foldr_cons, List.foldl_cons] at ih ⊢
    rw [ih hw']
    exact testBit_swapM (hw t (by simp)).1 (hw t (by simp)).2 (wPi_lt hw' hx)

lemma negP_lt {n d x} (hx : x < 2^n) : negP n d x < 2^n := by
  unfold negP
  split_ifs
  · exact Nat.xor_lt_two_pow hx (by have := Nat.two_pow_pos n; omega)
  · exact hx

lemma negP_negP (n d x) : negP n d (negP n d x) = x := by
  unfold negP; split_ifs <;> simp [Nat.xor_assoc]

lemma Act.ok_gen {n w d} : (Act.gen w d).ok n = true ↔ WOk n w := by
  simp [Act.ok, WOk]

lemma Act.app_spec {n : ℕ} {a : Act} (ha : a.ok n = true) (s : LSet) {y : ℕ} (hy : y < 2^n) (b : Bool) :
    (a.app n s).mem (y, b) = true ↔
      s.mem (y, b) = true ∨ ∃ x < 2^n, ∃ c, s.mem (x, c) = true ∧ a.rel n (x, c) (y, b) := by
  cases a with
  | up i =>
    have hi : i < n := by simpa [Act.ok] using ha
    have hxi := xor_two_pow_lt hi hy
    have e : y ^^^ 2^i ^^^ 2^i = y := by rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    constructor
    · intro h
      cases b
      · simp only [Act.app, LSet.mem, Bool.false_eq_true, if_false, testBit_dnM hi hy, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h ⊢
        rcases h with h | ⟨h1, h2⟩
        · exact Or.inl h
        · exact Or.inr ⟨_, hxi, false, by simpa using h2, rfl, e.symm, h1⟩
      · simp only [Act.app, LSet.mem, if_true, testBit_upM hi hy, Bool.or_eq_true, Bool.and_eq_true] at h ⊢
        rcases h with h | ⟨h1, h2⟩
        · exact Or.inl h
        · exact Or.inr ⟨_, hxi, true, by simpa using h2, rfl, e.symm, h1⟩
    · rintro (h | ⟨x, hx, c, h, h1, h2, h3⟩)
      · cases b <;> simp_all [Act.app, LSet.mem, testBit_dnM hi hy, testBit_upM hi hy]
      · simp only at h1 h2 h3
        subst h1
        have hxy : x = y ^^^ 2^i := by rw [h2, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
        clear h2
        subst hxy
        cases c <;> simp_all [Act.app, LSet.mem, testBit_dnM hi hy, testBit_upM hi hy]
  | gen w d =>
    have hw := Act.ok_gen.1 ha
    have key : (∃ x < 2^n, ∃ c, s.mem (x, c) = true ∧ (Act.gen w d).rel n (x, c) (y, b)) ↔
        s.mem (wPi w (negP n d y), b ^^ d) = true := by
      constructor
      · rintro ⟨x, hx, c, h, h1⟩
        simp only [Act.rel, Prod.mk.injEq] at h1
        obtain ⟨rfl, rfl⟩ := h1
        rw [negP_negP, wPi_wP]; simpa using h
      · intro h
        exact ⟨_, wPi_lt hw (negP_lt hy), _, h, by simp [Act.rel, wP_wPi, negP_negP]⟩
    rw [key]
    have h1 := negP_lt (d := true) hy
    simp only [negP, if_true] at h1
    cases d <;> cases b <;>
      simp [Act.app, LSet.mem, negP, testBit_wM hw hy, testBit_negM hy, testBit_wM hw h1]

lemma Act.rel_lt {n : ℕ} {a : Act} (ha : a.ok n = true) {l m} (h : a.rel n l m) (hl : l.1 < 2^n) : m.1 < 2^n := by
  cases a with
  | up i => rw [h.2.1]; exact xor_two_pow_lt (by simpa [Act.ok] using ha) hl
  | gen w d =>
    simp only [Act.rel] at h
    rw [h]; exact negP_lt (wP_lt (Act.ok_gen.1 ha) hl)

lemma acts_ok {n gens} (h : gensOk n gens = true) : ∀ a ∈ acts n gens, a.ok n = true := by
  intro a ha
  simp only [acts, List.mem_append, List.mem_map, List.mem_range] at ha
  simp only [gensOk, List.all_eq_true] at h
  rcases ha with (⟨b, hb, rfl⟩ | ⟨g, hg, rfl⟩) | ⟨g, hg, rfl⟩
  · simpa [Act.ok] using hb
  · simpa [Act.ok] using h g hg
  · simpa [Act.ok] using h g hg

lemma swapP_neg {n i j : ℕ} (hi : i < n) (hj : j < n) (d x) : swapP i j (negP n d x) = negP n d (swapP i j x) := by
  cases d
  · rfl
  · apply Nat.eq_of_testBit_eq
    intro k
    simp only [negP, if_true, testBit_swapP, Nat.testBit_xor, Nat.testBit_two_pow_sub_one]
    split_ifs with h2 h3
    · subst h2; simp [hi, hj]
    · subst h3; simp [hi, hj]
    · rfl

lemma wP_neg {n : ℕ} {w : List (ℕ × ℕ)} (hw : WOk n w) (d x) : wP w (negP n d x) = negP n d (wP w x) := by
  induction w generalizing x with
  | nil => rfl
  | cons t w ih =>
    simp only [wP, List.foldl_cons] at ih ⊢
    rw [swapP_neg (hw t (by simp)).1 (hw t (by simp)).2]
    exact ih (fun s hs => hw s (by simp [hs])) _

lemma WOk.reverse {n : ℕ} {w : List (ℕ × ℕ)} (hw : WOk n w) : WOk n w.reverse :=
  fun t ht => hw t (by simpa using ht)

/-- step relation on literals of the cube -/
def Step (n : ℕ) (gens : Gens) (l m : Fin (2^n) × Bool) : Prop :=
  ∃ a ∈ acts n gens, a.rel n (l.1.1, l.2) (m.1.1, m.2)

lemma Step.contra {n : ℕ} {gens : Gens} (hok : gensOk n gens = true) {l m : Fin (2^n) × Bool} (h : Step n gens l m) :
    Step n gens (m.1, !m.2) (l.1, !l.2) := by
  obtain ⟨a, ha, h⟩ := h
  obtain ⟨⟨x, hx⟩, p⟩ := l
  obtain ⟨⟨y, hy⟩, q⟩ := m
  have hok' := acts_ok hok a ha
  have hg : ∀ (w : List (ℕ × ℕ)) (d : Bool), WOk n w → (y, q) = (negP n d (wP w x), p ^^ d) →
      (Act.gen w.reverse d).rel n (y, !q) (x, !p) := by
    rintro w d hw h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [Act.rel, Prod.mk.injEq]
    constructor
    · rw [wP_neg hw.reverse, negP_negP, wP_reverse, wPi_wP]
    · cases p <;> cases d <;> rfl
  have ha0 := ha
  simp only [acts, List.mem_append, List.mem_map, List.mem_range] at ha
  rcases ha with (⟨b, hb, rfl⟩ | ⟨g, hg1, rfl⟩) | ⟨g, hg1, rfl⟩
  · refine ⟨_, ha0, ?_⟩
    simp only [Act.rel] at h ⊢
    obtain ⟨h1, h2, h3⟩ := h
    refine ⟨by rw [h1], by rw [h2, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero], ?_⟩
    have : x = y ^^^ 2^b := by rw [h2, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    rw [this, Nat.testBit_xor, Nat.testBit_two_pow_self, h3, h1]; simp
  · exact ⟨_, by simp only [acts, List.mem_append, List.mem_map]; exact Or.inr ⟨g, hg1, rfl⟩, hg _ _ (Act.ok_gen.1 hok') h⟩
  · refine ⟨Act.gen g.1 g.2, by simp only [acts, List.mem_append, List.mem_map]; exact Or.inl (Or.inr ⟨g, hg1, rfl⟩), ?_⟩
    have := hg _ _ (Act.ok_gen.1 hok') h
    rwa [List.reverse_reverse] at this

/-- the implication system generated by monotonicity and the generators -/
def sys (n : ℕ) (gens : Gens) (hok : gensOk n gens = true) : ImpSys (Fin (2^n)) where
  imp := Relation.ReflTransGen (Step n gens)
  refl _ := .refl
  trans := .trans
  contra := by
    intro x a y b h
    have : ∀ l m, Relation.ReflTransGen (Step n gens) l m →
        Relation.ReflTransGen (Step n gens) (m.1, !m.2) (l.1, !l.2) := by
      intro l m h
      induction h with
      | refl => exact .refl
      | tail _ h2 ih => exact .head (Step.contra hok h2) ih
    exact this _ _ h

lemma sweep_mono {n : ℕ} {as : List Act} (h : ∀ a ∈ as, a.ok n = true) (s : LSet) {y : ℕ} (hy : y < 2^n) (b : Bool)
    (hm : s.mem (y, b) = true) : (sweep n as s).mem (y, b) = true := by
  induction as generalizing s with
  | nil => exact hm
  | cons a as ih =>
    exact ih (fun a' h' => h a' (by simp [h'])) _ ((Act.app_spec (h a (by simp)) s hy b).2 (Or.inl hm))

/-- every literal in `s` is reachable from `l` -/
def Sound (n : ℕ) (gens : Gens) (l : Fin (2^n) × Bool) (s : LSet) : Prop :=
  ∀ y (hy : y < 2^n) b, s.mem (y, b) = true → Relation.ReflTransGen (Step n gens) l (⟨y, hy⟩, b)

lemma sound_sweep {n : ℕ} {gens : Gens} (hok : gensOk n gens = true) {l} (as : List Act)
    (has : ∀ a ∈ as, a ∈ acts n gens) (s : LSet) (h : Sound n gens l s) : Sound n gens l (sweep n as s) := by
  induction as generalizing s with
  | nil => exact h
  | cons a as ih =>
    apply ih (fun a' h' => has a' (by simp [h']))
    intro y hy b hm
    rcases (Act.app_spec (acts_ok hok a (has a (by simp))) s hy b).1 hm with h1 | ⟨x, hx, c, h1, h2⟩
    · exact h y hy b h1
    · exact .tail (h x hx c h1) ⟨a, has a (by simp), h2⟩

lemma sound_sat {n : ℕ} {gens : Gens} (hok : gensOk n gens = true) {l} (k : ℕ) (s : LSet) (h : Sound n gens l s) :
    Sound n gens l (sat n (acts n gens) k s) := by
  induction k generalizing s with
  | zero => exact h
  | succ k ih =>
    unfold sat
    simp only
    split_ifs
    · exact h
    · exact ih _ (sound_sweep hok _ (fun _ h => h) s h)

lemma sat_mono {n : ℕ} {as : List Act} (hok : ∀ a ∈ as, a.ok n = true) (k : ℕ) (s : LSet) {y : ℕ} (hy : y < 2^n)
    (b : Bool) (h : s.mem (y, b) = true) : (sat n as k s).mem (y, b) = true := by
  induction k generalizing s with
  | zero => exact h
  | succ k ih =>
    unfold sat
    simp only
    split_ifs
    · exact h
    · exact ih _ (sweep_mono hok s hy b h)

lemma lit_mem (l m : ℕ × Bool) : (lit l).mem m = true ↔ m = l := by
  obtain ⟨x, a⟩ := l
  obtain ⟨y, b⟩ := m
  cases a <;> cases b <;> simp [lit, LSet.mem, Nat.testBit_two_pow, eq_comm]

theorem reach_iff {n : ℕ} {gens : Gens} (hok : gensOk n gens = true) {k : ℕ} {l : Fin (2^n) × Bool} {s : LSet}
    (hs : s = sat n (acts n gens) k (lit (l.1.1, l.2))) (hc : closed n (acts n gens) s = true)
    (y : ℕ) (hy : y < 2^n) (b : Bool) :
    s.mem (y, b) = true ↔ (sys n gens hok).imp l (⟨y, hy⟩, b) := by
  constructor
  · intro h
    refine (?_ : Sound n gens l s) y hy b h
    rw [hs]
    apply sound_sat hok
    intro y hy b h
    rw [lit_mem] at h
    have : ((⟨y, hy⟩, b) : Fin (2^n) × Bool) = l := by
      rw [Prod.mk.injEq] at h
      exact Prod.ext (Fin.ext h.1) h.2
    rw [this]
  · intro h
    have : ∀ m, Relation.ReflTransGen (Step n gens) l m → s.mem (m.1.1, m.2) = true := by
      intro m h
      induction h with
      | refl => rw [hs]; exact sat_mono (acts_ok hok) k _ l.1.2 _ ((lit_mem _ _).2 rfl)
      | @tail m m' _ h2 ih =>
        obtain ⟨a, ha, h2⟩ := h2
        simp only [closed, List.all_eq_true, decide_eq_true_eq] at hc
        rw [← hc a ha]
        exact (Act.app_spec (acts_ok hok a ha) s m'.1.2 _).2 (Or.inr ⟨_, m.1.2, _, ih, h2⟩)
    exact this _ h

end Dedekind
