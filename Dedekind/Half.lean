import Dedekind.Split
import Dedekind.Regen
import DedekindHalf

/-!
# Fixed points of a subgroup from those of a larger group, and a count with prescribed values
-/

namespace Dedekind

section
variable {α : Type*} [Fintype α] [DecidableEq α] {I : ImpSys α}

open Classical in
/-- `card_half` for the functions with a property that only depends on the undecided values -/
lemma ImpSys.card_half_and {S : Finset α} {x : α} (hx : x ∈ S) (a : Bool) {P : (α → Bool) → Prop}
    (hP : ∀ f g, (∀ y ∈ S \ I.R x a, f y = g y) → (P f ↔ P g)) (hbad : ¬ I.imp (x, a) (x, !a)) :
    (Finset.univ.filter fun f => (I.Sol S f ∧ f x = a) ∧ P f).card =
      (Finset.univ.filter fun f => I.Sol (S \ I.R x a) f ∧ P f).card := by
  · refine Finset.card_bij' (fun f _ y => if y ∈ I.R x a then false else f y)
      (fun g _ y => if y ∈ S ∧ y ∈ I.R x a then decide (I.imp (x, a) (y, true)) else g y) ?_ ?_ ?_ ?_
    · intro f hf
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
      obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := hf
      refine ⟨⟨fun y hy => ?_, fun y hy z hz b c hi hb => ?_⟩, (hP _ _ fun y hy => ?_).1 h3⟩
      rotate_right
      · simp [(Finset.mem_sdiff.1 hy).2]
      · by_cases hR : y ∈ I.R x a
        · simp [hR]
        · simp only [hR, if_false]
          exact h0 y fun hS => hy (Finset.mem_sdiff.2 ⟨hS, hR⟩)
      · rw [Finset.mem_sdiff] at hy hz
        simp only [hy.2, hz.2, if_false] at hb ⊢
        exact h1 y hy.1 z hz.1 b c hi hb
    · intro g hg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
      obtain ⟨⟨h0, h1⟩, h3⟩ := hg
      have key : ∀ y ∈ S, ∀ b, I.imp (x, a) (y, b) →
          (if y ∈ S ∧ y ∈ I.R x a then decide (I.imp (x, a) (y, true)) else g y) = b := by
        intro y hy b hb
        have hR : y ∈ I.R x a := by simp only [ImpSys.R, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨b, hb⟩
        simp only [hy, hR, and_self, if_true]
        cases b
        · simp only [decide_eq_false_iff_not]
          exact fun h => I.not_both hbad h hb
        · simpa using hb
      refine ⟨⟨⟨fun y hy => ?_, fun y hy z hz b c hi hb => ?_⟩, key x hx a (I.refl _)⟩, (hP _ _ fun y hy => ?_).1 h3⟩
      rotate_right
      · simp [(Finset.mem_sdiff.1 hy).2]
      · simp only [hy, false_and, if_false]
        exact h0 y fun h => hy (Finset.mem_sdiff.1 h).1
      · by_cases hyR : y ∈ I.R x a
        · obtain ⟨b', hb'⟩ : ∃ b, I.imp (x, a) (y, b) := by simpa [ImpSys.R] using hyR
          have : b = b' := by rw [← hb]; exact key y hy b' hb'
          subst this
          exact key z hz c (I.trans hb' hi)
        · by_cases hzR : z ∈ I.R x a
          · obtain ⟨c', hc'⟩ : ∃ b, I.imp (x, a) (z, b) := by simpa [ImpSys.R] using hzR
            by_cases hcc : c = c'
            · subst hcc; exact key z hz c hc'
            · exfalso
              have hc2 : c' = !c := by cases c <;> cases c' <;> simp_all
              subst hc2
              apply hyR
              have := I.trans hc' (I.contra hi)
              simp only [ImpSys.R, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨_, this⟩
          · simp only [hyR, hzR, and_false, if_false] at hb ⊢
            exact h1 y (Finset.mem_sdiff.2 ⟨hy, hyR⟩) z (Finset.mem_sdiff.2 ⟨hz, hzR⟩) b c hi hb
    · intro f hf
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
      obtain ⟨⟨⟨h0, h1⟩, h2⟩, -⟩ := hf
      funext y
      by_cases hR : y ∈ I.R x a
      · by_cases hS : y ∈ S
        · simp only [hS, hR, and_self, if_true]
          obtain ⟨b, hb⟩ : ∃ b, I.imp (x, a) (y, b) := by simpa [ImpSys.R] using hR
          have hfy := h1 x hx y hS a b hb h2
          rw [hfy]
          cases b
          · simp only [decide_eq_false_iff_not]
            exact fun h => I.not_both hbad h hb
          · simpa using hb
        · simp [hS, hR, h0 y hS]
      · simp [hR]
    · intro g hg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
      funext y
      by_cases hR : y ∈ I.R x a
      · simp only [hR, if_true]
        exact (hg.1.1 y fun h => (Finset.mem_sdiff.1 h).2 hR).symm
      · simp [hR]

end

variable {n : ℕ} {gens : Gens}

/-- `F` has the prescribed values -/
def Holds (n : ℕ) (l : Lits) (F : Fin (2^n) → Bool) : Prop := ∀ t ∈ l, ∀ h : t.1 < 2^n, F ⟨t.1, h⟩ = t.2

lemma cutL_cons {T : DTab} {x : ℕ} {a : Bool} {l : Lits} {s m : W6} (h : cutL n T ((x, a) :: l) s = some m) :
    (((x < 2^n ∧ s.bit T.cls[x]! = true) ∧ T.rep[T.cls[x]!]! = x) ∧
      (if a = true then T.bad1[T.cls[x]!]! else T.bad0[T.cls[x]!]!) = false) ∧
    cutL n T l (s.diff (if a = true then T.r1[T.cls[x]!]! else T.r0[T.cls[x]!]!)) = some m := by
  cases a <;> simpa [cutL] using h

lemma cutL_mem {T : DTab} : ∀ (l : Lits) (s : W6) {m : W6}, cutL n T l s = some m →
    ∀ t ∈ l, ∀ h : t.1 < 2^n, (⟨t.1, h⟩ : Fin (2^n)) ∈ T.set n s := by
  intro l
  induction l with
  | nil => simp
  | cons t l ih =>
    obtain ⟨x, a⟩ := t
    intro s m h
    obtain ⟨h1, h'⟩ := cutL_cons h
    clear h
    rename' h' => h
    · intro t ht hlt
      rcases List.mem_cons.1 ht with rfl | ht
      · simp [DTab.set, h1.1.1.2]
      · have := ih _ h t ht hlt
        simp only [DTab.set, Finset.mem_filter, Finset.mem_univ, true_and, W6.bit_diff, Bool.and_eq_true] at this ⊢
        exact this.1

open Classical in
lemma cutL_card (hok : gensOk n gens = true) {T : DTab} (hT : T.Good n gens) : ∀ (l : Lits) (s : W6) {m : W6},
    cutL n T l s = some m →
    (Finset.univ.filter fun F => (sys n gens hok).Sol (T.set n s) F ∧ Holds n l F).card =
      (sys n gens hok).N (T.set n m) := by
  intro l
  induction l with
  | nil =>
    intro s m h
    simp only [cutL, Option.some.injEq] at h
    subst h
    simp [Holds, ImpSys.N]
  | cons t l ih =>
    obtain ⟨x, a⟩ := t
    intro s m h
    obtain ⟨h1, h'⟩ := cutL_cons h
    clear h
    rename' h' => h
    · have hin := cutL_mem l _ h
      obtain ⟨⟨⟨hx, hs⟩, hrep⟩, hbad⟩ := h1
      have hr := hT.hrow _ (hT.hcls x hx)
      generalize T.cls[x]! = p at *
      unfold rowOk6 at hr
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hr
      obtain ⟨⟨hz, hcl⟩, hr⟩ := hr
      split at hr
      · simp at hr
      next r hr' =>
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hr
      obtain ⟨⟨hb1, hb0⟩, hbits⟩ := hr
      obtain ⟨s1, s0, b1, b0⟩ := mkRow_spec hok hz hr'
      subst hrep
      have hmem : (⟨T.rep[p]!, hz⟩ : Fin (2^n)) ∈ T.set n s := by simp [DTab.set, hcl, hs]
      have hd : T.set n (s.diff (if a = true then T.r1[p]! else T.r0[p]!)) =
          T.set n s \ (sys n gens hok).R ⟨T.rep[p]!, hz⟩ a := by
        cases a
        · exact set_diff6 hok s T.r0[p]! r.r0 _ false s0 fun y hy => (hbits y hy).2
        · exact set_diff6 hok s T.r1[p]! r.r1 _ true s1 fun y hy => (hbits y hy).1
      have hb : ¬ (sys n gens hok).imp (⟨T.rep[p]!, hz⟩, a) (⟨T.rep[p]!, hz⟩, !a) := by
        cases a
        · intro hi
          have := b0.2 hi
          rw [hb0] at this
          simp [this] at hbad
        · intro hi
          have := b1.2 hi
          rw [hb1] at this
          simp [this] at hbad
      rw [← ih _ h, hd, ← ImpSys.card_half_and hmem a (P := Holds n l) ?_ hb]
      · congr 1
        ext F
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_assoc]
        refine and_congr_right fun _ => ?_
        simp only [Holds, List.forall_mem_cons]
        exact and_congr_left fun _ => ⟨fun h => h hz, fun h _ => h⟩
      · intro F G hFG
        rw [← hd] at hFG
        refine forall₂_congr fun t ht => forall_congr' fun hlt => ?_
        rw [hFG _ (hin t ht hlt)]

/-- the value of `f` at the point with number `x` -/
def ev {n : ℕ} (f : D n) (x : ℕ) : Bool := f.1 (dec n x)

/-- `f` has the prescribed values -/
def HoldsD (l : Lits) (f : D n) : Prop := ∀ t ∈ l, ev f t.1 = t.2

open Classical in
/-- `N_univ` with prescribed values -/
theorem card_univ_holds (hok : gensOk n gens = true) {l : Lits} (hl : ∀ t ∈ l, t.1 < 2^n) :
    (Finset.univ.filter fun F => (sys n gens hok).Sol Finset.univ F ∧ Holds n l F).card =
      Nat.card {f : D n // (∀ g ∈ gens, gEl n g • f = f) ∧ HoldsD l f} := by
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  have hsol : ∀ F : Fin (2^n) → Bool, (sys n gens hok).Sol Finset.univ F ↔
      ∀ l m, Step n gens l m → F l.1 = l.2 → F m.1 = m.2 := by
    intro F
    constructor
    · intro h l m hs
      exact h.2 l.1 (Finset.mem_univ _) m.1 (Finset.mem_univ _) l.2 m.2 (.single hs)
    · intro h
      refine ⟨fun x hx => absurd (Finset.mem_univ x) hx, fun x _ y _ a b hi => ?_⟩
      have : ∀ l m, Relation.ReflTransGen (Step n gens) l m → F l.1 = l.2 → F m.1 = m.2 := by
        intro l m hlm
        induction hlm with
        | refl => exact id
        | tail _ h2 ih => exact fun hl => h _ _ h2 (ih hl)
      exact this _ _ hi
  have hW : ∀ g ∈ gens, WOk n g.1 := by
    intro g hg t ht
    simp only [gensOk, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hok
    exact hok g hg t ht
  have hequiv : ∀ f : (Fin n → Bool) → Bool, (sys n gens hok).Sol Finset.univ (fun x => f (dec n x)) ↔
      ∃ hf : Monotone f, ∀ g ∈ gens, gEl n g • (⟨f, hf⟩ : D n) = ⟨f, hf⟩ := by
    intro f
    rw [hsol]
    constructor
    · intro h
      have hmono : Monotone f := by
        rw [mono_iff]
        intro x hx b hb hxb h1
        exact h (⟨x, hx⟩, true) (⟨x ^^^ 2^b, xor_two_pow_lt hb hx⟩, true)
          ⟨.up b, by simp [acts, hb], rfl, rfl, by simp [hxb, Nat.testBit_two_pow_self]⟩ h1
      refine ⟨hmono, fun g hg => (fix_iff (hW g hg) _).2 fun x hx => ?_⟩
      exact h (⟨x, hx⟩, f (dec n x)) (⟨_, negP_lt (wP_lt (hW g hg) hx)⟩, _)
        ⟨.gen g.1 g.2, by simp only [acts, List.mem_append, List.mem_map]; exact Or.inl (Or.inr ⟨g, hg, rfl⟩), rfl⟩ rfl
    · rintro ⟨hf, hfix⟩ ⟨⟨x, hx⟩, a⟩ ⟨⟨y, hy⟩, b⟩ ⟨act, hact, hrel⟩ h1
      simp only at h1 ⊢
      simp only [acts, List.mem_append, List.mem_map, List.mem_range] at hact
      rcases hact with (⟨i, hi, rfl⟩ | ⟨g, hg, rfl⟩) | ⟨g, hg, rfl⟩
      · obtain ⟨h2, h3, h4⟩ := hrel
        simp only at h2 h3 h4
        subst h2
        have h5 : x = y ^^^ 2^i := by rw [h3, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
        have hm := (mono_iff f).1 hf
        cases a
        · by_contra hc
          have := hm y hy i hi h4 (by simpa using hc)
          rw [← h5, h1] at this
          simp at this
        · rw [h3]
          refine hm x hx i hi ?_ h1
          rw [h5, Nat.testBit_xor, h4]; simp [Nat.testBit_two_pow_self]
      · simp only [Act.rel, Prod.mk.injEq] at hrel
        have h2 := (fix_iff (hW g hg) ⟨f, hf⟩).1 (hfix g hg) x hx
        simp only at h2
        rw [hrel.1, h2, h1, hrel.2]
      · simp only [Act.rel, Prod.mk.injEq] at hrel
        have h2 := (fix_iff (hW g hg) ⟨f, hf⟩).1 (hfix g hg) y hy
        have h3 : negP n g.2 (wP g.1 y) = x := by
          rw [hrel.1, wP_neg (hW g hg), negP_negP, wP_reverse, wP_wPi]
        rw [h3] at h2
        simp only at h2
        rw [h1] at h2
        rw [hrel.2, h2]; simp
  have hinv : ∀ F : Fin (2^n) → Bool, (fun x : Fin (2^n) => (fun y => F ((decEquiv n).symm y)) (dec n x)) = F := by
    intro F; funext x; rw [← decEquiv_apply]; simp
  have hh : ∀ f : D n, HoldsD l f ↔ Holds n l fun x => f.1 (dec n x) := fun f =>
    ⟨fun h t ht _ => h t ht, fun h t ht => h t ht (hl t ht)⟩
  refine Nat.card_congr (Equiv.symm ?_)
  refine
    { toFun := fun f => ⟨fun x => f.1.1 (dec n x), (hequiv _).2 ⟨f.1.2, f.2.1⟩, (hh _).1 f.2.2⟩
      invFun := fun F => ⟨⟨fun y => F.1 ((decEquiv n).symm y), ?_⟩, ?_, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · exact ((hequiv (fun y => F.1 ((decEquiv n).symm y))).1 (by rw [hinv]; exact F.2.1)).1
  · exact ((hequiv (fun y => F.1 ((decEquiv n).symm y))).1 (by rw [hinv]; exact F.2.1)).2
  · rw [hh]; show Holds n l fun x => F.1 ((decEquiv n).symm (dec n x)); 
    have := hinv F.1; simp only at this; rw [this]; exact F.2.2
  · intro f
    apply Subtype.ext; apply Subtype.ext; funext y
    show f.1.1 (decEquiv n ((decEquiv n).symm y)) = _
    simp
  · intro F
    apply Subtype.ext; funext x
    show F.1 ((decEquiv n).symm (decEquiv n x)) = _
    simp

lemma cutL_lt {T : DTab} : ∀ (l : Lits) (s : W6) {m : W6}, cutL n T l s = some m → ∀ t ∈ l, t.1 < 2^n := by
  intro l
  induction l with
  | nil => simp
  | cons t l ih =>
    obtain ⟨x, a⟩ := t
    intro s m h
    obtain ⟨h1, h'⟩ := cutL_cons h
    clear h
    rename' h' => h
    · exact List.forall_mem_cons.2 ⟨h1.1.1.1, ih _ h⟩

lemma set_allC {T : DTab} (hT : T.Good n gens) : T.set n (allC T) = Finset.univ := by
  ext x
  have hc := hT.hcls x x.2
  have hV := hT.hV
  have hb : (allC T).bit T.cls[x.1]! = true := by
    unfold allC
    rw [W6.bit_ofNat _ _ (by omega), testBit_classMask]
    simp [hc]
  simp only [DTab.set, Finset.mem_filter, Finset.mem_univ, true_and, hb]

lemma card_cut (hok : gensOk n gens = true) {T : DTab} (hT : T.Good n gens) {l : Lits} {m : W6}
    (h : cutL n T l (allC T) = some m) :
    Nat.card {f : D n // (∀ g ∈ gens, gEl n g • f = f) ∧ HoldsD l f} = (sys n gens hok).N (T.set n m) := by
  classical
  rw [← cutL_card hok hT l _ h, set_allC hT, card_univ_holds hok (cutL_lt l _ h)]

/-- **Certified fixed-point count with prescribed values, modulo `2 ^ 30`.** -/
theorem card_fixed_lits {sy : List SymStep} {l : Lits} {v : ℕ} (h : countL n gens sy l = some v) :
    Nat.card {f : D n // (∀ g ∈ gens, gEl n g • f = f) ∧ HoldsD l f} ≡ v [MOD modV] := by
  unfold countL at h
  simp only at h
  generalize mkDTab n gens = T at h
  split_ifs at h with h1
  simp only [Bool.and_eq_true, List.all_eq_true] at h1
  obtain ⟨⟨hok, hT⟩, hsy⟩ := h1
  have hT := DTab.good hT
  split at h
  · simp at h
  next m hm =>
  rw [Option.map_eq_some_iff] at h
  obtain ⟨⟨v', m'⟩, h, rfl⟩ := h
  rw [card_cut hok hT hm]
  exact (cntD_sound hok hT (N_normS hok fun s => N_walk6 hok hT s sy hsy s s rfl rfl) _ _ _ _
    (fun S v h => by simp at h) h).1.symm

/-- a symmetry gives the same count for the mirrored values -/
theorem card_mirror {s : SymStep} {l l' : Lits} (h : mirrorOk n gens s l l' = true) :
    Nat.card {f : D n // (∀ g ∈ gens, gEl n g • f = f) ∧ HoldsD l' f} =
      Nat.card {f : D n // (∀ g ∈ gens, gEl n g • f = f) ∧ HoldsD l f} := by
  unfold mirrorOk at h
  simp only at h
  generalize mkDTab n gens = T at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨hok, hT⟩, hs⟩, hp⟩, h⟩ := h
  have hT := DTab.good hT
  split at h
  · next m m' h1 h2 =>
    rw [beq_iff_eq] at h
    rw [card_cut hok hT h1, card_cut hok hT h2, ← h, N_apply6 hok hT hs hp]
  · simp at h

/-! ### The larger group -/

/-- `G` has no duality; a generator of `G` moves each point inside its `E`-orbit or between the orbits of a pair, and each
pair is exchanged by a generator of `G`.  `ws` lists elements of the group of `E`, as products of generators. -/
def pairsOk (n : ℕ) (E G : Gens) (ws : List (List ℕ)) (P : List (ℕ × ℕ)) : Bool :=
  let W := ws.map fun l => prodW E l
  let eqv (x y : ℕ) : Bool := W.any fun w => !w.2 && (wP w.1 x == y)
  ws.all (fun l => l.all fun i => decide (i < E.length)) && gensOk n E && gensOk n G && G.all (fun g => !g.2) &&
  P.all (fun p => decide (p.1 < 2^n) && G.any fun g => wP g.1 p.1 == p.2) &&
  G.all fun g => (List.range (2^n)).all fun x => eqv x (wP g.1 x) ||
    P.any fun p => (eqv p.1 x && eqv p.2 (wP g.1 x)) || (eqv p.2 x && eqv p.1 (wP g.1 x))

lemma ev_wP {f : D n} {w : List (ℕ × ℕ) × Bool} (hw : WOk n w.1) (h2 : w.2 = false) (hf : gEl n w • f = f)
    {x : ℕ} (hx : x < 2^n) : ev f (wP w.1 x) = ev f x := by
  have := (fix_iff hw f).1 hf x hx
  rw [h2] at this
  simpa [negP, ev] using this

theorem fix_iff_pairs {E G : Gens} {ws : List (List ℕ)} {P : List (ℕ × ℕ)} (h : pairsOk n E G ws P = true) {f : D n}
    (hf : ∀ g ∈ E, gEl n g • f = f) : (∀ g ∈ G, gEl n g • f = f) ↔ ∀ p ∈ P, ev f p.1 = ev f p.2 := by
  simp only [pairsOk, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    Bool.not_eq_true', beq_iff_eq, List.mem_range, List.mem_map] at h
  obtain ⟨⟨⟨⟨⟨hws, hE⟩, hG⟩, hG2⟩, hP⟩, hm⟩ := h
  have hP2 : ∀ p ∈ P, p.2 < 2^n := by
    intro p hp
    obtain ⟨h1, g, hg, h2⟩ := hP p hp
    rw [← h2]; exact wP_lt (wok_of_gensOk hG g hg) h1
  have heqv : ∀ x < 2^n, ∀ y, (∃ w, (∃ l ∈ ws, prodW E l = w) ∧ w.2 = false ∧ wP w.1 x = y) →
      ev f y = ev f x := by
    rintro x hx y ⟨_, ⟨l, hl, rfl⟩, h2, rfl⟩
    have hl' := hws l hl
    exact ev_wP (prodW_wok hE l hl') h2 (gEl_prodW_smul f hf l hl') hx
  constructor
  · intro hfG p hp
    obtain ⟨h1, g, hg, h2⟩ := hP p hp
    rw [← h2, ev_wP (wok_of_gensOk hG g hg) (hG2 g hg) (hfG g hg) h1]
  · intro hp g hg
    rw [fix_iff (wok_of_gensOk hG g hg)]
    intro x hx
    rw [hG2 g hg]
    simp only [negP, Bool.xor_false, Bool.false_eq_true, if_false]
    show ev f (wP g.1 x) = ev f x
    rcases hm g hg x hx with h1 | ⟨p, hpP, h1 | h1⟩
    · exact heqv x hx _ h1
    · rw [heqv _ (hP2 p hpP) _ h1.2, ← hp p hpP, ← heqv _ (hP p hpP).1 _ h1.1]
    · rw [heqv _ (hP p hpP).1 _ h1.2, hp p hpP, ← heqv _ (hP2 p hpP) _ h1.1]

/-- monotonicity at two points -/
lemma ev_mono (f : D n) {x y : ℕ} (h : x &&& y = x) : ev f x ≤ ev f y := by
  apply f.2
  intro i
  have := congrArg (fun m => m.testBit i) h
  simp only [Nat.testBit_and] at this
  show x.testBit i ≤ y.testBit i
  revert this
  cases x.testBit i <;> cases y.testBit i <;> decide

open Classical in
lemma card_eq_sum (Q : D n → Prop) : Nat.card {f : D n // Q f} = ∑ f : D n, if Q f then 1 else 0 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]

/-- one pair -/
theorem card_pair {E G : Gens} {ls ws : List (List ℕ)} {a b : ℕ} (hEG : prodsOk n G E ls = true)
    (hP : pairsOk n E G ws [(a, b)] = true) {s : SymStep}
    (hm : mirrorOk n E s [(a, true), (b, false)] [(a, false), (b, true)] = true) :
    Nat.card {f : D n // ∀ g ∈ E, gEl n g • f = f} = Nat.card {f : D n // ∀ g ∈ G, gEl n g • f = f} +
      2 * Nat.card {f : D n // (∀ g ∈ E, gEl n g • f = f) ∧ HoldsD [(a, true), (b, false)] f} := by
  classical
  rw [two_mul]
  nth_rewrite 2 [← card_mirror hm]
  simp only [card_eq_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun f _ => ?_
  by_cases hf : ∀ g ∈ E, gEl n g • f = f
  · simp only [fix_iff_pairs hP hf, and_iff_right hf, eq_true hf, HoldsD, List.forall_mem_cons, List.not_mem_nil,
      false_implies, implies_true, and_true]
    cases ev f a <;> cases ev f b <;> simp
  · have hG : ¬ ∀ g ∈ G, gEl n g • f = f := fun h => hf (fix_of_prods hEG f h)
    simp only [eq_false hf, eq_false hG, false_and, if_false, add_zero, mul_zero]

/-- three pairs that form two chains `a₀ ≤ a₁ ≤ a₂`, `b₀ ≤ b₁ ≤ b₂` -/
theorem card_chain {E G : Gens} {ls ws : List (List ℕ)} {a₀ a₁ a₂ b₀ b₁ b₂ : ℕ} (hEG : prodsOk n G E ls = true)
    (hP : pairsOk n E G ws [(a₀, b₀), (a₁, b₁), (a₂, b₂)] = true) (ha : a₀ &&& a₁ = a₀) (ha' : a₁ &&& a₂ = a₁)
    (hb : b₀ &&& b₁ = b₀) (hb' : b₁ &&& b₂ = b₁) {s : SymStep}
    (h₀ : mirrorOk n E s [(a₀, false), (b₀, true)] [(b₀, false), (a₀, true)] = true)
    (h₁ : mirrorOk n E s [(b₀, false), (a₁, false), (b₁, true)] [(a₀, false), (b₁, false), (a₁, true)] = true)
    (h₂ : mirrorOk n E s [(b₁, false), (a₂, false), (b₂, true)] [(a₁, false), (b₂, false), (a₂, true)] = true) :
    Nat.card {f : D n // ∀ g ∈ E, gEl n g • f = f} = Nat.card {f : D n // ∀ g ∈ G, gEl n g • f = f} +
      2 * (Nat.card {f : D n // (∀ g ∈ E, gEl n g • f = f) ∧ HoldsD [(a₀, false), (b₀, true)] f} +
        Nat.card {f : D n // (∀ g ∈ E, gEl n g • f = f) ∧ HoldsD [(b₀, false), (a₁, false), (b₁, true)] f} +
        Nat.card {f : D n // (∀ g ∈ E, gEl n g • f = f) ∧ HoldsD [(b₁, false), (a₂, false), (b₂, true)] f}) := by
  classical
  rw [two_mul]
  nth_rewrite 2 [← card_mirror h₀]
  nth_rewrite 2 [← card_mirror h₁]
  nth_rewrite 2 [← card_mirror h₂]
  simp only [card_eq_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun f _ => ?_
  by_cases hf : ∀ g ∈ E, gEl n g • f = f
  · simp only [fix_iff_pairs hP hf, and_iff_right hf, eq_true hf, HoldsD, List.forall_mem_cons, List.not_mem_nil,
      false_implies, implies_true, and_true]
    have e1 := ev_mono f ha
    have e2 := ev_mono f ha'
    have e3 := ev_mono f hb
    have e4 := ev_mono f hb'
    revert e1 e2 e3 e4
    cases ev f a₀ <;> cases ev f a₁ <;> cases ev f a₂ <;> cases ev f b₀ <;> cases ev f b₁ <;> cases ev f b₂ <;> simp
  · have hG : ¬ ∀ g ∈ G, gEl n g • f = f := fun h => hf (fix_of_prods hEG f h)
    simp only [eq_false hf, eq_false hG, false_and, if_false, add_zero, mul_zero]

end Dedekind
