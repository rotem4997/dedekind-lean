import Dedekind.Link

/-!
# Counting up to symmetry

The memo of `cntS` is indexed by sets up to coordinate permutations that normalise the generators.
The proof only uses that such a permutation preserves the implication system; how the representative
is chosen does not matter.
-/

namespace Dedekind

section
variable {α : Type*} [Fintype α] [DecidableEq α] {I : ImpSys α}

omit [DecidableEq α] in
lemma imp_equiv_iff (σ : Equiv.Perm α) (h : ∀ x a y b, I.imp (x, a) (y, b) → I.imp (σ x, a) (σ y, b)) (x a y b) :
    I.imp (x, a) (y, b) ↔ I.imp (σ x, a) (σ y, b) := by
  have hk : ∀ k : ℕ, ∀ x a y b, I.imp (x, a) (y, b) → I.imp ((σ^k) x, a) ((σ^k) y, b) := by
    intro k
    induction k with
    | zero => intro x a y b h1; simpa using h1
    | succ k ih =>
      intro x a y b h1
      rw [pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
      exact h _ _ _ _ (ih _ _ _ _ h1)
  refine ⟨h x a y b, fun h1 => ?_⟩
  have := hk (orderOf σ - 1) _ _ _ _ h1
  have e : ∀ z, (σ^(orderOf σ - 1)) (σ z) = z := by
    intro z
    rw [← Equiv.Perm.mul_apply, ← pow_succ, Nat.sub_add_cancel (orderOf_pos σ), pow_orderOf_eq_one]; rfl
  rwa [e, e] at this

lemma N_map (σ : Equiv.Perm α) (h : ∀ x a y b, I.imp (x, a) (y, b) → I.imp (σ x, a) (σ y, b)) (S : Finset α) :
    I.N (S.map σ.toEmbedding) = I.N S := by
  classical
  have h' := imp_equiv_iff σ h
  unfold ImpSys.N
  symm
  refine Finset.card_bij' (fun f _ y => f (σ.symm y)) (fun g _ x => g (σ x)) ?_ ?_ ?_ ?_
  · intro f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ImpSys.Sol] at hf ⊢
    refine ⟨fun y hy => hf.1 _ fun hc => hy ?_, fun y hy z hz a b hi ha => ?_⟩
    · exact Finset.mem_map.2 ⟨_, hc, by simp⟩
    · obtain ⟨y, hy', rfl⟩ := Finset.mem_map.1 hy
      obtain ⟨z, hz', rfl⟩ := Finset.mem_map.1 hz
      simp only [Equiv.coe_toEmbedding, Equiv.symm_apply_apply] at hi ha ⊢
      exact hf.2 y hy' z hz' a b ((h' _ _ _ _).2 hi) ha
  · intro g hg
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ImpSys.Sol] at hg ⊢
    refine ⟨fun x hx => hg.1 _ fun hc => hx ?_, fun x hx y hy a b hi ha => ?_⟩
    · obtain ⟨z, hz, he⟩ := Finset.mem_map.1 hc
      rwa [← σ.injective he]
    · exact hg.2 _ (Finset.mem_map.2 ⟨x, hx, rfl⟩) _ (Finset.mem_map.2 ⟨y, hy, rfl⟩) a b ((h' _ _ _ _).1 hi) ha
  · intro f _; funext x; simp
  · intro g _; funext x; simp

end

lemma testBit_wP (w : List (ℕ × ℕ)) (x k : ℕ) : (wP w x).testBit k = x.testBit (symIdx w k) := by
  induction w generalizing x with
  | nil => rfl
  | cons t w ih =>
    simp only [wP, List.foldl_cons, symIdx, List.foldr_cons] at ih ⊢
    rw [ih, testBit_swapP]

lemma symIdx_inj (w : List (ℕ × ℕ)) : Function.Injective (symIdx w) := by
  induction w with
  | nil => exact fun _ _ h => h
  | cons t w ih =>
    intro a b h
    apply ih
    simp only [symIdx, List.foldr_cons] at h ⊢
    generalize List.foldr (fun (t : ℕ × ℕ) j => if j = t.1 then t.2 else if j = t.2 then t.1 else j) a w = u at h ⊢
    generalize List.foldr (fun (t : ℕ × ℕ) j => if j = t.1 then t.2 else if j = t.2 then t.1 else j) b w = v at h ⊢
    split_ifs at h <;> omega

lemma symIdx_lt {n : ℕ} {w : List (ℕ × ℕ)} (hw : WOk n w) {k : ℕ} (hk : k < n) : symIdx w k < n := by
  induction w with
  | nil => exact hk
  | cons t w ih =>
    have := ih fun s hs => hw s (by simp [hs])
    have ht := hw t (by simp)
    simp only [symIdx, List.foldr_cons] at this ⊢
    split_ifs
    · exact ht.2
    · exact ht.1
    · exact this

noncomputable def wPermPt {n : ℕ} {w : List (ℕ × ℕ)} (hw : WOk n w) : Equiv.Perm (Fin (2^n)) where
  toFun x := ⟨wP w x, wP_lt hw x.2⟩
  invFun x := ⟨wPi w x, wPi_lt hw x.2⟩
  left_inv x := Fin.ext (wPi_wP w x)
  right_inv x := Fin.ext (wP_wPi w x)

lemma toSet_wM {n : ℕ} {w : List (ℕ × ℕ)} (hw : WOk n w) (S : ℕ) :
    toSet n (wM n w S) = (toSet n S).map (wPermPt hw).toEmbedding := by
  ext y
  simp only [toSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
  rw [testBit_wM hw y.2]
  constructor
  · intro h; exact ⟨⟨wPi w y, wPi_lt hw y.2⟩, h, Fin.ext (wP_wPi w y)⟩
  · rintro ⟨x, hx, rfl⟩
    show S.testBit (wPi w (wP w x)) = true
    rw [wPi_wP]; exact hx

variable {n : ℕ} {gens : Gens}

lemma symOk_spec {w : List (ℕ × ℕ)} (h : symOk n gens w = true) : WOk n w ∧ ∀ g ∈ gens, ∃ g' ∈ gens, g'.2 = g.2 ∧
    ∀ k < n, symIdx g.1 (symIdx w k) = symIdx w (symIdx g'.1 k) := by
  simp only [symOk, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, decide_eq_true_eq, beq_iff_eq, List.mem_range] at h
  exact h

lemma step_sym (hok : gensOk n gens = true) {w : List (ℕ × ℕ)} (h : symOk n gens w = true) {l m : Fin (2^n) × Bool}
    (hs : Step n gens l m) :
    Step n gens (wPermPt (symOk_spec h).1 l.1, l.2) (wPermPt (symOk_spec h).1 m.1, m.2) := by
  obtain ⟨hw, hc⟩ := symOk_spec h
  obtain ⟨⟨x, hx⟩, p⟩ := l
  obtain ⟨⟨y, hy⟩, q⟩ := m
  obtain ⟨a, ha, hr⟩ := hs
  have hW : ∀ g ∈ gens, WOk n g.1 := by
    intro g hg t ht
    simp only [gensOk, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hok
    exact hok g hg t ht
  -- conjugating a generator
  have hgen : ∀ g ∈ gens, ∃ g' ∈ gens, g'.2 = g.2 ∧ ∀ z < 2^n, wP w (negP n g.2 (wP g.1 z)) = negP n g'.2 (wP g'.1 (wP w z)) := by
    intro g hg
    obtain ⟨g', hg', hd, hk⟩ := hc g hg
    refine ⟨g', hg', hd, fun z hz => ?_⟩
    rw [wP_neg hw, hd]
    congr 1
    apply Nat.eq_of_testBit_eq
    intro k
    by_cases hkn : k < n
    · rw [testBit_wP, testBit_wP, testBit_wP, testBit_wP, hk k hkn]
    · have hp := Nat.pow_le_pow_right (n := 2) (by norm_num) (not_lt.1 hkn)
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (wP_lt hw (wP_lt (hW g hg) hz)) hp),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (wP_lt (hW g' hg') (wP_lt hw hz)) hp)]
  simp only [acts, List.mem_append, List.mem_map, List.mem_range] at ha
  rcases ha with (⟨b, hb, rfl⟩ | ⟨g, hg, rfl⟩) | ⟨g, hg, rfl⟩
  · obtain ⟨h1, h2, h3⟩ := hr
    simp only at h1 h2 h3
    -- the direction `b` is moved to `b'`
    obtain ⟨⟨b', hb'⟩, hbb⟩ := (Finite.injective_iff_surjective (f := fun k : Fin n => (⟨symIdx w k, symIdx_lt hw k.2⟩ : Fin n))).1
      (fun a b h => Fin.ext (symIdx_inj w (congrArg Fin.val h))) ⟨b, hb⟩
    have hbb : symIdx w b' = b := congrArg Fin.val hbb
    refine ⟨.up b', by simp [acts, hb'], h1, ?_, ?_⟩
    · show wP w y = wP w x ^^^ 2^b'
      apply Nat.eq_of_testBit_eq
      intro k
      rw [testBit_wP, h2, Nat.testBit_xor, Nat.testBit_xor, testBit_wP, Nat.testBit_two_pow, Nat.testBit_two_pow]
      congr 1
      rw [← hbb]
      exact decide_eq_decide.2 (symIdx_inj w).eq_iff
    · show (wP w y).testBit b' = q
      rw [testBit_wP, hbb, h3]
  · obtain ⟨g', hg', hd, hk⟩ := hgen g hg
    refine ⟨.gen g'.1 g'.2, by simp only [acts, List.mem_append, List.mem_map]; exact Or.inl (Or.inr ⟨g', hg', rfl⟩), ?_⟩
    simp only [Act.rel, Prod.mk.injEq] at hr ⊢
    refine ⟨?_, by rw [hd]; exact hr.2⟩
    show wP w y = _
    rw [hr.1]; exact hk x hx
  · obtain ⟨g', hg', hd, hk⟩ := hgen g hg
    refine ⟨.gen g'.1.reverse g'.2, by simp only [acts, List.mem_append, List.mem_map]; exact Or.inr ⟨g', hg', rfl⟩, ?_⟩
    simp only [Act.rel, Prod.mk.injEq] at hr ⊢
    refine ⟨?_, by rw [hd]; exact hr.2⟩
    show wP w y = negP n g'.2 (wP g'.1.reverse (wP w x))
    have hxy : x = negP n g.2 (wP g.1 y) := by
      rw [hr.1, wP_neg (hW g hg), negP_negP, wP_reverse, wP_wPi]
    rw [hxy, hk y hy, wP_neg (hW g' hg').reverse, negP_negP, wP_reverse, wPi_wP]

lemma N_wM (hok : gensOk n gens = true) {w : List (ℕ × ℕ)} (h : symOk n gens w = true) (S : ℕ) :
    (sys n gens hok).N (toSet n (wM n w S)) = (sys n gens hok).N (toSet n S) := by
  rw [toSet_wM (symOk_spec h).1]
  apply N_map
  intro x a y b hi
  have : ∀ l m, Relation.ReflTransGen (Step n gens) l m → Relation.ReflTransGen (Step n gens)
      (wPermPt (symOk_spec h).1 l.1, l.2) (wPermPt (symOk_spec h).1 m.1, m.2) := by
    intro l m hlm
    induction hlm with
    | refl => exact .refl
    | tail _ h2 ih => exact .tail ih (step_sym hok h h2)
  exact this _ _ hi

lemma testBit_dswap {n i j A x : ℕ} (hi : i < n) (hj : j < n) (hx : x < 2^n) :
    (dswap (prepSwap n (i, j)) A).testBit x = A.testBit (swapP i j x) := by
  -- reduce to `j < i`
  wlog hij : j ≤ i generalizing i j
  · have h1 := this hj hi (by omega)
    have e1 : prepSwap n (i, j) = prepSwap n (j, i) := by simp [prepSwap, max_comm, min_comm]
    have e2 : swapP i j x = swapP j i x := by
      unfold swapP
      rw [Nat.xor_assoc, Nat.xor_comm (2^i), ← Nat.xor_assoc]
      simp only [eq_comm]
    rw [e1, e2, h1]
  rcases Nat.eq_or_lt_of_le hij with rfl | hlt
  · simp [prepSwap, dswap, swapP]
  have hne : i ≠ j := by omega
  have hp : prepSwap n (i, j) = (2^i - 2^j, zM n i ^^^ (zM n i &&& zM n j)) := by
    simp [prepSwap, max_eq_left hij, min_eq_right hij, hne]
  have hpow : 2^j < 2^i := Nat.pow_lt_pow_right (by norm_num) hlt
  -- the shift on the points of the mask
  have hshift : ∀ z : ℕ, z.testBit i = false → z.testBit j = true →
      z + (2^i - 2^j) = z ^^^ 2^i ^^^ 2^j ∧ (z + (2^i - 2^j)).testBit i = true ∧ (z + (2^i - 2^j)).testBit j = false := by
    intro z h1 h2
    obtain ⟨h3, h4⟩ := xor_two_pow_of_true h2
    have h5 : (z ^^^ 2^j).testBit i = false := by
      rw [Nat.testBit_xor, h1, Nat.testBit_two_pow_of_ne (by omega)]; rfl
    have h6 := xor_two_pow_of_false h5
    have h7 : z + (2^i - 2^j) = z ^^^ 2^i ^^^ 2^j := by
      rw [Nat.xor_assoc, Nat.xor_comm (2^i), ← Nat.xor_assoc, h6, h4]; omega
    refine ⟨h7, ?_, ?_⟩
    · rw [h7, Nat.testBit_xor, Nat.testBit_xor, h1, Nat.testBit_two_pow_self, Nat.testBit_two_pow_of_ne (by omega)]; rfl
    · rw [h7, Nat.testBit_xor, Nat.testBit_xor, h2, Nat.testBit_two_pow_self, Nat.testBit_two_pow_of_ne (by omega)]; rfl
  have hM : ∀ z, (zM n i ^^^ (zM n i &&& zM n j)).testBit z = (decide (z < 2^n) && (!z.testBit i && z.testBit j)) := by
    intro z
    rw [Nat.testBit_xor, Nat.testBit_and, testBit_zM hi, testBit_zM hj]
    cases decide (z < 2^n) <;> cases z.testBit i <;> cases z.testBit j <;> rfl
  rw [hp]
  unfold dswap swapP
  simp only [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight, hM]
  -- the point `x - d`
  have hback : (decide (x ≥ 2^i - 2^j) && (!(x - (2^i - 2^j)).testBit i && (x - (2^i - 2^j)).testBit j)) =
      (x.testBit i && !x.testBit j) := by
    cases h1 : (x.testBit i && !x.testBit j)
    · by_contra hc
      simp only [Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hc
      obtain ⟨h2, h3, h4⟩ := hc
      have h5 := hshift _ h3 h4
      rw [Nat.sub_add_cancel h2] at h5
      simp [h5.2.1, h5.2.2] at h1
    · simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1
      have h2 : (x ^^^ 2^i ^^^ 2^j).testBit i = false := by
        rw [Nat.testBit_xor, Nat.testBit_xor, h1.1, Nat.testBit_two_pow_self, Nat.testBit_two_pow_of_ne (by omega)]; rfl
      have h3 : (x ^^^ 2^i ^^^ 2^j).testBit j = true := by
        rw [Nat.testBit_xor, Nat.testBit_xor, h1.2, Nat.testBit_two_pow_self, Nat.testBit_two_pow_of_ne (by omega)]; rfl
      have h4 := (hshift _ h2 h3).1
      have h5 : x ^^^ 2^i ^^^ 2^j ^^^ 2^i ^^^ 2^j = x := by
        apply Nat.eq_of_testBit_eq; intro k
        simp only [Nat.testBit_xor]
        cases x.testBit k <;> cases (2^i).testBit k <;> cases (2^j).testBit k <;> rfl
      rw [h5] at h4
      have h6 : x - (2^i - 2^j) = x ^^^ 2^i ^^^ 2^j := by omega
      rw [h6, h2, h3]
      have : x ≥ 2^i - 2^j := by omega
      simp [this]
  have hsub : ∀ B : ℕ → Bool, (decide (x ≥ 2^i - 2^j) && (B (x - (2^i - 2^j)) && (decide (x - (2^i - 2^j) < 2^n) &&
      (!(x - (2^i - 2^j)).testBit i && (x - (2^i - 2^j)).testBit j)))) =
      ((x.testBit i && !x.testBit j) && B (x - (2^i - 2^j))) := by
    intro B
    rw [← hback]
    have : x - (2^i - 2^j) < 2^n := by omega
    simp only [this, decide_true, Bool.true_and]
    cases decide (x ≥ 2^i - 2^j) <;> cases B (x - (2^i - 2^j)) <;>
      cases (!(x - (2^i - 2^j)).testBit i && (x - (2^i - 2^j)).testBit j) <;> rfl
  have hs := hsub (fun z => A.testBit (2^i - 2^j + z) ^^ A.testBit z)
  rw [hs]
  cases h1 : x.testBit i <;> cases h2 : x.testBit j
  · simp
  · have := (hshift x h1 h2).1
    rw [Nat.add_comm (2^i - 2^j) x, this]
    simp only [hx, decide_true, Bool.not_false, Bool.and_true, Bool.true_and, Bool.false_and, Bool.xor_false,
      Bool.not_true, Bool.false_eq_true, if_false]
    cases A.testBit x <;> cases A.testBit (x ^^^ 2^i ^^^ 2^j) <;> rfl
  · have h3 := hback
    rw [h1, h2] at h3
    simp only [Bool.not_false, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h3
    have h4 := (hshift _ h3.2.1 h3.2.2).1
    rw [Nat.sub_add_cancel h3.1] at h4
    have h5 : x ^^^ 2^i ^^^ 2^j = x - (2^i - 2^j) := by
      generalize x - (2^i - 2^j) = z at h4
      rw [h4]
      apply Nat.eq_of_testBit_eq; intro k
      simp only [Nat.testBit_xor]
      cases z.testBit k <;> cases (2^i).testBit k <;> cases (2^j).testBit k <;> rfl
    have h6 : 2^i - 2^j + (x - (2^i - 2^j)) = x := by have := h3.1; omega
    rw [h6]
    simp [h5]
  · simp

lemma toSet_congr {n A B : ℕ} (h : ∀ x < 2^n, A.testBit x = B.testBit x) : toSet n A = toSet n B := by
  ext x; simp only [toSet, Finset.mem_filter, Finset.mem_univ, true_and, h x x.2]

lemma N_wMF (hok : gensOk n gens = true) {w : List (ℕ × ℕ)} (h : symOk n gens w = true) (S : ℕ) :
    (sys n gens hok).N (toSet n (wMF (w.map (prepSwap n)) S)) = (sys n gens hok).N (toSet n S) := by
  rw [← N_wM hok h S]
  congr 1
  apply toSet_congr
  have key : ∀ (w : List (ℕ × ℕ)), WOk n w → ∀ (A x : ℕ), x < 2^n →
      (wMF (w.map (prepSwap n)) A).testBit x = A.testBit (wPi w x) := by
    intro w
    induction w with
    | nil => intro _ A x _; rfl
    | cons t w ih =>
      intro hw A x hx
      have hw' : WOk n w := fun s hs => hw s (by simp [hs])
      simp only [wMF, wPi, List.map_cons, List.foldr_cons, List.foldl_cons] at ih ⊢
      rw [ih hw' _ x hx]
      exact testBit_dswap (hw t (by simp)).1 (hw t (by simp)).2 (wPi_lt hw' hx)
  intro x hx
  rw [key w (symOk_spec h).1 S x hx, testBit_wM (symOk_spec h).1 hx]

lemma N_red (hok : gensOk n gens = true) {sy : List (List (ℕ × ℕ))} (h : ∀ w ∈ sy, symOk n gens w = true)
    (path : Bool) (S : ℕ) :
    (sys n gens hok).N (toSet n (red path (prepSym n sy) S)) = (sys n gens hok).N (toSet n S) := by
  have hpass : ∀ (sy : List (List (ℕ × ℕ))), (∀ w ∈ sy, symOk n gens w = true) → ∀ S,
      (sys n gens hok).N (toSet n (redPass (prepSym n sy) S)) = (sys n gens hok).N (toSet n S) := by
    intro sy
    induction sy with
    | nil => intro _ S; rfl
    | cons w sy ih =>
      intro h S
      have h1 := ih (fun w hw => h w (by simp [hw]))
        (if wMF (w.map (prepSwap n)) S < S then wMF (w.map (prepSwap n)) S else S)
      simp only [redPass, prepSym, List.map_cons, List.foldl_cons] at h1 ⊢
      rw [h1]
      split_ifs
      · exact N_wMF hok (h w (by simp)) S
      · rfl
  unfold red
  split_ifs
  · have hpath : ∀ (sy : List (List (ℕ × ℕ))), (∀ w ∈ sy, symOk n gens w = true) → ∀ c b,
        (sys n gens hok).N (toSet n c) = (sys n gens hok).N (toSet n S) →
        (sys n gens hok).N (toSet n b) = (sys n gens hok).N (toSet n S) →
        (sys n gens hok).N (toSet n (redPath (prepSym n sy) c b)) = (sys n gens hok).N (toSet n S) := by
      intro sy
      induction sy with
      | nil => intro _ c b _ hb; exact hb
      | cons w sy ih =>
        intro h c b hc hb
        have hc' := (N_wMF hok (h w (by simp)) c).trans hc
        simp only [prepSym, List.map_cons, redPath] at ih ⊢
        refine ih (fun w hw => h w (by simp [hw])) _ _ hc' ?_
        split_ifs
        · exact hc'
        · exact hb
    exact hpath sy h S S rfl rfl
  · generalize 1000 = k
    induction k generalizing S with
    | zero => rfl
    | succ k ih =>
      unfold redGreedy
      simp only
      split_ifs
      · rfl
      · rw [ih, hpass sy h]

lemma cntS_sound (hok : gensOk n gens = true) {sy : List (List (ℕ × ℕ))} (hsy : ∀ w ∈ sy, symOk n gens w = true)
    (path : Bool) (piv : ℕ → ℕ) (k S0 : ℕ) (m : Memo) (hm : Inv hok m) {v m'}
    (h : cntS path (prepSym n sy) (mkTab n gens) piv k S0 m = some (v, m')) :
    v = (sys n gens hok).N (toSet n S0) ∧ Inv hok m' := by
  classical
  induction k generalizing S0 m v m' with
  | zero => simp [cntS] at h
  | succ k ih =>
    unfold cntS at h
    split_ifs at h with h0
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨?_, hm⟩
      have : toSet n S0 = ∅ := by subst h0; simp [toSet]
      rw [this, ImpSys.N_empty]
    · simp only at h
      rw [← N_red hok hsy path S0]
      generalize red path (prepSym n sy) S0 = S at h ⊢
      split at h
      · next v0 hv =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨hm S _ hv, hm⟩
      · split_ifs at h with hp
        split at h
        · next r hr =>
          obtain ⟨hx, hr'⟩ : ∃ hx : piv S < 2^n, mkRow n (acts n gens) (piv S) = some r := by
            simp only [mkTab, Array.getElem?_map, Option.map_eq_some_iff] at hr
            obtain ⟨a, ha, hr⟩ := hr
            obtain ⟨hlt, ha⟩ := Array.getElem?_eq_some_iff.1 ha
            simp only [Array.size_range] at hlt
            simp only [Array.getElem_range] at ha
            subst ha
            exact ⟨hlt, hr⟩
          obtain ⟨s1, s0, b1, b0⟩ := mkRow_spec hok hx hr'
          have hmem : (⟨piv S, hx⟩ : Fin (2^n)) ∈ toSet n S := by simp [toSet, hp]
          have hbr := ImpSys.card_branch (I := sys n gens hok) hmem
          split at h
          · simp at h
          · next v1 m1 h1 =>
            split at h
            · simp at h
            · next v0 m0 h2 =>
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              have e1 : v1 = (if (sys n gens hok).imp (⟨piv S, hx⟩, true) (⟨piv S, hx⟩, false) then 0
                  else (sys n gens hok).N (toSet n S \ (sys n gens hok).R ⟨piv S, hx⟩ true)) ∧ Inv hok m1 := by
                by_cases hb : r.bad1 = true
                · rw [if_pos hb] at h1
                  simp only [Option.some.injEq, Prod.mk.injEq] at h1
                  rw [if_pos (b1.1 hb)]
                  exact ⟨h1.1.symm, h1.2 ▸ hm⟩
                · rw [if_neg hb] at h1
                  rw [if_neg (fun h => hb (b1.2 h)), ← toSet_diffM hok S r.r1 _ _ s1]
                  exact ih _ _ hm h1
              have e0 : v0 = (if (sys n gens hok).imp (⟨piv S, hx⟩, false) (⟨piv S, hx⟩, true) then 0
                  else (sys n gens hok).N (toSet n S \ (sys n gens hok).R ⟨piv S, hx⟩ false)) ∧ Inv hok m0 := by
                by_cases hb : r.bad0 = true
                · rw [if_pos hb] at h2
                  simp only [Option.some.injEq, Prod.mk.injEq] at h2
                  rw [if_pos (b0.1 hb)]
                  exact ⟨h2.1.symm, h2.2 ▸ e1.2⟩
                · rw [if_neg hb] at h2
                  rw [if_neg (fun h => hb (b0.2 h)), ← toSet_diffM hok S r.r0 _ _ s0]
                  exact ih _ _ e1.2 h2
              have hv : v1 + v0 = (sys n gens hok).N (toSet n S) := by rw [hbr, ← e1.1, ← e0.1]
              refine ⟨hv, fun S' v' h' => ?_⟩
              rw [Std.HashMap.getElem?_insert] at h'
              split_ifs at h' with hS
              · simp only [beq_iff_eq] at hS
                subst hS
                simp only [Option.some.injEq] at h'
                rw [← h', hv]
              · exact e0.2 S' v' h'
        · simp at h

/-- **Certified fixed-point count, up to symmetry.** -/
theorem card_fixed_sym {sy : List (List (ℕ × ℕ))} {piv : ℕ → ℕ} {path : Bool} {v : ℕ}
    (h : countSym n gens sy piv path = some v) :
    Nat.card {f : D n // ∀ g ∈ gens, gEl n g • f = f} = v := by
  unfold countSym at h
  split_ifs at h with h1
  rw [Bool.and_eq_true, List.all_eq_true] at h1
  obtain ⟨hok, hsy⟩ := h1
  rw [Option.map_eq_some_iff] at h
  obtain ⟨⟨v', m'⟩, h, rfl⟩ := h
  have := (cntS_sound hok hsy path piv _ _ _ (fun S v h => by simp at h) h).1
  simp only at this ⊢
  rw [← N_univ hok, this]
  congr 1
  ext x
  simp [toSet, testBit_fullM]

end Dedekind
