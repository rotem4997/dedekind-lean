import Dedekind.PairLink
import DedekindMore.Wreath

/-!
# The dihedral group of the square on two pairs of variables, with a twist on the other six
-/

namespace Dedekind.Collapse

open Finset Dedekind.Gram Dedekind.Grid Dedekind.Fold

section
variable {L : Type*} [Lattice L]

/-- each swap acts as `σ` on the values, and the exchange of the two pairs does nothing -/
def TwR (σ : L → L) (g : (Fin 4 → Bool) →o L) : Prop := (∀ p q r s, g (vt q p r s) = σ (g (vt p q r s))) ∧
  (∀ p q r s, g (vt p q s r) = σ (g (vt p q r s))) ∧ ∀ p q r s, g (vt r s p q) = g (vt p q r s)

/-- the values -/
def rv (σ : L → L) (x p a m s y : L) : Bool → Bool → Bool → Bool → L
  | false, false, false, false => x
  | true, false, false, false => p
  | false, true, false, false => p
  | false, false, true, false => p
  | false, false, false, true => p
  | true, true, false, false => a
  | false, false, true, true => a
  | true, false, true, false => m
  | false, true, false, true => m
  | true, false, false, true => σ m
  | false, true, true, false => σ m
  | true, true, true, false => s
  | true, true, false, true => s
  | true, false, true, true => s
  | false, true, true, true => s
  | true, true, true, true => y

lemma rv_mono (σ : L ≃o L) {x p a m s y : L} (h1 : x ≤ p) (h2 : p ≤ (m ⊓ σ m) ⊓ a) (h3 : (m ⊔ σ m) ⊔ a ≤ s) (h4 : s ≤ y)
    (p₁ q r s₁ p' q' r' s' : Bool) (hp : p₁ ≤ p') (hq : q ≤ q') (hr : r ≤ r') (hs : s₁ ≤ s') :
    rv σ x p a m s y p₁ q r s₁ ≤ rv σ x p a m s y p' q' r' s' := by
  obtain ⟨b2, b1⟩ := le_inf_iff.1 h2
  obtain ⟨b3, b4⟩ := le_inf_iff.1 b2
  obtain ⟨c2, c1⟩ := sup_le_iff.1 h3
  obtain ⟨c3, c4⟩ := sup_le_iff.1 c2
  have e1 := h1.trans b1
  have e2 := h1.trans b3
  have e3 := h1.trans b4
  have e4 := e1.trans c1
  have e6 := e4.trans h4
  have f1 := b1.trans c1
  have f3 := f1.trans h4
  have g1 := c1.trans h4
  have g2 := c3.trans h4
  have g3 := c4.trans h4
  clear h2 h3 b2 c2
  cases p₁ <;> cases p' <;> first | exact absurd hp (by decide) | skip
  all_goals cases q <;> cases q' <;> first | exact absurd hq (by decide) | skip
  all_goals cases r <;> cases r' <;> first | exact absurd hr (by decide) | skip
  all_goals cases s₁ <;> cases s' <;> first | exact absurd hs (by decide) | skip
  all_goals first | exact le_rfl | assumption

/-- the free data -/
def rSig (σ : L ≃o L) (hσ : ∀ x, σ (σ x) = x) : {g : (Fin 4 → Bool) →o L // TwR σ g} ≃ Σ a : {a : L // σ a = a}, Σ m : L,
    (Σ p : {p : L // σ p = p ∧ p ≤ (m ⊓ σ m) ⊓ a}, {x : L // σ x = x ∧ x ≤ p.1}) ×
    (Σ s : {s : L // σ s = s ∧ (m ⊔ σ m) ⊔ a ≤ s}, {y : L // σ y = y ∧ s.1 ≤ y}) where
  toFun g :=
    have m := g.1.monotone
    have e1 : g.1 (vt true false false true) = σ (g.1 (vt true false true false)) := g.2.2.1 _ _ _ _
    ⟨⟨g.1 (vt true true false false), (g.2.1 true true false false).symm⟩, g.1 (vt true false true false),
      ⟨⟨g.1 (vt true false false false), (g.2.2.1 true false false false).symm,
          le_inf (le_inf (m (vt_le (by decide) (by decide) (by decide) (by decide)))
          (e1 ▸ m (vt_le (by decide) (by decide) (by decide) (by decide)))) (m (vt_le (by decide) (by decide) (by decide) (by decide)))⟩,
        ⟨g.1 (vt false false false false), (g.2.1 false false false false).symm,
          m (vt_le (by decide) (by decide) (by decide) (by decide))⟩⟩,
      ⟨⟨g.1 (vt true true true false), (g.2.1 true true true false).symm,
          sup_le (sup_le (m (vt_le (by decide) (by decide) (by decide) (by decide)))
          ((g.2.1 true false true false).symm.trans_le (m (vt_le (by decide) (by decide) (by decide) (by decide)))))
          (m (vt_le (by decide) (by decide) (by decide) (by decide)))⟩,
        ⟨g.1 (vt true true true true), (g.2.1 true true true true).symm,
          m (vt_le (by decide) (by decide) (by decide) (by decide))⟩⟩⟩
  invFun z := match z with
    | ⟨a, m, ⟨p, x⟩, ⟨s, y⟩⟩ => ⟨⟨fun t => rv σ x.1 p.1 a.1 m s.1 y.1 (t 0) (t 1) (t 2) (t 3),
        fun t t' h => rv_mono σ x.2.2 p.2.2 s.2.2 y.2.2 _ _ _ _ _ _ _ _ (h 0) (h 1) (h 2) (h 3)⟩, by
        have hx := x.2.1.symm
        have ha := a.2.symm
        have hy := y.2.1.symm
        have hp := p.2.1.symm
        have hs := s.2.1.symm
        have hm := (hσ m).symm
        refine ⟨?_, ?_, ?_⟩ <;> intro p q r s <;> cases p <;> cases q <;> cases r <;> cases s <;>
          first | rfl | exact hx | exact ha | exact hy | exact hp | exact hs | exact hm⟩
  left_inv g := by
    obtain ⟨g, h1, h2, h3⟩ := g
    have k1 : g (vt false true false false) = g (vt true false false false) :=
      (h1 true false false false).trans (h2 true false false false).symm
    have k2 : g (vt true true false true) = g (vt true true true false) :=
      (h2 true true true false).trans (h1 true true true false).symm
    apply Subtype.ext
    ext t
    show rv σ _ _ _ _ _ _ (t 0) (t 1) (t 2) (t 3) = g t
    conv_rhs => rw [← vt_eta t]
    cases t 0 <;> cases t 1 <;> cases t 2 <;> cases t 3 <;>
      first
      | rfl
      | exact k1.symm
      | exact k2.symm
      | exact (h1 _ _ _ _).symm
      | exact (h2 _ _ _ _).symm
      | exact (h3 _ _ _ _).symm
      | exact ((h3 _ _ _ _).trans k1).symm
      | exact ((h3 _ _ _ _).trans k2).symm
      | exact (((h1 _ _ _ _).trans (congrArg σ (h2 _ _ _ _))).trans (hσ _)).symm
  right_inv z := rfl

variable [Fintype L]

open Classical in
/-- `∑ p ≤ u, #{x ≤ p}`, for fixed `p` and `x` -/
noncomputable def HF (σ : L → L) (u : L) : ℕ :=
  ∑ p : L, if p ≤ u then (if σ p = p then ∑ x : L, if x ≤ p then (if σ x = x then 1 else 0) else 0 else 0) else 0

lemma HF_iso (ρ : L ≃o L) {σ : L → L} (hc : ∀ x, σ (ρ x) = ρ (σ x)) (u : L) : HF σ (ρ u) = HF σ u := by
  classical
  have h : ∀ x, σ (ρ x) = ρ x ↔ σ x = x := fun x => by rw [hc, ρ.injective.eq_iff]
  unfold HF
  rw [← ρ.toEquiv.sum_comp]
  refine sum_congr rfl fun p _ => if_congr ρ.le_iff_le (if_congr (h p) ?_ rfl) rfl
  rw [← ρ.toEquiv.sum_comp]
  exact sum_congr rfl fun x _ => if_congr ρ.le_iff_le (if_congr (h x) rfl rfl) rfl

/-- the term of the middle value `c` -/
noncomputable def RR (σ : L → L) (c : L) : ℕ := ∑ m : L, HF σ ((m ⊓ σ m) ⊓ c) *
  HF (L := Lᵒᵈ) (fun x => OrderDual.toDual (σ (OrderDual.ofDual x))) (OrderDual.toDual ((m ⊔ σ m) ⊔ c))

open Classical in
theorem count_wreath (σ : L ≃o L) (hσ : ∀ x, σ (σ x) = x) :
    Nat.card {g : (Fin 4 → Bool) →o L // TwR σ g} = ∑ c : L, (if σ c = c then RR σ c else 0) := by
  rw [Nat.card_congr (rSig σ hσ), Nat.card_sigma, ← sum_sub (fun c => σ c = c) (RR σ)]
  refine sum_congr rfl fun c _ => ?_
  rw [Nat.card_sigma]
  refine sum_congr rfl fun a _ => ?_
  rw [Nat.card_prod, Nat.card_sigma, Nat.card_sigma]
  have ite2 : ∀ (P Q : Prop) (n : ℕ), (if P ∧ Q then n else 0) = if Q then (if P then n else 0) else 0 := by
    intro P Q n; by_cases h1 : P <;> by_cases h2 : Q <;> simp [h1, h2]
  have h1 : ∀ p : L, Nat.card {x : L // σ x = x ∧ x ≤ p} = ∑ x : L, if x ≤ p then (if σ x = x then 1 else 0) else 0 :=
    fun p => by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype, card_filter]
      exact sum_congr rfl fun x _ => ite2 _ _ _
  have h2 : ∀ s : L, Nat.card {y : L // σ y = y ∧ s ≤ y} = ∑ y : L, if s ≤ y then (if σ y = y then 1 else 0) else 0 :=
    fun p => by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype, card_filter]
      exact sum_congr rfl fun x _ => ite2 _ _ _
  simp only [h1, h2]
  congr 1
  · rw [sum_sub (fun p => σ p = p ∧ p ≤ (a ⊓ σ a) ⊓ c.1) (fun p => ∑ x : L, if x ≤ p then (if σ x = x then 1 else 0) else 0)]
    exact sum_congr rfl fun p _ => ite2 _ _ _
  · rw [sum_sub (fun s => σ s = s ∧ (a ⊔ σ a) ⊔ c.1 ≤ s) (fun s => ∑ y : L, if s ≤ y then (if σ y = y then 1 else 0) else 0)]
    exact sum_congr rfl fun p _ => ite2 _ _ _

lemma RR_iso (ρ : L ≃o L) {σ : L → L} (hc : ∀ x, σ (ρ x) = ρ (σ x)) (c : L) : RR σ (ρ c) = RR σ c := by
  unfold RR
  rw [← ρ.toEquiv.sum_comp]
  refine sum_congr rfl fun a _ => ?_
  show HF σ ((ρ a ⊓ σ (ρ a)) ⊓ ρ c) * HF (L := Lᵒᵈ) _ (OrderDual.toDual ((ρ a ⊔ σ (ρ a)) ⊔ ρ c)) = _
  rw [hc, ← map_inf, ← map_inf, ← map_sup, ← map_sup, HF_iso ρ hc]
  congr 1
  exact HF_iso (L := Lᵒᵈ) ρ.dual (σ := fun x => OrderDual.toDual (σ (OrderDual.ofDual x)))
    (fun x => congrArg OrderDual.toDual (hc (OrderDual.ofDual x))) (OrderDual.toDual ((a ⊔ σ a) ⊔ c))

end

section
variable {L : Type*} [Lattice L] [Fintype L] {D : Array UInt64} {H : Array ℕ} {ψ : ℕ → ℕ → L}

lemma tabHF {b : Bool} (R : PRep b D H ψ) {s : Array ℕ} (hst : stepsOk b D s = true) {σ : L → L} {Fx : Array ByteArray}
    {fx : ℕ → ℕ → Prop}
    (hF : ∀ j < D.size, ∀ i < D.size, bget Fx[j]! i = @ite _ (val6 D i j = true ∧ fx i j) (Classical.propDecidable _) 1 0)
    (hf : ∀ i < D.size, ∀ j < D.size, val6 D i j = true → (fx i j ↔ σ (ψ i j) = ψ i j))
    {i j : ℕ} (hi : i < D.size) (hj : j < D.size) (hv : val6 D i j = true) :
    bget (zetaS D.size s (maskF D Fx (zetaS D.size s Fx)))[j]! i ≡ HF σ (ψ i j) [MOD 256] := by
  classical
  have h1 : ∀ j < D.size, ∀ i < D.size, bget Fx[j]! i ≡
      (if val6 D i j = true then (fun z => if σ z = z then 1 else 0) (ψ i j) else 0) [MOD 256] := by
    intro j hj i hi
    rw [hF j hj i hi]
    by_cases h : val6 D i j = true
    · simp only [h, true_and, if_true, hf i hi j hj h]; congr
    · simp only [h]; simp; rfl
  have h2 : ∀ j < D.size, ∀ i < D.size, bget (maskF D Fx (zetaS D.size s Fx))[j]! i ≡
      (if val6 D i j = true then (fun p => if σ p = p then ∑ x : L, if x ≤ p then (if σ x = x then 1 else 0) else 0 else 0) (ψ i j)
        else 0) [MOD 256] := by
    intro j hj i hi
    unfold maskF
    rw [parr_get _ hj]
    simp only
    rw [bget_brow _ hi]
    refine (Nat.mod_modEq _ _).trans ?_
    rw [hF j hj i hi]
    by_cases hv : val6 D i j = true
    · by_cases h : fx i j
      · have h' := (hf i hi j hj hv).1 h
        simp only [hv, h, h', and_self, if_true, beq_self_eq_true]
        exact (zetaS_get hst h1 hi hj).trans (congrArg (· % 256) (R.below (fun z => if σ z = z then 1 else 0) hi hj hv))
      · have h' := mt (hf i hi j hj hv).2 h
        simp [hv, h, h']; rfl
    · simp [hv]; rfl
  exact (zetaS_get hst h2 hi hj).trans (congrArg (· % 256)
    (R.below (fun p => if σ p = p then ∑ x : L, if x ≤ p then (if σ x = x then 1 else 0) else 0 else 0) hi hj hv))

lemma wrIn_modEq (R : PRep true D H ψ) (R' : PRep (L := Lᵒᵈ) false D H fun i j => OrderDual.toDual (ψ i j)) {σ : L → L}
    {sw : Array ℕ} (hs : ∀ i < D.size, sw[i]! < D.size)
    (hsv : ∀ i < D.size, ∀ j < D.size, val6 D i j = true → val6 D sw[i]! sw[j]! = true ∧ ψ sw[i]! sw[j]! = σ (ψ i j))
    {U V : Array ByteArray} (hU : ∀ i < D.size, ∀ j < D.size, val6 D i j = true → bget U[j]! i ≡ HF σ (ψ i j) [MOD 256])
    (hV : ∀ i < D.size, ∀ j < D.size, val6 D i j = true → bget V[j]! i ≡
      HF (L := Lᵒᵈ) (fun x => OrderDual.toDual (σ (OrderDual.ofDual x))) (OrderDual.toDual (ψ i j)) [MOD 256])
    {ci cj : ℕ} (hi : ci < D.size) (hj : cj < D.size) (hv : val6 D ci cj = true) :
    wrIn D H (Array.ofFn (n := D.size) fun t => posOf H (D[t.1]! &&& D[sw[t.1]!]!))
      (Array.ofFn (n := D.size) fun t => posOf H (D[t.1]! ||| D[sw[t.1]!]!)) (parr D.size (lst true D)) U V ci cj ≡
      RR σ (ψ ci cj) [MOD 256] := by
  unfold wrIn RR
  simp only
  generalize hlo : (Array.ofFn (n := D.size) fun t => posOf H (D[t.1]! &&& D[sw[t.1]!]!)) = lo
  generalize hhi : (Array.ofFn (n := D.size) fun t => posOf H (D[t.1]! ||| D[sw[t.1]!]!)) = hi'
  have lo_get : ∀ t < D.size, lo[t]! = posOf H (D[t]! &&& D[sw[t]!]!) := fun t ht => by rw [← hlo, ofFn_get _ ht]
  have hi_get : ∀ t < D.size, hi'[t]! = posOf H (D[t]! ||| D[sw[t]!]!) := fun t ht => by rw [← hhi, ofFn_get _ ht]
  rw [sumTo_eq, R.sum]
  refine sum_modEq fun j hj' => ?_
  have hj' := mem_range.1 hj'
  rw [triLoop_eq, zero_add, parr_get _ hj', ofFn_get _ hj', ofFn_get _ hj']
  simp only [zero_add]
  rw [lst_sum (b := true) j fun i => bget U[posOf H (D[lo[j]!]! &&& D[cj]!)]!
      (Array.ofFn (n := D.size) fun t => posOf H (D[lo[t.1]!]! &&& D[ci]!))[i]! *
    bget V[posOf H (D[hi'[j]!]! ||| D[cj]!)]! (Array.ofFn (n := D.size) fun t => posOf H (D[hi'[t.1]!]! ||| D[ci]!))[i]!]
  refine sum_modEq fun i hi'' => ?_
  have hi'' := mem_range.1 hi''
  show (if val6 D i j = true then _ else 0) ≡ _ [MOD 256]
  split_ifs with h
  · rw [ofFn_get _ hi'', ofFn_get _ hi'']
    simp only
    obtain ⟨s1, s2⟩ := hsv i hi'' j hj' h
    obtain ⟨a1, a2, a3, a4⟩ := R.op i hi'' j hj' _ (hs i hi'') _ (hs j hj') h s1
    obtain ⟨b1, b2, b3, b4⟩ := R'.op i hi'' j hj' _ (hs i hi'') _ (hs j hj') h s1
    rw [lo_get i hi'', lo_get j hj', hi_get i hi'', hi_get j hj']
    obtain ⟨c1, c2, c3, c4⟩ := R.op _ a1 _ a2 ci hi cj hj a3 hv
    obtain ⟨d1, d2, d3, d4⟩ := R'.op _ b1 _ b2 ci hi cj hj b3 hv
    have e1 := hU _ c1 _ c2 c3
    have e2 := hV _ d1 _ d2 d3
    rw [c4, a4, s2] at e1
    rw [d4, b4, s2] at e2
    exact e1.mul e2
  · rfl

end

/-- each swap comes with `w`; the third generator exchanges the two pairs -/
def wrGens (w : Word) : Gens := ((6, 7) :: w, false) :: ((8, 9) :: w, false) :: ([(6, 8), (7, 9)], false) :: wg []

lemma card_wrGens {w : Word} (hw : WOk 6 w) (hi : ∀ v : Fin 6 → Bool, (v ∘ wPerm 6 w) ∘ wPerm 6 w = v) :
    Nat.card {f : Dedekind.D 10 // ∀ g ∈ wrGens w, gEl 10 g • f = f} =
      Nat.card {g : (Fin 4 → Bool) →o Lw [] // TwR (isoW w hi) g} := by
  have flip : ∀ a b : Lw [], (∀ v, a.1 (v ∘ wPerm 6 w) = b.1 v) ↔ a = isoW w hi b := by
    intro a b
    constructor
    · refine fun h => Subtype.ext (OrderHom.ext _ _ (funext fun v => ?_))
      show a.1 v = b.1 (v ∘ wPerm 6 w)
      rw [← h, hi]
    · rintro rfl v
      show b.1 ((v ∘ wPerm 6 w) ∘ wPerm 6 w) = b.1 v
      rw [hi]
  have ok : ∀ t : ℕ × ℕ, t.1 < 10 → t.2 < 10 → WOk 10 (t :: w) := by
    intro t h1 h2 t' ht
    simp only [List.mem_cons] at ht
    rcases ht with rfl | ht
    · exact ⟨h1, h2⟩
    · exact wok10 hw t' ht
  have e : ∀ (t : ℕ × ℕ) (x : Fin 10 → Bool), x ∘ wPerm 10 (t :: w) = (x ∘ wPerm 10 [t]) ∘ wPerm 10 w := by
    intro t x
    have : wPerm 10 (t :: w) = wPerm 10 [t] * wPerm 10 w := by simp [wPerm]
    rw [this]; rfl
  have h1 : ∀ f : Dedekind.D 10, gEl 10 ((6, 7) :: w, false) • f = f ↔
      ∀ p q r s v, splitEquiv 6 f (vt q p r s) (v ∘ wPerm 6 w) = splitEquiv 6 f (vt p q r s) v := by
    intro f
    rw [fix_word (ok _ (by decide) (by decide)), app_all]
    simp only [e, swap67, app_perm hw]
    exact ⟨fun h p q r s v => h v p q r s, fun h v p q r s => h p q r s v⟩
  have h2 : ∀ f : Dedekind.D 10, gEl 10 ((8, 9) :: w, false) • f = f ↔
      ∀ p q r s v, splitEquiv 6 f (vt p q s r) (v ∘ wPerm 6 w) = splitEquiv 6 f (vt p q r s) v := by
    intro f
    rw [fix_word (ok _ (by decide) (by decide)), app_all]
    simp only [e, swap89, app_perm hw]
    exact ⟨fun h p q r s v => h v p q r s, fun h v p q r s => h p q r s v⟩
  have h3 : ∀ f : Dedekind.D 10, gEl 10 ([(6, 8), (7, 9)], false) • f = f ↔
      ∀ p q r s, splitEquiv 6 f (vt r s p q) = splitEquiv 6 f (vt p q r s) := by
    intro f
    rw [fix_word (by intro t ht; simp at ht; rcases ht with rfl | rfl <;> decide), app_all]
    simp only [swapPairs]
    exact ⟨fun h p q r s => OrderHom.ext _ _ (funext fun v => h v p q r s),
      fun h v p q r s => congrArg (fun k : E 6 => k v) (h p q r s)⟩
  have hfix : ∀ f : Dedekind.D 10, (∀ g ∈ wrGens w, gEl 10 g • f = f) ↔
      ∃ hg : ∀ u, splitEquiv 6 f u ∈ Lw [], TwR (isoW w hi) (liftA (Lw []) ⟨splitEquiv 6 f, hg⟩) := by
    intro f
    unfold wrGens
    rw [List.forall_mem_cons, List.forall_mem_cons, List.forall_mem_cons, h1, h2, h3, fix_wg (by simp)]
    constructor
    · rintro ⟨h4, h5, h6, h7⟩
      exact ⟨h7, fun p q r s => (flip ⟨_, h7 _⟩ ⟨_, h7 _⟩).1 (h4 p q r s),
        fun p q r s => (flip ⟨_, h7 _⟩ ⟨_, h7 _⟩).1 (h5 p q r s), fun p q r s => Subtype.ext (h6 p q r s)⟩
    · rintro ⟨h7, h4, h5, h6⟩
      exact ⟨fun p q r s => (flip ⟨_, h7 _⟩ ⟨_, h7 _⟩).2 (h4 p q r s),
        fun p q r s => (flip ⟨_, h7 _⟩ ⟨_, h7 _⟩).2 (h5 p q r s), fun p q r s => congrArg Subtype.val (h6 p q r s), h7⟩
  exact Nat.card_congr
    (((splitEquiv 6).subtypeEquiv (q := fun k => ∃ hg : ∀ u, k u ∈ Lw [], TwR (isoW w hi) (liftA (Lw []) ⟨k, hg⟩)) hfix).trans
      ((Equiv.subtypeSubtypeEquivSubtypeExists _ (fun k => TwR (isoW w hi) (liftA (Lw []) k))).symm.trans
        ((liftA (Lw [])).subtypeEquiv fun _ => Iff.rfl)))

set_option maxHeartbeats 1000000 in
/-- **The dihedral group with a twist, modulo 256.** -/
theorem card_wreath {w : Word} {sy : List Word} {N N6 v : ℕ} (h : wreath w sy N N6 = some v)
    (hN : Nat.card {f : Dedekind.D 6 // ∀ g ∈ wg [], gEl 6 g • f = f} = N6) :
    Nat.card {f : Dedekind.D 10 // ∀ g ∈ wrGens w, gEl 10 g • f = f} ≡ v [MOD 256] := by
  classical
  unfold wreath at h
  simp only at h
  generalize mkD5 = D at h
  generalize mkH D = H at h
  generalize mkRedF D.size (sy.map (act5 D H)) = Rd at h
  generalize revSt (mkSteps D H) = su at h
  generalize mkSteps D H = st at h
  generalize act5 D H w = sw at h
  split_ifs at h with hl
  simp only [Bool.and_eq_true] at hl
  obtain ⟨⟨⟨⟨⟨⟨⟨hp, hw⟩, hi⟩, hy⟩, hR⟩, hst⟩, hsu⟩, hsw⟩ := hl
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at hi hy
  simp only [Option.some.injEq] at h
  rw [wordOk_iff] at hw
  have hinv := invol hw hi
  have hs := (pairOk_spec hp).1
  rw [card_wrGens hw hinv, count_wreath (isoW w hinv) (fun z => (isoW w hinv).left_inv z), ← h]
  have R := prep hp hN
  have R' := prep' hp hN
  have m1 : Monotone (isoW w hinv) := (isoW w hinv).monotone
  have hf : ∀ i < D.size, ∀ j < D.size, val6 D i j = true → (fix6 D w i j = true ↔ isoW w hinv (ψ6 D i j) = ψ6 D i j) :=
    fun i hi j hj hv => fix6_iff hp hw hinv (hs ▸ hi) (hs ▸ hj) hv
  have hfd : ∀ i < D.size, ∀ j < D.size, val6 D i j = true → (fix6 D w i j = true ↔
      (fun x => OrderDual.toDual (isoW w hinv (OrderDual.ofDual x))) (OrderDual.toDual (ψ6 D i j)) = OrderDual.toDual (ψ6 D i j)) :=
    fun i hi j hj hv => hf i hi j hj hv
  have hF : ∀ j < D.size, ∀ i < D.size, bget (fixT D w)[j]! i =
      @ite _ (val6 D i j = true ∧ fix6 D w i j = true) (Classical.propDecidable _) 1 0 := by
    intro j hj i hi
    unfold fixT
    rw [parr_get _ hj, bget_brow _ hi]
    simp only [Bool.and_eq_true]
    split_ifs <;> rfl
  obtain ⟨w1, w2, ρw, -, w4, w5⟩ := act5_spec hp hsw hinv hw
  have hsz : ∀ i < D.size, sw[i]! < D.size := fun i hi => hs ▸ w1 i (hs ▸ hi)
  have hsv : ∀ i < D.size, ∀ j < D.size, val6 D i j = true → val6 D sw[i]! sw[j]! = true ∧
      ψ6 D sw[i]! sw[j]! = isoW w hinv (ψ6 D i j) := by
    intro i hi j hj hv
    refine ⟨by rw [w2 i (hs ▸ hi) j (hs ▸ hj), hv], ?_⟩
    rw [w4 i (hs ▸ hi) j (hs ▸ hj) hv]
    exact Subtype.ext (w5 _)
  refine Nat.ModEq.trans (Nat.ModEq.symm ?_) (Nat.mod_modEq _ _).symm
  refine (pairSum_modEq (G := fun i j => RR (isoW w hinv) (ψ6 D i j)) hR hF ?_ ?_ ?_).trans (congrArg (· % 256) ?_)
  · intro s hs' i hi
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hs'
    rw [hs] at hi ⊢
    exact (act5_spec hp (hy u hu) hinv hw).1 i hi
  · intro s hs' i hi j hj
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hs'
    obtain ⟨k1, k2, ρ, k3, k4, -⟩ := act5_spec hp (hy u hu) hinv hw
    rw [hs] at hi hj
    constructor
    · rw [k2 i hi j hj]
      refine and_congr_right fun hv => ?_
      rw [fix6_iff hp hw hinv hi hj hv, fix6_iff hp hw hinv (k1 i hi) (k1 j hj) (by rw [k2 i hi j hj, hv]), k4 i hi j hj hv, k3,
        ρ.injective.eq_iff]
    · rintro ⟨hv, -⟩
      show RR _ (ψ6 D _ _) = RR _ (ψ6 D i j)
      rw [k4 i hi j hj hv, RR_iso ρ k3]
  · rintro i hi j hj ⟨hv, -⟩
    exact wrIn_modEq R R' (σ := isoW w hinv) hsz hsv (fun i hi j hj hv => tabHF R hst hF hf hi hj hv)
      (fun i hi j hj hv => tabHF R' hsu (σ := fun x => OrderDual.toDual (isoW w hinv (OrderDual.ofDual x)))
        hF hfd hi hj hv) hi hj hv
  · refine Eq.trans ?_ (R.sum fun c => @ite _ (isoW w hinv c = c) (Classical.propDecidable _) (RR (isoW w hinv) c) 0).symm
    refine sum_congr rfl fun j hj => sum_congr rfl fun i hi => ?_
    by_cases hv : val6 D i j = true
    · simp only [hv, true_and, if_true, hf i (mem_range.1 hi) j (mem_range.1 hj) hv]
      congr
    · simp [hv]

theorem card_wreath128 {w : Word} {sy : List Word} {N N6 v : ℕ} (h : (wreath w sy N N6).map (· % 128) = some v)
    (hN : Nat.card {f : Dedekind.D 6 // ∀ g ∈ wg [], gEl 6 g • f = f} = N6) :
    Nat.card {f : Dedekind.D 10 // ∀ g ∈ wrGens w, gEl 10 g • f = f} ≡ v [MOD 128] := by
  obtain ⟨u, h1, rfl⟩ := Option.map_eq_some_iff.1 h
  exact ((card_wreath h1 hN).of_dvd (by norm_num)).trans (Nat.mod_modEq _ _).symm

end Dedekind.Collapse
