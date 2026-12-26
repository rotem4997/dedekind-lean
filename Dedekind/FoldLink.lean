import Dedekind.FoldSum
import Dedekind.Compress
import Dedekind.Regen
import Dedekind.Lat4

/-!
# Fixed points of groups that contain two disjoint swaps, by sums over a lattice of functions of six variables
-/

namespace Dedekind.Collapse

open Finset Dedekind.Gram Dedekind.Grid Dedekind.Fold

/-! ### Twisted maps from `[3]²` -/

section
variable {L : Type*} [Lattice L]

/-- the exchange of the two pairs of variables acts as `σ` on the values -/
def Tw (σ : L → L) (g : (Fin 4 → Bool) →o L) : Prop := ∀ p q r s, g (vt r s p q) = σ (g (vt p q r s))

def TwV (σ : L → L) (v : V9 L) : Prop :=
  v.b = σ v.a ∧ σ v.c = v.c ∧ v.q.1 = σ v.p.1 ∧ σ v.x.1 = v.x.1 ∧ v.t.1 = σ v.s.1 ∧ σ v.y.1 = v.y.1

lemma tw_iff {σ : L → L} (hσ : ∀ x, σ (σ x) = x) (g : {g : (Fin 4 → Bool) →o L // Inv4 g}) :
    Tw σ g.1 ↔ TwV σ (gridEquiv g) := by
  constructor
  · intro h
    refine ⟨h true true false false, ?_, h true false false false, (h false false false false).symm,
      h true true true false, (h true true true true).symm⟩
    exact (h true false true false).symm
  · intro h
    obtain ⟨v, rfl⟩ := gridEquiv.symm.surjective g
    rw [Equiv.apply_symm_apply] at h
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
    intro p q r s
    show v.val r s p q = σ (v.val p q r s)
    cases p <;> cases q <;> cases r <;> cases s <;> simp only [V9.val, h1, h2, h3, h4, h5, h6, hσ]

/-- the free data of a twisted map -/
def twSig (σ : L ≃o L) (hσ : ∀ x, σ (σ x) = x) : {v : V9 L // TwV σ v} ≃ Σ c : {c : L // σ c = c}, Σ a : L,
    (Σ p : {p : L // p ≤ a ⊓ c}, {x : L // σ x = x ∧ x ≤ p.1 ⊓ σ p}) ×
    (Σ s : {s : L // a ⊔ c ≤ s}, {y : L // σ y = y ∧ s.1 ⊔ σ s ≤ y}) where
  toFun v := ⟨⟨v.1.c, v.2.2.1⟩, v.1.a, ⟨v.1.p, v.1.x, v.2.2.2.2.1, 
      v.1.x.2.trans_eq (congrArg (v.1.p.1 ⊓ ·) v.2.2.2.1)⟩, ⟨v.1.s, v.1.y, v.2.2.2.2.2.2, 
      (congrArg (v.1.s.1 ⊔ ·) v.2.2.2.2.2.1).symm.le.trans v.1.y.2⟩⟩
  invFun z := match z with
    | ⟨c, a, ⟨p, x⟩, ⟨s, y⟩⟩ => ⟨{
        a := a, b := σ a, c := c.1, p := p
        q := ⟨σ p.1, by
          have h := le_inf_iff.1 p.2
          exact le_inf (σ.monotone h.1) (by have := σ.monotone h.2; rwa [c.2] at this)⟩
        x := ⟨x.1, x.2.2⟩
        s := s
        t := ⟨σ s.1, by
          have h := sup_le_iff.1 s.2
          exact sup_le (σ.monotone h.1) (by have := σ.monotone h.2; rwa [c.2] at this)⟩
        y := ⟨y.1, y.2.2⟩ }, rfl, c.2, rfl, x.2.1, rfl, y.2.1⟩
  left_inv v := by
    obtain ⟨⟨a, b, c, p, ⟨q, hq⟩, x, s, ⟨t, ht⟩, y⟩, h1, h2, h3, h4, h5, h6⟩ := v
    simp only at h1 h2 h3 h4 h5 h6
    subst h1 h3 h5
    rfl
  right_inv z := rfl

end

open Classical in
/-- **Twisted maps from `[3]²`.** -/
theorem count_twist {L : Type*} [Lattice L] [Fintype L] (σ : L ≃o L) (hσ : ∀ x, σ (σ x) = x) :
    Nat.card {g : (Fin 4 → Bool) →o L // Inv4 g ∧ Tw σ g} =
      ∑ c : L, (if σ c = c then ∑ a : L, HH σ (a ⊓ c) *
        HH (L := Lᵒᵈ) (fun x => OrderDual.toDual (σ (OrderDual.ofDual x))) (OrderDual.toDual (a ⊔ c)) else 0) := by
  have e1 : {g : (Fin 4 → Bool) →o L // Inv4 g ∧ Tw σ g} ≃ {v : V9 L // TwV σ v} :=
    (Equiv.subtypeSubtypeEquivSubtypeInter _ _).symm.trans (gridEquiv.subtypeEquiv fun g => tw_iff hσ g)
  rw [Nat.card_congr (e1.trans (twSig σ hσ)), Nat.card_sigma,
    sum_sub (fun c => σ c = c) (fun c => Nat.card (Σ a : L,
      (Σ p : {p : L // p ≤ a ⊓ c}, {x : L // σ x = x ∧ x ≤ p.1 ⊓ σ p}) ×
      (Σ s : {s : L // a ⊔ c ≤ s}, {y : L // σ y = y ∧ s.1 ⊔ σ s ≤ y})))]
  refine sum_congr rfl fun c _ => ?_
  split_ifs
  · rw [Nat.card_sigma]
    refine sum_congr rfl fun a _ => ?_
    rw [Nat.card_prod, Nat.card_sigma, Nat.card_sigma]
    have h1 : ∀ p : L, Nat.card {x : L // σ x = x ∧ x ≤ p ⊓ σ p} = ∑ x : L, if σ x = x ∧ x ≤ p ⊓ σ p then 1 else 0 :=
      fun p => by rw [Nat.card_eq_fintype_card, Fintype.card_subtype, card_filter]
    have h2 : ∀ s : L, Nat.card {y : L // σ y = y ∧ s ⊔ σ s ≤ y} = ∑ y : L, if σ y = y ∧ s ⊔ σ s ≤ y then 1 else 0 :=
      fun p => by rw [Nat.card_eq_fintype_card, Fintype.card_subtype, card_filter]
    simp only [h1, h2]
    congr 1
    · exact sum_sub (fun p => p ≤ a ⊓ c) (fun p => ∑ x : L, if σ x = x ∧ x ≤ p ⊓ σ p then 1 else 0)
    · exact sum_sub (fun s => a ⊔ c ≤ s) (fun s => ∑ y : L, if σ y = y ∧ s ⊔ σ s ≤ y then 1 else 0)
  · rfl

/-! ### The masks -/

lemma pt_eq (m : UInt64) {x : ℕ} (hx : x < 64) : pt m x = m.toNat.testBit x := by
  unfold pt
  have h1 : (x.toUInt64).toNat = x := by
    show (UInt64.ofNat x).toNat = x
    rw [UInt64.toNat_ofNat']; omega
  rw [Bool.eq_iff_iff, beq_iff_eq, ← UInt64.toNat_inj]
  simp only [UInt64.toNat_and, UInt64.toNat_shiftRight, h1]
  rw [Nat.mod_eq_of_lt hx, Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow]
  simp

lemma mask_ext {m m' : UInt64} (h : ∀ x < 64, pt m x = pt m' x) : m = m' := by
  rw [← UInt64.toNat_inj]
  apply Nat.eq_of_testBit_eq
  intro x
  by_cases hx : x < 64
  · rw [← pt_eq m hx, ← pt_eq m' hx, h x hx]
  · have : 2^64 ≤ 2^x := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le m.toNat_lt this), Nat.testBit_lt_two_pow (lt_of_lt_of_le m'.toNat_lt this)]

lemma pt_and (m m' : UInt64) {x : ℕ} (hx : x < 64) : pt (m &&& m') x = (pt m x && pt m' x) := by
  rw [pt_eq _ hx, pt_eq _ hx, pt_eq _ hx, UInt64.toNat_and, Nat.testBit_and]

lemma pt_or (m m' : UInt64) {x : ℕ} (hx : x < 64) : pt (m ||| m') x = (pt m x || pt m' x) := by
  rw [pt_eq _ hx, pt_eq _ hx, pt_eq _ hx, UInt64.toNat_or, Nat.testBit_or]

/-- number of a point of the 6-cube -/
noncomputable def enc (v : Fin 6 → Bool) : ℕ := ((decEquiv 6).symm v).1

lemma enc_lt (v) : enc v < 64 := ((decEquiv 6).symm v).2
lemma dec_enc (v) : dec 6 (enc v) = v := (decEquiv 6).apply_symm_apply v
lemma enc_dec {x : ℕ} (hx : x < 64) : enc (dec 6 x) = x :=
  congrArg Fin.val ((decEquiv 6).symm_apply_apply ⟨x, hx⟩)

lemma enc_perm {w : Word} (hw : WOk 6 w) (v : Fin 6 → Bool) : enc (v ∘ wPerm 6 w) = wP w (enc v) := by
  conv_lhs => rw [← dec_enc v, ← dec_wP hw]
  exact enc_dec (wP_lt (n := 6) hw (enc_lt v))

/-- the monotone functions of six variables invariant under the words `ws` -/
def Lw (ws : List Word) : Sublattice (E 6) where
  carrier := {f | ∀ w ∈ ws, ∀ v, f (v ∘ wPerm 6 w) = f v}
  supClosed' f hf g hg w hw v := by
    show f (v ∘ wPerm 6 w) ⊔ g (v ∘ wPerm 6 w) = f v ⊔ g v
    rw [hf w hw v, hg w hw v]
  infClosed' f hf g hg w hw v := by
    show f (v ∘ wPerm 6 w) ⊓ g (v ∘ wPerm 6 w) = f v ⊓ g v
    rw [hf w hw v, hg w hw v]

noncomputable instance (ws : List Word) : Fintype (Lw ws) := by
  classical exact Fintype.ofInjective _ Subtype.val_injective

/-- the words as generators without duality -/
def wg (ws : List Word) : Gens := ws.map fun w => (w, false)

/-- invariance under a word -/
lemma fix_word {n : ℕ} {w : Word} (hw : WOk n w) (f : D n) :
    gEl n (w, false) • f = f ↔ ∀ x, f.1 (x ∘ wPerm n w) = f.1 x := by
  rw [fix_iff hw]
  constructor
  · intro h x
    have := h ((decEquiv n).symm x).1 ((decEquiv n).symm x).2
    simp only [negP, Bool.false_eq_true, if_false, Bool.xor_false] at this
    rw [dec_wP hw] at this
    have e : dec n ((decEquiv n).symm x).1 = x := (decEquiv n).apply_symm_apply x
    rwa [e] at this
  · intro h x _
    simp only [negP, Bool.false_eq_true, if_false, Bool.xor_false]
    rw [dec_wP hw]; exact h _

section
variable {ws : List Word} {N : ℕ} {D : Array UInt64} {H : Array ℕ}

lemma latOk_spec (h : latOk ws N D H = true) : D.size = N ∧ (∀ w ∈ ws, WOk 6 w) ∧ ∀ i < N, posOf H D[i]! = i ∧
    Monotone (fun v => pt D[i]! (enc v)) ∧ ∀ w ∈ ws, ∀ v, pt D[i]! (enc (v ∘ wPerm 6 w)) = pt D[i]! (enc v) := by
  simp only [latOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true', wordOk_iff] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨h1, h2, fun i hi => ?_⟩
  obtain ⟨h4, h5⟩ := h3 i hi
  refine ⟨h4, (mono_iff _).2 fun x hx b hb hxb hp => ?_, ?_⟩
  · rw [enc_dec hx] at hp
    rw [enc_dec (xor_two_pow_lt hb hx)]
    rcases h5 x hx with h6 | h6
    · rw [hp] at h6; simp at h6
    · rcases h6.1 b hb with h7 | h7
      · rw [hxb] at h7; simp at h7
      · exact h7
  · -- one inclusion, applied to the reversed word as well by iterating in the finite set of points
    intro w hw v
    have hle : ∀ v, pt D[i]! (enc v) = true → pt D[i]! (enc (v ∘ wPerm 6 w)) = true := by
      intro v hv
      rcases h5 _ (enc_lt v) with h6 | h6
      · rw [hv] at h6; simp at h6
      · rw [enc_perm (h2 w hw)]; exact h6.2 w hw
    refine Bool.eq_iff_iff.2 ⟨fun hv => ?_, hle v⟩
    have hit : ∀ k : ℕ, pt D[i]! (enc (v ∘ (wPerm 6 w ^ (k + 1) : Equiv.Perm (Fin 6)))) = true := by
      intro k
      induction k with
      | zero => simpa using hv
      | succ k ih =>
        have := hle _ ih
        rw [pow_succ]
        exact this
    have hk : 0 < orderOf (wPerm 6 w) := orderOf_pos _
    have := hit (orderOf (wPerm 6 w) - 1)
    rw [Nat.sub_add_cancel hk, pow_orderOf_eq_one] at this
    exact this

open Classical in
/-- the element with a given position -/
noncomputable def φw (ws : List Word) (D : Array UInt64) (i : ℕ) : Lw ws :=
  if h : Monotone (fun v => pt D[i]! (enc v)) ∧ ∀ w ∈ ws, ∀ v, pt D[i]! (enc (v ∘ wPerm 6 w)) = pt D[i]! (enc v)
  then ⟨⟨fun v => pt D[i]! (enc v), h.1⟩, h.2⟩ else ⟨⟨fun _ => false, monotone_const⟩, fun _ _ _ => rfl⟩

lemma φw_apply (h : latOk ws N D H = true) {i : ℕ} (hi : i < N) (v) : (φw ws D i).1 v = pt D[i]! (enc v) := by
  unfold φw
  rw [dif_pos ((latOk_spec h).2.2 i hi).2]; rfl

lemma φw_inj (h : latOk ws N D H = true) {i j : ℕ} (hi : i < N) (hj : j < N) {m : UInt64}
    (hm : ∀ v, (φw ws D i).1 v = pt m (enc v)) : D[i]! = m := by
  refine mask_ext fun x hx => ?_
  have := hm (dec 6 x)
  rwa [φw_apply h hi, enc_dec hx] at this

lemma card_Lw (hw : ∀ w ∈ ws, WOk 6 w) : Fintype.card (Lw ws) =
    Nat.card {f : Dedekind.D 6 // ∀ g ∈ wg ws, gEl 6 g • f = f} := by
  rw [← Nat.card_eq_fintype_card]
  have key : ∀ f : E 6, f ∈ Lw ws ↔ ∀ g ∈ wg ws, gEl 6 g • (⟨f, f.monotone⟩ : Dedekind.D 6) = ⟨f, f.monotone⟩ := by
    intro f
    unfold wg
    rw [List.forall_mem_map]
    exact forall₂_congr fun w hw' => (fix_word (hw w hw') (⟨f, f.monotone⟩ : Dedekind.D 6)).symm
  exact Nat.card_congr ⟨fun f => ⟨⟨f.1, f.1.monotone⟩, (key f.1).1 f.2⟩,
    fun f => ⟨⟨f.1.1, f.1.2⟩, (key ⟨f.1.1, f.1.2⟩).2 f.2⟩, fun _ => rfl, fun _ => rfl⟩

lemma φw_bij (h : latOk ws N D H = true) (hN : Nat.card {f : Dedekind.D 6 // ∀ g ∈ wg ws, gEl 6 g • f = f} = N) :
    Function.Bijective fun i : Fin N => φw ws D i := by
  have hs := latOk_spec h
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun i j he => Fin.ext ?_, by rw [card_Lw hs.2.1, hN, Fintype.card_fin]⟩
  have he : φw ws D i = φw ws D j := he
  have : D[i.1]! = D[j.1]! := φw_inj h i.2 j.2 fun v => by rw [he, φw_apply h j.2]
  rw [← (hs.2.2 i i.2).1, ← (hs.2.2 j j.2).1, this]

/-- a mask that belongs to an element of the lattice is found -/
lemma pos_spec (h : latOk ws N D H = true) (hN : Nat.card {f : Dedekind.D 6 // ∀ g ∈ wg ws, gEl 6 g • f = f} = N)
    (z : Lw ws) {m : UInt64} (hm : ∀ v, z.1 v = pt m (enc v)) : posOf H m < N ∧ φw ws D (posOf H m) = z := by
  obtain ⟨k, hk⟩ := (φw_bij h hN).2 z
  have hk : φw ws D k = z := hk
  have : D[k.1]! = m := φw_inj h k.2 k.2 fun v => by rw [hk, hm]
  rw [← this, ((latOk_spec h).2.2 k k.2).1]
  exact ⟨k.2, hk⟩

lemma φw_le (h : latOk ws N D H = true) {i j : ℕ} (hi : i < N) (hj : j < N) :
    D[i]! &&& D[j]! = D[i]! ↔ φw ws D i ≤ φw ws D j := by
  constructor
  · intro he
    show ∀ v, (φw ws D i).1 v ≤ (φw ws D j).1 v
    intro v
    rw [φw_apply h hi, φw_apply h hj]
    have := pt_and D[i]! D[j]! (enc_lt v)
    rw [he] at this
    revert this
    cases pt D[i]! (enc v) <;> cases pt D[j]! (enc v) <;> decide
  · intro hl
    refine mask_ext fun x hx => ?_
    have hv : (φw ws D i).1 (dec 6 x) ≤ (φw ws D j).1 (dec 6 x) := hl (dec 6 x)
    rw [φw_apply h hi, φw_apply h hj, enc_dec hx] at hv
    rw [pt_and _ _ hx]
    revert hv
    cases pt D[i]! x <;> cases pt D[j]! x <;> decide

lemma φw_bijOn (h : latOk ws N D H = true) (hN : Nat.card {f : Dedekind.D 6 // ∀ g ∈ wg ws, gEl 6 g • f = f} = N) :
    Set.BijOn (φw ws D) (range D.size : Finset ℕ) Set.univ := by
  have hb := φw_bij h hN
  rw [(latOk_spec h).1]
  refine ⟨fun _ _ => Set.mem_univ _, ?_, ?_⟩
  · intro i hi j hj he
    exact congrArg Fin.val (@hb.1 ⟨i, by simpa using hi⟩ ⟨j, by simpa using hj⟩ he)
  · intro z _
    obtain ⟨i, hi⟩ := hb.2 z
    exact ⟨i, by simp, hi⟩

theorem mrep (h : latOk ws N D H = true) (hN : Nat.card {f : Dedekind.D 6 // ∀ g ∈ wg ws, gEl 6 g • f = f} = N) :
    MRep true D H (φw ws D) := by
  have hs := (latOk_spec h).1
  have key : ∀ i < N, ∀ j < N, posOf H (D[i]! &&& D[j]!) < N ∧
      φw ws D (posOf H (D[i]! &&& D[j]!)) = φw ws D i ⊓ φw ws D j := by
    intro i hi j hj
    refine pos_spec h hN _ fun v => ?_
    show (φw ws D i).1 v ⊓ (φw ws D j).1 v = _
    rw [φw_apply h hi, φw_apply h hj, pt_and _ _ (enc_lt v)]; rfl
  refine ⟨φw_bijOn h hN, ?_, ?_, ?_⟩ <;> rw [hs] <;> intro i hi j hj
  · simp only [leB, if_true, beq_iff_eq]; exact φw_le h hi hj
  · exact (key i hi j hj).1
  · exact (key i hi j hj).2

theorem mrep' (h : latOk ws N D H = true) (hN : Nat.card {f : Dedekind.D 6 // ∀ g ∈ wg ws, gEl 6 g • f = f} = N) :
    MRep (L := (Lw ws)ᵒᵈ) false D H fun i => OrderDual.toDual (φw ws D i) := by
  have hs := (latOk_spec h).1
  have key : ∀ i < N, ∀ j < N, posOf H (D[i]! ||| D[j]!) < N ∧
      φw ws D (posOf H (D[i]! ||| D[j]!)) = φw ws D i ⊔ φw ws D j := by
    intro i hi j hj
    refine pos_spec h hN _ fun v => ?_
    show (φw ws D i).1 v ⊔ (φw ws D j).1 v = _
    rw [φw_apply h hi, φw_apply h hj, pt_or _ _ (enc_lt v)]; rfl
  refine ⟨φw_bijOn h hN, ?_, ?_, ?_⟩ <;> rw [hs] <;> intro i hi j hj
  · simp only [leB, Bool.false_eq_true, if_false, beq_iff_eq]
    rw [UInt64.and_comm]; exact φw_le h hj hi
  · exact (key i hi j hj).1
  · exact (key i hi j hj).2

end

/-! ### Ten variables -/

lemma wIdx_of_ge {w : Word} (hw : WOk 6 w) {k : ℕ} (hk : 6 ≤ k) : wIdx w k = k := by
  induction w with
  | nil => rfl
  | cons t w ih =>
    have ht := hw t (by simp)
    have := ih fun u hu => hw u (by simp [hu])
    unfold wIdx at this ⊢
    rw [List.foldr_cons, this, if_neg (by omega), if_neg (by omega)]

lemma wok10 {w : Word} (hw : WOk 6 w) : WOk 10 w := fun t ht => ⟨by have := (hw t ht).1; omega, by have := (hw t ht).2; omega⟩

lemma app_perm {w : Word} (hw : WOk 6 w) (v : Fin 6 → Bool) (u : Fin 4 → Bool) :
    (Fin.append v u ∘ wPerm 10 w : Fin 10 → Bool) = Fin.append (v ∘ wPerm 6 w) u := by
  funext i
  show Fin.append v u (wPerm 10 w i) = _
  refine Fin.addCases (m := 6) (n := 4) (fun j => ?_) (fun j => ?_) i
  · have : wPerm 10 w (Fin.castAdd 4 j) = Fin.castAdd 4 (wPerm 6 w j) := by
      apply Fin.ext
      show ((wPerm 10 w (Fin.castAdd 4 j) : Fin 10) : ℕ) = ((wPerm 6 w j : Fin 6) : ℕ)
      rw [wPerm_val (wok10 hw), wPerm_val hw]; rfl
    rw [this, Fin.append_left, Fin.append_left]; rfl
  · have : wPerm 10 w (Fin.natAdd 6 j) = Fin.natAdd 6 j := by
      apply Fin.ext
      show ((wPerm 10 w (Fin.natAdd 6 j) : Fin 10) : ℕ) = 6 + (j : ℕ)
      rw [wPerm_val (wok10 hw)]
      exact wIdx_of_ge hw (Nat.le_add_right 6 j)
    rw [this, Fin.append_right, Fin.append_right]

lemma app_all {P : (Fin 10 → Bool) → Prop} : (∀ x, P x) ↔ ∀ (v : Fin 6 → Bool) (p q r s : Bool), P (Fin.append v (vt p q r s)) := by
  refine ⟨fun h v p q r s => h _, fun h x => ?_⟩
  have : x = Fin.append (fun i => x (Fin.castAdd 4 i)) (vt (x 6) (x 7) (x 8) (x 9)) := by
    funext i; fin_cases i <;> rfl
  rw [this]; exact h _ _ _ _ _

lemma split_apply (f : Dedekind.D 10) (u v) : splitEquiv 6 f u v = f.1 (Fin.append v u) := rfl

lemma swap67 (v : Fin 6 → Bool) (p q r s : Bool) :
    (Fin.append v (vt p q r s) ∘ wPerm 10 [(6, 7)] : Fin 10 → Bool) = Fin.append v (vt q p r s) := by
  have : wPerm 10 [(6, 7)] = Equiv.swap 6 7 := by simp [wPerm]
  rw [this]; funext i; fin_cases i <;> rfl

lemma swap89 (v : Fin 6 → Bool) (p q r s : Bool) :
    (Fin.append v (vt p q r s) ∘ wPerm 10 [(8, 9)] : Fin 10 → Bool) = Fin.append v (vt p q s r) := by
  have : wPerm 10 [(8, 9)] = Equiv.swap 8 9 := by simp [wPerm]
  rw [this]; funext i; fin_cases i <;> rfl

lemma swapPairs (v : Fin 6 → Bool) (p q r s : Bool) :
    (Fin.append v (vt p q r s) ∘ wPerm 10 [(6, 8), (7, 9)] : Fin 10 → Bool) = Fin.append v (vt r s p q) := by
  have : wPerm 10 [(6, 8), (7, 9)] = Equiv.swap 6 8 * Equiv.swap 7 9 := by simp [wPerm]
  rw [this]; funext i; fin_cases i <;> rfl

/-- two swaps, and a group on the other six variables -/
def gridGens (ws : List Word) : Gens := ([(6, 7)], false) :: ([(8, 9)], false) :: wg ws

/-- the same with one more generator, which exchanges the two swaps and acts by `w` on the other six variables -/
def twGens (ws : List Word) (w : Word) : Gens := ((6, 8) :: (7, 9) :: w, false) :: gridGens ws

lemma fix_grid {ws : List Word} (hw : ∀ w ∈ ws, WOk 6 w) (f : Dedekind.D 10) :
    (∀ g ∈ gridGens ws, gEl 10 g • f = f) ↔ (∀ u, splitEquiv 6 f u ∈ Lw ws) ∧ Inv4 (splitEquiv 6 f) := by
  have h1 : gEl 10 ([(6, 7)], false) • f = f ↔ ∀ p q r s, splitEquiv 6 f (vt p q r s) = splitEquiv 6 f (vt q p r s) := by
    rw [fix_word (by intro t ht; simp at ht; subst ht; decide), app_all]
    simp only [swap67]
    exact ⟨fun h p q r s => OrderHom.ext _ _ (funext fun v => (h v p q r s).symm),
      fun h v p q r s => (congrArg (fun k : E 6 => k v) (h p q r s)).symm⟩
  have h2 : gEl 10 ([(8, 9)], false) • f = f ↔ ∀ p q r s, splitEquiv 6 f (vt p q r s) = splitEquiv 6 f (vt p q s r) := by
    rw [fix_word (by intro t ht; simp at ht; subst ht; decide), app_all]
    simp only [swap89]
    exact ⟨fun h p q r s => OrderHom.ext _ _ (funext fun v => (h v p q r s).symm),
      fun h v p q r s => (congrArg (fun k : E 6 => k v) (h p q r s)).symm⟩
  have h3 : (∀ g ∈ wg ws, gEl 10 g • f = f) ↔ ∀ u, splitEquiv 6 f u ∈ Lw ws := by
    unfold wg
    rw [List.forall_mem_map]
    have : ∀ w ∈ ws, (gEl 10 (w, false) • f = f ↔ ∀ u v, splitEquiv 6 f u (v ∘ wPerm 6 w) = splitEquiv 6 f u v) := by
      intro w hw'
      rw [fix_word (wok10 (hw w hw')), app_all]
      simp only [app_perm (hw w hw')]
      exact ⟨fun h u v => by rw [← vt_eta u]; exact h v _ _ _ _, fun h v p q r s => h _ v⟩
    exact ⟨fun h u w hw' v => (this w hw').1 (h w hw') u v, fun h w hw' => (this w hw').2 fun u v => h u w hw' v⟩
  unfold gridGens
  rw [List.forall_mem_cons, List.forall_mem_cons, h1, h2, h3]
  exact ⟨fun h => ⟨h.2.2, h.1, h.2.1⟩, fun h => ⟨h.2.1, h.2.2, h.1⟩⟩

/-- maps to `E 6` with values in a sublattice -/
def liftS (S : Sublattice (E 6)) :
    {h : (Fin 4 → Bool) →o E 6 // (∀ u, h u ∈ S) ∧ Inv4 h} ≃ {h : (Fin 4 → Bool) →o S // Inv4 h} where
  toFun h := ⟨⟨fun u => ⟨h.1 u, h.2.1 u⟩, fun _ _ hu => h.1.monotone hu⟩,
    fun p q r s => Subtype.ext (h.2.2.1 p q r s), fun p q r s => Subtype.ext (h.2.2.2 p q r s)⟩
  invFun h := ⟨⟨fun u => (h.1 u).1, fun _ _ hu => h.1.monotone hu⟩, fun u => (h.1 u).2,
    fun p q r s => congrArg Subtype.val (h.2.1 p q r s), fun p q r s => congrArg Subtype.val (h.2.2 p q r s)⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- **Fixed points of two swaps and a group on the other six variables, modulo 256.** -/
theorem card_gridL {ws : List Word} {N v : ℕ} (h : gridL ws N = some v)
    (hN : Nat.card {f : Dedekind.D 6 // ∀ g ∈ wg ws, gEl 6 g • f = f} = N) :
    Nat.card {f : Dedekind.D 10 // ∀ g ∈ gridGens ws, gEl 10 g • f = f} ≡ v [MOD 256] := by
  unfold gridL at h
  simp only at h
  generalize mkD ws = D at h
  generalize mkH D = H at h
  split_ifs at h with hl
  simp only [Option.some.injEq] at h
  rw [Nat.card_congr (((splitEquiv 6).subtypeEquiv (fix_grid (latOk_spec hl).2.1)).trans (liftS (Lw ws))), ← h]
  exact ((gridB_modEq (mrep hl hN) (mrep' hl hN)).symm).trans (Nat.mod_modEq _ _).symm

lemma fix_tw {w : Word} (hw : WOk 6 w) (f : Dedekind.D 10) : gEl 10 ((6, 8) :: (7, 9) :: w, false) • f = f ↔
    ∀ p q r s v, splitEquiv 6 f (vt r s p q) (v ∘ wPerm 6 w) = splitEquiv 6 f (vt p q r s) v := by
  have hw' : WOk 10 ((6, 8) :: (7, 9) :: w) := by
    intro t ht
    simp only [List.mem_cons] at ht
    rcases ht with rfl | rfl | ht
    · decide
    · decide
    · exact wok10 hw t ht
  rw [fix_word hw', app_all]
  have e : ∀ x : Fin 10 → Bool, x ∘ wPerm 10 ((6, 8) :: (7, 9) :: w) = (x ∘ wPerm 10 [(6, 8), (7, 9)]) ∘ wPerm 10 w := by
    intro x
    have : wPerm 10 ((6, 8) :: (7, 9) :: w) = wPerm 10 [(6, 8), (7, 9)] * wPerm 10 w := by simp [wPerm, mul_assoc]
    rw [this]; rfl
  simp only [e, swapPairs, app_perm hw]
  exact ⟨fun h p q r s v => h v p q r s, fun h v p q r s => h p q r s v⟩

/-- **The same with a twist, modulo 256.** -/
theorem card_twistL {ws : List Word} {w : Word} {N v : ℕ} (h : twistL ws N w = some v)
    (hN : Nat.card {f : Dedekind.D 6 // ∀ g ∈ wg ws, gEl 6 g • f = f} = N) :
    Nat.card {f : Dedekind.D 10 // ∀ g ∈ twGens ws w, gEl 10 g • f = f} ≡ v [MOD 256] := by
  classical
  unfold twistL at h
  simp only at h
  generalize mkD ws = D at h
  generalize mkH D = H at h
  generalize sgT D H w = sg at h
  split_ifs at h with hl
  rw [Bool.and_eq_true] at hl
  obtain ⟨hl, hs⟩ := hl
  have hsp := latOk_spec hl
  simp only [Option.some.injEq] at h
  simp only [sgOk, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq, beq_iff_eq, wordOk_iff,
    hsp.1] at hs
  obtain ⟨hw, hs⟩ := hs
  -- the permutation on the lattice
  have hφ : ∀ i < N, permIso (wPerm 6 w) (φw ws D i).1 = (φw ws D sg[i]!).1 := by
    intro i hi
    ext u
    show (φw ws D i).1 (u ∘ wPerm 6 w) = (φw ws D sg[i]!).1 u
    rw [φw_apply hl hi, φw_apply hl (hs i hi).1.1, enc_perm hw]
    exact ((hs i hi).2 _ (enc_lt u)).symm
  have hsurj : ∀ z : Lw ws, ∃ i < N, φw ws D i = z := fun z => by
    obtain ⟨i, hi⟩ := (φw_bij hl hN).2 z; exact ⟨i, i.2, hi⟩
  have hmem : ∀ z : Lw ws, permIso (wPerm 6 w) z.1 ∈ Lw ws := by
    intro z
    obtain ⟨i, hi, rfl⟩ := hsurj z
    rw [hφ i hi]; exact (φw ws D _).2
  have hinv : ∀ z : Lw ws, permIso (wPerm 6 w) (permIso (wPerm 6 w) z.1) = z.1 := by
    intro z
    obtain ⟨i, hi, rfl⟩ := hsurj z
    rw [hφ i hi, hφ _ (hs i hi).1.1, (hs i hi).1.2]
  let σ : Lw ws ≃o Lw ws :=
    { toFun := fun z => ⟨permIso (wPerm 6 w) z.1, hmem z⟩
      invFun := fun z => ⟨permIso (wPerm 6 w) z.1, hmem z⟩
      left_inv := fun z => Subtype.ext (hinv z)
      right_inv := fun z => Subtype.ext (hinv z)
      map_rel_iff' := (permIso (wPerm 6 w)).map_rel_iff }
  have hσ : ∀ z, σ (σ z) = z := fun z => Subtype.ext (hinv z)
  have hfix : ∀ f : Dedekind.D 10, (∀ g ∈ twGens ws w, gEl 10 g • f = f) ↔
      ∃ hg : (∀ u, splitEquiv 6 f u ∈ Lw ws) ∧ Inv4 (splitEquiv 6 f), Tw σ (liftS (Lw ws) ⟨splitEquiv 6 f, hg⟩).1 := by
    intro f
    unfold twGens
    rw [List.forall_mem_cons, fix_grid hsp.2.1, fix_tw hw]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h2, fun p q r s => ?_⟩
      apply Subtype.ext
      show splitEquiv 6 f (vt r s p q) = permIso (wPerm 6 w) (splitEquiv 6 f (vt p q r s))
      have e : permIso (wPerm 6 w) (splitEquiv 6 f (vt r s p q)) = splitEquiv 6 f (vt p q r s) := by
        ext v; exact h1 p q r s v
      rw [← e]; exact (hinv ⟨_, h2.1 _⟩).symm
    · rintro ⟨h2, h3⟩
      refine ⟨fun p q r s v => ?_, h2⟩
      have e : splitEquiv 6 f (vt r s p q) = permIso (wPerm 6 w) (splitEquiv 6 f (vt p q r s)) :=
        congrArg Subtype.val (h3 p q r s)
      have e2 : permIso (wPerm 6 w) (splitEquiv 6 f (vt r s p q)) = splitEquiv 6 f (vt p q r s) := by
        rw [e]; exact hinv ⟨_, h2.1 _⟩
      exact congrArg (fun k : E 6 => k v) e2
  have e : Nat.card {f : Dedekind.D 10 // ∀ g ∈ twGens ws w, gEl 10 g • f = f} =
      Nat.card {g : (Fin 4 → Bool) →o Lw ws // Inv4 g ∧ Tw σ g} := by
    have e1 : ∀ g : {g : (Fin 4 → Bool) →o Lw ws // Inv4 g ∧ Tw σ g},
        splitEquiv 6 ((splitEquiv 6).symm ((liftS (Lw ws)).symm ⟨g.1, g.2.1⟩).1) =
          ((liftS (Lw ws)).symm ⟨g.1, g.2.1⟩).1 := fun g => Equiv.apply_symm_apply _ _
    have e3 : ∀ (g : {g : (Fin 4 → Bool) →o Lw ws // Inv4 g ∧ Tw σ g}) hg, (liftS (Lw ws)
        ⟨splitEquiv 6 ((splitEquiv 6).symm ((liftS (Lw ws)).symm ⟨g.1, g.2.1⟩).1), hg⟩).1 = g.1 := by
      intro g hg
      have : (⟨splitEquiv 6 ((splitEquiv 6).symm ((liftS (Lw ws)).symm ⟨g.1, g.2.1⟩).1), hg⟩ :
          {h : (Fin 4 → Bool) →o E 6 // (∀ u, h u ∈ Lw ws) ∧ Inv4 h}) = (liftS (Lw ws)).symm ⟨g.1, g.2.1⟩ :=
        Subtype.ext (e1 g)
      rw [this, Equiv.apply_symm_apply]
    refine Nat.card_congr
      { toFun := fun f => ⟨(liftS (Lw ws) ⟨splitEquiv 6 f.1, ((hfix f.1).1 f.2).choose⟩).1,
          (liftS (Lw ws) ⟨splitEquiv 6 f.1, ((hfix f.1).1 f.2).choose⟩).2, ((hfix f.1).1 f.2).choose_spec⟩
        invFun := fun g => ⟨(splitEquiv 6).symm ((liftS (Lw ws)).symm ⟨g.1, g.2.1⟩).1, (hfix _).2 ?_⟩
        left_inv := ?_
        right_inv := fun g => Subtype.ext (e3 g _) }
    · have e2 := ((liftS (Lw ws)).symm ⟨g.1, g.2.1⟩).2
      rw [← e1 g] at e2
      refine ⟨e2, ?_⟩
      rw [e3 g e2]; exact g.2.2
    · intro f
      apply Subtype.ext
      exact (splitEquiv 6).symm_apply_apply f.1
  rw [e, count_twist σ hσ, ← h]
  refine Nat.ModEq.trans ?_ (Nat.mod_modEq _ _).symm
  exact (twist_modEq (σ := σ) (mrep hl hN) (mrep' hl hN) (fun i hi => by rw [hsp.1] at hi ⊢; exact (hs i hi).1.1)
    (fun i hi => Subtype.ext (hφ i (hsp.1 ▸ hi)).symm)).symm

end Dedekind.Collapse
