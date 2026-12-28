import Dedekind.Pair

/-! # The pairs of monotone functions of five variables are the monotone functions of six variables; `bigTw` -/

namespace Dedekind.Collapse

open Finset Dedekind.Gram Dedekind.Grid Dedekind.Fold

lemma pt_mask6 {D : Array UInt64} {i j : ℕ} (hi : D[i]! >>> (32 : UInt64) = 0) {x : ℕ} (hx : x < 64) :
    pt (mask6 D i j) x = if x < 32 then pt D[i]! x else pt D[j]! (x - 32) := by
  unfold mask6
  rw [pt_or _ _ hx, pt_eq _ hx, pt_eq _ hx]
  have h1 : D[i]!.toNat < 2 ^ 32 := by
    have := congrArg UInt64.toNat hi
    rw [UInt64.toNat_shiftRight] at this
    have h2 : D[i]!.toNat / 2 ^ 32 = 0 := by simpa [Nat.shiftRight_eq_div_pow] using this
    omega
  have h2 : (D[j]! <<< (32 : UInt64)).toNat = (D[j]!.toNat <<< 32) % 2 ^ 64 := by
    rw [UInt64.toNat_shiftLeft]; rfl
  rw [h2, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]
  split_ifs with h
  · simp [h]
  · rw [pt_eq _ (by omega : x - 32 < 64), Nat.testBit_lt_two_pow (lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) (by omega)))]
    simp [hx]; omega

lemma leB_iff (m m' : UInt64) : leB true m m' = true ↔ ∀ x < 64, pt m x ≤ pt m' x := by
  simp only [leB, if_true, beq_iff_eq]
  constructor
  · intro h x hx
    have := pt_and m m' hx
    rw [h] at this
    revert this; cases pt m x <;> cases pt m' x <;> decide
  · intro h
    refine mask_ext fun x hx => ?_
    rw [pt_and _ _ hx]
    have := h x hx
    revert this; cases pt m x <;> cases pt m' x <;> decide

lemma leB_false (m m' : UInt64) : leB false m m' = leB true m' m := by
  simp [leB, UInt64.and_comm]

lemma bits : ∀ x < 64, ∀ b < 5, (x < 32 → x ^^^ 2 ^ b < 32) ∧ (¬ x < 32 → ¬ x ^^^ 2 ^ b < 32 ∧
    (x ^^^ 2 ^ b) - 32 = (x - 32) ^^^ 2 ^ b ∧ (x - 32).testBit b = x.testBit b) := by decide

lemma bit5 : ∀ x < 64, x.testBit 5 = false → x < 32 ∧ ¬ x ^^^ 2 ^ 5 < 32 ∧ (x ^^^ 2 ^ 5) - 32 = x := by decide

section
variable {N N6 : ℕ} {D : Array UInt64} {H : Array ℕ}

lemma pairOk_spec (h : pairOk N N6 D H = true) : D.size = N ∧
    (∀ i < N, posOf H D[i]! = i ∧ D[i]! >>> (32 : UInt64) = 0 ∧
      ∀ x < 32, pt D[i]! x = true → ∀ b < 5, x.testBit b = false → pt D[i]! (x ^^^ 2 ^ b) = true) ∧
    (∀ i < N, ∀ j < N, (posOf H (D[i]! &&& D[j]!) < N ∧ D[posOf H (D[i]! &&& D[j]!)]! = D[i]! &&& D[j]!) ∧
      posOf H (D[i]! ||| D[j]!) < N ∧ D[posOf H (D[i]! ||| D[j]!)]! = D[i]! ||| D[j]!) ∧
    (∑ j ∈ range N, ∑ i ∈ range N, if val6 D i j = true then 1 else 0) = N6 := by
  simp only [pairOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_true_eq, sumTo_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨h1, fun i hi => ⟨(h2 i hi).1.1, (h2 i hi).1.2, fun x hx hp b hb hxb => ?_⟩, fun i hi j hj => ?_, h4⟩
  · rcases (h2 i hi).2 x hx with h5 | h5
    · rw [hp] at h5; simp at h5
    · rcases h5 b hb with h6 | h6
      · rw [hxb] at h6; simp at h6
      · exact h6
  · obtain ⟨⟨⟨a1, a2⟩, a3⟩, a4⟩ := h3 i hi j hj
    exact ⟨⟨a1, a2⟩, a3, a4⟩

open Classical in
/-- the function of six variables given by a pair -/
noncomputable def ψ6 (D : Array UInt64) (i j : ℕ) : Lw [] :=
  if h : Monotone (fun v => pt (mask6 D i j) (enc v)) then ⟨⟨fun v => pt (mask6 D i j) (enc v), h⟩, by simp [Lw]⟩
  else ⟨⟨fun _ => false, monotone_const⟩, fun _ _ _ => rfl⟩

lemma ψ6_apply (h : pairOk N N6 D H = true) {i j : ℕ} (hi : i < N) (hj : j < N) (hv : val6 D i j = true) (v) :
    (ψ6 D i j).1 v = pt (mask6 D i j) (enc v) := by
  obtain ⟨-, h2, -, -⟩ := pairOk_spec h
  have hm : Monotone (fun v => pt (mask6 D i j) (enc v)) := by
    refine (mono_iff _).2 fun x hx b hb hxb hp => ?_
    rw [enc_dec hx, pt_mask6 (h2 i hi).2.1 hx] at hp
    have hy := xor_two_pow_lt hb hx
    rw [enc_dec hy, pt_mask6 (h2 i hi).2.1 hy]
    rcases Nat.lt_or_ge b 5 with h5 | h5
    · obtain ⟨b1, b2⟩ := bits x hx b h5
      by_cases hx' : x < 32
      · rw [if_pos hx'] at hp
        rw [if_pos (b1 hx')]
        exact (h2 i hi).2.2 x hx' hp b h5 hxb
      · obtain ⟨b3, b4, b5⟩ := b2 hx'
        rw [if_neg hx'] at hp
        rw [if_neg b3, b4]
        exact (h2 j hj).2.2 (x - 32) (by omega) hp b h5 (b5.trans hxb)
    · obtain rfl : b = 5 := by omega
      obtain ⟨c1, c2, c3⟩ := bit5 x hx hxb
      rw [if_pos c1] at hp
      rw [if_neg c2, c3]
      have := (leB_iff _ _).1 hv x hx
      rw [hp] at this
      revert this; cases pt D[j]! x <;> decide
  unfold ψ6
  rw [dif_pos hm]; rfl

lemma ψ6_le (h : pairOk N N6 D H = true) {i j i' j' : ℕ} (hi : i < N) (hj : j < N) (hi' : i' < N) (hj' : j' < N)
    (hv : val6 D i j = true) (hv' : val6 D i' j' = true) :
    ψ6 D i j ≤ ψ6 D i' j' ↔ leB true D[i]! D[i']! = true ∧ leB true D[j]! D[j']! = true := by
  obtain ⟨-, h2, -, -⟩ := pairOk_spec h
  have hz : ∀ i < N, ∀ x < 64, ¬ x < 32 → pt D[i]! x = false := by
    intro i hi x hx hx'
    have := congrArg UInt64.toNat (h2 i hi).2.1
    rw [UInt64.toNat_shiftRight] at this
    have h3 : D[i]!.toNat / 2 ^ 32 = 0 := by simpa [Nat.shiftRight_eq_div_pow] using this
    rw [pt_eq _ hx]
    exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (by omega : D[i]!.toNat < 2 ^ 32) (Nat.pow_le_pow_right (by norm_num) (by omega)))
  have e : ψ6 D i j ≤ ψ6 D i' j' ↔ ∀ x < 64, pt (mask6 D i j) x ≤ pt (mask6 D i' j') x := by
    constructor
    · intro hl x hx
      have : (ψ6 D i j).1 (dec 6 x) ≤ (ψ6 D i' j').1 (dec 6 x) := hl (dec 6 x)
      rwa [ψ6_apply h hi hj hv, ψ6_apply h hi' hj' hv', enc_dec hx] at this
    · intro hl
      show ∀ v, (ψ6 D i j).1 v ≤ (ψ6 D i' j').1 v
      intro v
      rw [ψ6_apply h hi hj hv, ψ6_apply h hi' hj' hv']
      exact hl _ (enc_lt v)
  rw [e, leB_iff, leB_iff]
  constructor
  · refine fun hl => ⟨fun x hx => ?_, fun x hx => ?_⟩
    · by_cases hx' : x < 32
      · have := hl x hx
        rwa [pt_mask6 (h2 i hi).2.1 hx, pt_mask6 (h2 i' hi').2.1 hx, if_pos hx', if_pos hx'] at this
      · rw [hz i hi x hx hx']; exact Bool.false_le _
    · by_cases hx' : x < 32
      · have := hl (x + 32) (by omega)
        rwa [pt_mask6 (h2 i hi).2.1 (by omega), pt_mask6 (h2 i' hi').2.1 (by omega), if_neg (by omega), if_neg (by omega),
          Nat.add_sub_cancel] at this
      · rw [hz j hj x hx hx']; exact Bool.false_le _
  · rintro ⟨l1, l2⟩ x hx
    rw [pt_mask6 (h2 i hi).2.1 hx, pt_mask6 (h2 i' hi').2.1 hx]
    split_ifs with hx'
    · exact l1 x hx
    · exact l2 _ (by omega)

lemma ψ6_op (h : pairOk N N6 D H = true) {i j i' j' : ℕ} (hi : i < N) (hj : j < N) (hi' : i' < N) (hj' : j' < N)
    (hv : val6 D i j = true) (hv' : val6 D i' j' = true) :
    (val6 D (posOf H (D[i]! &&& D[i']!)) (posOf H (D[j]! &&& D[j']!)) = true ∧
      ψ6 D (posOf H (D[i]! &&& D[i']!)) (posOf H (D[j]! &&& D[j']!)) = ψ6 D i j ⊓ ψ6 D i' j') ∧
    (val6 D (posOf H (D[i]! ||| D[i']!)) (posOf H (D[j]! ||| D[j']!)) = true ∧
      ψ6 D (posOf H (D[i]! ||| D[i']!)) (posOf H (D[j]! ||| D[j']!)) = ψ6 D i j ⊔ ψ6 D i' j') := by
  obtain ⟨-, h2, h3, -⟩ := pairOk_spec h
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ := h3 i hi i' hi'
  obtain ⟨⟨b1, b2⟩, b3, b4⟩ := h3 j hj j' hj'
  have l1 := (leB_iff _ _).1 hv
  have l2 := (leB_iff _ _).1 hv'
  have v1 : val6 D (posOf H (D[i]! &&& D[i']!)) (posOf H (D[j]! &&& D[j']!)) = true := by
    refine (leB_iff _ _).2 fun x hx => ?_
    rw [a2, b2, pt_and _ _ hx, pt_and _ _ hx]
    have a := l1 x hx
    have b := l2 x hx
    revert a b
    cases pt D[i]! x <;> cases pt D[i']! x <;> cases pt D[j]! x <;> cases pt D[j']! x <;> decide
  have v2 : val6 D (posOf H (D[i]! ||| D[i']!)) (posOf H (D[j]! ||| D[j']!)) = true := by
    refine (leB_iff _ _).2 fun x hx => ?_
    rw [a4, b4, pt_or _ _ hx, pt_or _ _ hx]
    have a := l1 x hx
    have b := l2 x hx
    revert a b
    cases pt D[i]! x <;> cases pt D[i']! x <;> cases pt D[j]! x <;> cases pt D[j']! x <;> decide
  refine ⟨⟨v1, ?_⟩, v2, ?_⟩
  · refine Subtype.ext (OrderHom.ext _ _ (funext fun v => ?_))
    show (ψ6 D _ _).1 v = (ψ6 D i j).1 v ⊓ (ψ6 D i' j').1 v
    have hx := enc_lt v
    rw [ψ6_apply h a1 b1 v1, ψ6_apply h hi hj hv, ψ6_apply h hi' hj' hv', pt_mask6 (h2 _ a1).2.1 hx,
      pt_mask6 (h2 i hi).2.1 hx, pt_mask6 (h2 i' hi').2.1 hx, a2, b2]
    split_ifs
    · rw [pt_and _ _ hx]; rfl
    · rw [pt_and _ _ (by omega)]; rfl
  · refine Subtype.ext (OrderHom.ext _ _ (funext fun v => ?_))
    show (ψ6 D _ _).1 v = (ψ6 D i j).1 v ⊔ (ψ6 D i' j').1 v
    have hx := enc_lt v
    rw [ψ6_apply h a3 b3 v2, ψ6_apply h hi hj hv, ψ6_apply h hi' hj' hv', pt_mask6 (h2 _ a3).2.1 hx,
      pt_mask6 (h2 i hi).2.1 hx, pt_mask6 (h2 i' hi').2.1 hx, a4, b4]
    split_ifs
    · rw [pt_or _ _ hx]; rfl
    · rw [pt_or _ _ (by omega)]; rfl

lemma ψ6_sum (h : pairOk N N6 D H = true) (hN : Nat.card {f : Dedekind.D 6 // ∀ g ∈ wg [], gEl 6 g • f = f} = N6)
    (F : Lw [] → ℕ) : ∑ z, F z = ∑ j ∈ range N, ∑ i ∈ range N, if val6 D i j = true then F (ψ6 D i j) else 0 := by
  classical
  obtain ⟨-, h2, -, h4⟩ := pairOk_spec h
  let S := ((range N) ×ˢ (range N)).filter fun p : ℕ × ℕ => val6 D p.2 p.1 = true
  have hS : ∀ G : ℕ × ℕ → ℕ, ∑ p ∈ S, G p = ∑ j ∈ range N, ∑ i ∈ range N, if val6 D i j = true then G (j, i) else 0 := by
    intro G; rw [sum_filter, sum_product]
  have hinj : Set.InjOn (fun p : ℕ × ℕ => ψ6 D p.2 p.1) S := by
    rintro ⟨j, i⟩ hp ⟨j', i'⟩ hp' he
    simp only [S, coe_filter, mem_product, mem_range, Set.mem_ofPred_eq] at hp hp'
    obtain ⟨⟨hj, hi⟩, hv⟩ := hp
    obtain ⟨⟨hj', hi'⟩, hv'⟩ := hp'
    have he : ψ6 D i j = ψ6 D i' j' := he
    obtain ⟨a1, a2⟩ := (ψ6_le h hi hj hi' hj' hv hv').1 he.le
    obtain ⟨b1, b2⟩ := (ψ6_le h hi' hj' hi hj hv' hv).1 he.ge
    have anti : ∀ {m m' : UInt64}, leB true m m' = true → leB true m' m = true → m = m' := by
      intro m m' h1 h2
      simp only [leB, if_true, beq_iff_eq] at h1 h2
      rw [← h1, UInt64.and_comm, h2]
    have c1 := anti a1 b1
    have c2 := anti a2 b2
    have d1 : i = i' := by rw [← (h2 i hi).1, c1, (h2 i' hi').1]
    have d2 : j = j' := by rw [← (h2 j hj).1, c2, (h2 j' hj').1]
    rw [d1, d2]
  have huniv : S.image (fun p : ℕ × ℕ => ψ6 D p.2 p.1) = univ := by
    refine eq_univ_of_card _ ?_
    rw [card_image_of_injOn hinj, card_Lw (by simp), hN, card_eq_sum_ones, hS fun _ => 1]
    exact h4
  rw [← huniv, sum_image hinj, hS]

theorem prep (h : pairOk N N6 D H = true) (hN : Nat.card {f : Dedekind.D 6 // ∀ g ∈ wg [], gEl 6 g • f = f} = N6) :
    PRep true D H (ψ6 D) := by
  have hs := (pairOk_spec h).1
  obtain ⟨-, -, h3, -⟩ := pairOk_spec h
  refine ⟨?_, ?_, ?_⟩ <;> rw [hs]
  · exact ψ6_sum h hN
  · exact fun i hi j hj i' hi' j' hj' hv hv' => ψ6_le h hi hj hi' hj' hv hv'
  · exact fun i hi j hj i' hi' j' hj' hv hv' => ⟨(h3 i hi i' hi').1.1, (h3 j hj j' hj').1.1, (ψ6_op h hi hj hi' hj' hv hv').1⟩

theorem prep' (h : pairOk N N6 D H = true) (hN : Nat.card {f : Dedekind.D 6 // ∀ g ∈ wg [], gEl 6 g • f = f} = N6) :
    PRep (L := (Lw [])ᵒᵈ) false D H fun i j => OrderDual.toDual (ψ6 D i j) := by
  have hs := (pairOk_spec h).1
  obtain ⟨-, -, h3, -⟩ := pairOk_spec h
  refine ⟨?_, ?_, ?_⟩ <;> rw [hs]
  · exact ψ6_sum h hN
  · intro i hi j hj i' hi' j' hj' hv hv'
    rw [leB_false, leB_false]
    exact ψ6_le h hi' hj' hi hj hv' hv
  · exact fun i hi j hj i' hi' j' hj' hv hv' => ⟨(h3 i hi i' hi').2.1, (h3 j hj j' hj').2.1, (ψ6_op h hi hj hi' hj' hv hv').2⟩

end

/-! ### The twist -/

/-- fixed functions of two exchanged swaps with a twist, as twisted maps to the lattice -/
lemma card_twGens {ws : List Word} (hws : ∀ w ∈ ws, WOk 6 w) {w : Word} (hw : WOk 6 w) (σ : Lw ws ≃o Lw ws)
    (hσ : ∀ x, σ (σ x) = x) (σv : ∀ z, (σ z).1 = permIso (wPerm 6 w) z.1) :
    Nat.card {f : Dedekind.D 10 // ∀ g ∈ twGens ws w, gEl 10 g • f = f} =
      Nat.card {g : (Fin 4 → Bool) →o Lw ws // Inv4 g ∧ Tw σ g} := by
  have flip : ∀ a b : Lw ws, (∀ v, a.1 (v ∘ wPerm 6 w) = b.1 v) ↔ a = σ b := by
    intro a b
    have e : (∀ v, a.1 (v ∘ wPerm 6 w) = b.1 v) ↔ σ a = b := by
      rw [Subtype.ext_iff, σv]
      exact ⟨fun h => OrderHom.ext _ _ (funext h), fun h v => congrArg (fun k : E 6 => k v) h⟩
    rw [e]
    exact ⟨fun h => by rw [← h, hσ], fun h => by rw [h, hσ]⟩
  have hfix : ∀ f : Dedekind.D 10, (∀ g ∈ twGens ws w, gEl 10 g • f = f) ↔
      ∃ hg : ∀ u, splitEquiv 6 f u ∈ Lw ws, Inv4 (liftA (Lw ws) ⟨splitEquiv 6 f, hg⟩) ∧ Tw σ (liftA (Lw ws) ⟨splitEquiv 6 f, hg⟩) := by
    intro f
    unfold twGens
    rw [List.forall_mem_cons, fix_grid hws, fix_tw hw]
    constructor
    · rintro ⟨h3, h5, h4, h6⟩
      exact ⟨h5, ⟨fun p q r s => Subtype.ext (h4 p q r s), fun p q r s => Subtype.ext (h6 p q r s)⟩,
        fun p q r s => (flip ⟨_, h5 _⟩ ⟨_, h5 _⟩).1 (h3 p q r s)⟩
    · rintro ⟨h5, ⟨h4, h6⟩, h3⟩
      exact ⟨fun p q r s => (flip ⟨_, h5 _⟩ ⟨_, h5 _⟩).2 (h3 p q r s), h5,
        fun p q r s => congrArg Subtype.val (h4 p q r s), fun p q r s => congrArg Subtype.val (h6 p q r s)⟩
  exact Nat.card_congr
    (((splitEquiv 6).subtypeEquiv (q := fun k => ∃ hg : ∀ u, k u ∈ Lw ws, Inv4 (liftA (Lw ws) ⟨k, hg⟩) ∧
        Tw σ (liftA (Lw ws) ⟨k, hg⟩)) hfix).trans
      ((Equiv.subtypeSubtypeEquivSubtypeExists _ (fun k => Inv4 (liftA (Lw ws) k) ∧ Tw σ (liftA (Lw ws) k))).symm.trans
        ((liftA (Lw ws)).subtypeEquiv fun _ => Iff.rfl)))

/-- a word acts on all monotone functions -/
def isoW (w : Word) (h : ∀ v : Fin 6 → Bool, (v ∘ wPerm 6 w) ∘ wPerm 6 w = v) : Lw [] ≃o Lw [] where
  toFun z := ⟨permIso (wPerm 6 w) z.1, by simp [Lw]⟩
  invFun z := ⟨permIso (wPerm 6 w) z.1, by simp [Lw]⟩
  left_inv z := Subtype.ext (OrderHom.ext _ _ (funext fun v => congrArg z.1 (h v)))
  right_inv z := Subtype.ext (OrderHom.ext _ _ (funext fun v => congrArg z.1 (h v)))
  map_rel_iff' := (permIso (wPerm 6 w)).map_rel_iff

lemma invol {w : Word} (hw : WOk 6 w) (h : ∀ x < 64, wP w (wP w x) = x) (v : Fin 6 → Bool) :
    (v ∘ wPerm 6 w) ∘ wPerm 6 w = v := by
  rw [← dec_enc ((v ∘ wPerm 6 w) ∘ wPerm 6 w), enc_perm hw, enc_perm hw, h _ (enc_lt v), dec_enc]

lemma HH_iso {L : Type*} [Lattice L] [Fintype L] (ρ : L ≃o L) {σ : L → L} (hc : ∀ x, σ (ρ x) = ρ (σ x)) (u : L) :
    HH σ (ρ u) = HH σ u := by
  classical
  unfold HH
  rw [← ρ.toEquiv.sum_comp]
  refine sum_congr rfl fun p _ => if_congr ρ.le_iff_le ?_ rfl
  rw [← ρ.toEquiv.sum_comp]
  refine sum_congr rfl fun x _ => if_congr ?_ rfl rfl
  show σ (ρ x) = ρ x ∧ ρ x ≤ ρ p ⊓ σ (ρ p) ↔ _
  rw [hc, hc, ← map_inf, ρ.le_iff_le, ρ.injective.eq_iff]

lemma TT_iso {L : Type*} [Lattice L] [Fintype L] (ρ : L ≃o L) {σ : L → L} (hc : ∀ x, σ (ρ x) = ρ (σ x)) (c : L) :
    TT σ (ρ c) = TT σ c := by
  unfold TT
  rw [← ρ.toEquiv.sum_comp]
  refine sum_congr rfl fun a _ => ?_
  show HH σ (ρ a ⊓ ρ c) * HH (L := Lᵒᵈ) _ (OrderDual.toDual (ρ a ⊔ ρ c)) = _
  rw [← map_inf, ← map_sup, HH_iso ρ hc]
  congr 1
  exact HH_iso (L := Lᵒᵈ) ρ.dual (σ := fun x => OrderDual.toDual (σ (OrderDual.ofDual x)))
    (fun x => congrArg OrderDual.toDual (hc (OrderDual.ofDual x))) (OrderDual.toDual (a ⊔ c))

section
variable {N N6 : ℕ} {D : Array UInt64} {H : Array ℕ}

lemma fix6_iff (h : pairOk N N6 D H = true) {w : Word} (hw : WOk 6 w) (hi : ∀ v : Fin 6 → Bool, (v ∘ wPerm 6 w) ∘ wPerm 6 w = v)
    {i j : ℕ} (hi' : i < N) (hj : j < N) (hv : val6 D i j = true) :
    fix6 D w i j = true ↔ isoW w hi (ψ6 D i j) = ψ6 D i j := by
  simp only [fix6, List.all_eq_true, List.mem_range, beq_iff_eq]
  constructor
  · intro h1
    refine Subtype.ext (OrderHom.ext _ _ (funext fun v => ?_))
    show (ψ6 D i j).1 (v ∘ wPerm 6 w) = (ψ6 D i j).1 v
    rw [ψ6_apply h hi' hj hv, ψ6_apply h hi' hj hv, enc_perm hw]
    exact h1 _ (enc_lt v)
  · intro h1 x hx
    have : (ψ6 D i j).1 (dec 6 x ∘ wPerm 6 w) = (ψ6 D i j).1 (dec 6 x) :=
      congrArg (fun z : Lw [] => z.1 (dec 6 x)) h1
    rw [ψ6_apply h hi' hj hv, ψ6_apply h hi' hj hv, enc_perm hw, enc_dec hx] at this
    exact this

lemma act5_spec (h : pairOk N N6 D H = true) {w u : Word} {s : Array ℕ} (hs : act5Ok D w u s = true)
    (hi : ∀ v : Fin 6 → Bool, (v ∘ wPerm 6 w) ∘ wPerm 6 w = v) (hw : WOk 6 w) :
    (∀ i < N, s[i]! < N) ∧ (∀ i < N, ∀ j < N, val6 D s[i]! s[j]! = val6 D i j) ∧
    ∃ ρ : Lw [] ≃o Lw [], (∀ x, isoW w hi (ρ x) = ρ (isoW w hi x)) ∧
      (∀ i < N, ∀ j < N, val6 D i j = true → ψ6 D s[i]! s[j]! = ρ (ψ6 D i j)) ∧ ∀ z, (ρ z).1 = permIso (wPerm 6 u) z.1 := by
  obtain ⟨hD, h2, -, -⟩ := pairOk_spec h
  simp only [act5Ok, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq, beq_iff_eq, wordOk_iff, hD] at hs
  obtain ⟨⟨⟨⟨hu, h3⟩, h4⟩, h5⟩, h6⟩ := hs
  refine ⟨fun i hi => (h5 i hi).1, h6, ?_⟩
  refine ⟨{ toFun := fun z => ⟨permIso (wPerm 6 u) z.1, by simp [Lw]⟩
            invFun := fun z => ⟨(permIso (wPerm 6 u)).symm z.1, by simp [Lw]⟩
            left_inv := fun z => Subtype.ext ((permIso (wPerm 6 u)).symm_apply_apply z.1)
            right_inv := fun z => Subtype.ext ((permIso (wPerm 6 u)).apply_symm_apply z.1)
            map_rel_iff' := (permIso (wPerm 6 u)).map_rel_iff }, fun z => ?_, fun i hi' j hj hv => ?_, fun _ => rfl⟩
  · refine Subtype.ext (OrderHom.ext _ _ (funext fun v => ?_))
    show z.1 ((v ∘ wPerm 6 w) ∘ wPerm 6 u) = z.1 ((v ∘ wPerm 6 u) ∘ wPerm 6 w)
    refine congrArg z.1 ?_
    rw [← dec_enc ((v ∘ wPerm 6 w) ∘ wPerm 6 u), ← dec_enc ((v ∘ wPerm 6 u) ∘ wPerm 6 w), enc_perm hu, enc_perm hw,
      enc_perm hw, enc_perm hu]
    exact congrArg _ (h4 _ (enc_lt v))
  · refine Subtype.ext (OrderHom.ext _ _ (funext fun v => ?_))
    show _ = (ψ6 D i j).1 (v ∘ wPerm 6 u)
    have hv' : val6 D s[i]! s[j]! = true := by rw [h6 i hi' j hj, hv]
    rw [ψ6_apply h (h5 i hi').1 (h5 j hj).1 hv', ψ6_apply h hi' hj hv, enc_perm hu]
    have hx := enc_lt v
    generalize enc v = x at hx
    have hy : wP u x < 64 := wP_lt (n := 6) hu hx
    rw [pt_mask6 (h2 _ (h5 i hi').1).2.1 hx, pt_mask6 (h2 i hi').2.1 hy]
    by_cases hx' : x < 32
    · have h7 : wP u x < 32 := (h3 x hx').1
      rw [if_pos hx', if_pos h7]
      exact (h5 i hi').2 x hx'
    · obtain ⟨y, rfl⟩ : ∃ y, x = y + 32 := ⟨x - 32, by omega⟩
      have h8 : wP u (y + 32) = wP u y + 32 := (h3 y (by omega)).2
      rw [if_neg hx', h8, if_neg (by omega), Nat.add_sub_cancel, Nat.add_sub_cancel]
      exact (h5 j hj).2 y (by omega)

end

/-- **Two exchanged swaps with a twist on all functions of six variables, modulo 256.** -/
theorem card_bigTw {w : Word} {sy : List Word} {N N6 v : ℕ} (h : bigTw w sy N N6 = some v)
    (hN : Nat.card {f : Dedekind.D 6 // ∀ g ∈ wg [], gEl 6 g • f = f} = N6) :
    Nat.card {f : Dedekind.D 10 // ∀ g ∈ twGens [] w, gEl 10 g • f = f} ≡ v [MOD 256] := by
  classical
  unfold bigTw at h
  simp only at h
  generalize mkD5 = D at h
  generalize mkH D = H at h
  generalize mkRedF D.size (sy.map (act5 D H)) = Rd at h
  generalize revSt (mkSteps D H) = su at h
  generalize mkSteps D H = st at h
  split_ifs at h with hl
  simp only [Bool.and_eq_true] at hl
  obtain ⟨⟨⟨⟨⟨⟨hp, hw⟩, hi⟩, hy⟩, hR⟩, hst⟩, hsu⟩ := hl
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at hi hy
  simp only [Option.some.injEq] at h
  rw [wordOk_iff] at hw
  have hinv := invol hw hi
  have hs := (pairOk_spec hp).1
  rw [card_twGens (by simp) hw (isoW w hinv) (fun z => (isoW w hinv).left_inv z) (fun _ => rfl),
    count_twist (isoW w hinv) (fun z => (isoW w hinv).left_inv z), ← h]
  have R := prep hp hN
  have R' := prep' hp hN
  have m1 : Monotone (isoW w hinv) := (isoW w hinv).monotone
  have hf : ∀ i < D.size, ∀ j < D.size, val6 D i j = true → (fix6 D w i j = true ↔ isoW w hinv (ψ6 D i j) = ψ6 D i j) :=
    fun i hi j hj hv => fix6_iff hp hw hinv (hs ▸ hi) (hs ▸ hj) hv
  have hF : ∀ j < D.size, ∀ i < D.size, bget (fixT D w)[j]! i =
      @ite _ (val6 D i j = true ∧ fix6 D w i j = true) (Classical.propDecidable _) 1 0 := by
    intro j hj i hi
    unfold fixT
    rw [parr_get _ hj, bget_brow _ hi]
    simp only [Bool.and_eq_true]
    split_ifs <;> rfl
  refine Nat.ModEq.trans (Nat.ModEq.symm ?_) (Nat.mod_modEq _ _).symm
  refine (pairSum_modEq (G := fun i j => TT (isoW w hinv) (ψ6 D i j)) hR hF ?_ ?_ ?_).trans (congrArg (· % 256) ?_)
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
      show TT _ (ψ6 D _ _) = TT _ (ψ6 D i j)
      rw [k4 i hi j hj hv, TT_iso ρ k3]
  · rintro i hi j hj ⟨hv, -⟩
    exact bigIn_modEq R R' (fun i hi j hj hv => tabHH R hst m1 hF hf hi hj hv)
      (fun i hi j hj hv => tabHH R' hsu (σ := fun x => OrderDual.toDual (isoW w hinv (OrderDual.ofDual x)))
        (fun a b hab => m1 hab) hF (fun i hi j hj hv => hf i hi j hj hv) hi hj hv) hi hj hv
  · refine Eq.trans ?_ (R.sum fun c => @ite _ (isoW w hinv c = c) (Classical.propDecidable _) (TT (isoW w hinv) c) 0).symm
    refine sum_congr rfl fun j hj => sum_congr rfl fun i hi => ?_
    by_cases hv : val6 D i j = true
    · simp only [hv, true_and, if_true, hf i (mem_range.1 hi) j (mem_range.1 hj) hv]
      congr
    · simp [hv]

theorem card_bigTw128 {w : Word} {sy : List Word} {N N6 v : ℕ} (h : (bigTw w sy N N6).map (· % 128) = some v)
    (hN : Nat.card {f : Dedekind.D 6 // ∀ g ∈ wg [], gEl 6 g • f = f} = N6) :
    Nat.card {f : Dedekind.D 10 // ∀ g ∈ twGens [] w, gEl 10 g • f = f} ≡ v [MOD 128] := by
  obtain ⟨u, h1, rfl⟩ := Option.map_eq_some_iff.1 h
  exact ((card_bigTw h1 hN).of_dvd (by norm_num)).trans (Nat.mod_modEq _ _).symm

end Dedekind.Collapse
