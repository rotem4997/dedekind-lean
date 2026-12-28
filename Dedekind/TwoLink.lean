import Dedekind.TwoTwist

/-! # `twoL` counts fixed points of groups on ten variables -/

namespace Dedekind.Collapse

open Finset Dedekind.Gram Dedekind.Grid Dedekind.Fold

/-- the two flips, `w1` and `w2` acting on the other six variables, and the words `ws` there -/
def twoGens (ws : List Word) (w1 w2 : Word) : Gens := ((6, 7) :: w1, false) :: ((8, 9) :: w2, false) :: wg ws

lemma fix_wg {ws : List Word} (hw : ∀ w ∈ ws, WOk 6 w) (f : Dedekind.D 10) :
    (∀ g ∈ wg ws, gEl 10 g • f = f) ↔ ∀ u, splitEquiv 6 f u ∈ Lw ws := by
  unfold wg
  rw [List.forall_mem_map]
  have : ∀ w ∈ ws, (gEl 10 (w, false) • f = f ↔ ∀ u v, splitEquiv 6 f u (v ∘ wPerm 6 w) = splitEquiv 6 f u v) := by
    intro w hw'
    rw [fix_word (wok10 (hw w hw')), app_all]
    simp only [app_perm (hw w hw')]
    exact ⟨fun h u v => by rw [← vt_eta u]; exact h v _ _ _ _, fun h v p q r s => h _ v⟩
  exact ⟨fun h u w hw' v => (this w hw').1 (h w hw') u v, fun h w hw' => (this w hw').2 fun u v => h u w hw' v⟩

lemma fix_flip1 {w : Word} (hw : WOk 6 w) (f : Dedekind.D 10) : gEl 10 ((6, 7) :: w, false) • f = f ↔
    ∀ p q r s v, splitEquiv 6 f (vt q p r s) (v ∘ wPerm 6 w) = splitEquiv 6 f (vt p q r s) v := by
  have hw' : WOk 10 ((6, 7) :: w) := by
    intro t ht
    rcases List.mem_cons.1 ht with rfl | ht
    · decide
    · exact wok10 hw t ht
  rw [fix_word hw', app_all]
  have e : ∀ x : Fin 10 → Bool, x ∘ wPerm 10 ((6, 7) :: w) = (x ∘ wPerm 10 [(6, 7)]) ∘ wPerm 10 w := by
    intro x
    have : wPerm 10 ((6, 7) :: w) = wPerm 10 [(6, 7)] * wPerm 10 w := by simp [wPerm]
    rw [this]; rfl
  simp only [e, swap67, app_perm hw]
  exact ⟨fun h p q r s v => h v p q r s, fun h v p q r s => h p q r s v⟩

lemma fix_flip2 {w : Word} (hw : WOk 6 w) (f : Dedekind.D 10) : gEl 10 ((8, 9) :: w, false) • f = f ↔
    ∀ p q r s v, splitEquiv 6 f (vt p q s r) (v ∘ wPerm 6 w) = splitEquiv 6 f (vt p q r s) v := by
  have hw' : WOk 10 ((8, 9) :: w) := by
    intro t ht
    rcases List.mem_cons.1 ht with rfl | ht
    · decide
    · exact wok10 hw t ht
  rw [fix_word hw', app_all]
  have e : ∀ x : Fin 10 → Bool, x ∘ wPerm 10 ((8, 9) :: w) = (x ∘ wPerm 10 [(8, 9)]) ∘ wPerm 10 w := by
    intro x
    have : wPerm 10 ((8, 9) :: w) = wPerm 10 [(8, 9)] * wPerm 10 w := by simp [wPerm]
    rw [this]; rfl
  simp only [e, swap89, app_perm hw]
  exact ⟨fun h p q r s v => h v p q r s, fun h v p q r s => h p q r s v⟩

/-- maps to `E 6` with values in a sublattice -/
def liftA (S : Sublattice (E 6)) : {h : (Fin 4 → Bool) →o E 6 // ∀ u, h u ∈ S} ≃ ((Fin 4 → Bool) →o S) where
  toFun h := ⟨fun u => ⟨h.1 u, h.2 u⟩, fun _ _ hu => h.1.monotone hu⟩
  invFun h := ⟨⟨fun u => (h u).1, fun _ _ hu => h.monotone hu⟩, fun u => (h u).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

section
variable {ws : List Word} {N : ℕ} {D : Array UInt64} {H : Array ℕ}

/-- a checked table of positions is an involution of the lattice -/
lemma sg_iso (hl : latOk ws N D H = true) (hN : Nat.card {f : Dedekind.D 6 // ∀ g ∈ wg ws, gEl 6 g • f = f} = N)
    {sg : Array ℕ} {w : Word} (hs : sgOk D sg w = true) : WOk 6 w ∧ (∀ i < D.size, sg[i]! < D.size) ∧
    ∃ σ : Lw ws ≃o Lw ws, (∀ x, σ (σ x) = x) ∧ (∀ z, (σ z).1 = permIso (wPerm 6 w) z.1) ∧
      ∀ i < D.size, φw ws D sg[i]! = σ (φw ws D i) := by
  have hsp := latOk_spec hl
  simp only [sgOk, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq, beq_iff_eq, wordOk_iff,
    hsp.1] at hs
  obtain ⟨hw, hs⟩ := hs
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
  rw [hsp.1]
  exact ⟨hw, fun i hi => (hs i hi).1.1,
    { toFun := fun z => ⟨permIso (wPerm 6 w) z.1, hmem z⟩
      invFun := fun z => ⟨permIso (wPerm 6 w) z.1, hmem z⟩
      left_inv := fun z => Subtype.ext (hinv z)
      right_inv := fun z => Subtype.ext (hinv z)
      map_rel_iff' := (permIso (wPerm 6 w)).map_rel_iff },
    fun z => Subtype.ext (hinv z), fun _ => rfl, fun i hi => Subtype.ext (hφ i hi).symm⟩

end

/-- **Fixed points of a group that flips two pairs with twists, modulo 256.** -/
theorem card_twoL {ws : List Word} {w1 w2 : Word} {N v : ℕ} (h : twoL ws N w1 w2 = some v)
    (hN : Nat.card {f : Dedekind.D 6 // ∀ g ∈ wg ws, gEl 6 g • f = f} = N) :
    Nat.card {f : Dedekind.D 10 // ∀ g ∈ twoGens ws w1 w2, gEl 10 g • f = f} ≡ v [MOD 256] := by
  classical
  unfold twoL at h
  simp only at h
  generalize mkD ws = D at h
  generalize mkH D = H at h
  generalize sgT D H w1 = sg at h
  generalize sgT D H w2 = tg at h
  generalize mkIx D.size (fixd D.size sg) = ix1 at h
  generalize mkIx D.size (fixd D.size tg) = ix2 at h
  split_ifs at h with hl
  simp only [Bool.and_eq_true] at hl
  obtain ⟨⟨⟨⟨⟨hl, hs⟩, ht⟩, hc⟩, h1⟩, h2⟩ := hl
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at hc
  simp only [Option.some.injEq] at h
  have hsp := latOk_spec hl
  obtain ⟨hw1, s1, σ, hσ, σv, s2⟩ := sg_iso hl hN hs
  obtain ⟨hw2, t1, τ, hτ, τv, t2⟩ := sg_iso hl hN ht
  have hcomm : ∀ x, σ (τ x) = τ (σ x) := by
    intro x
    obtain ⟨i, hi⟩ := (φw_bij hl hN).2 x
    have hi : φw ws D i.1 = x := hi
    have hi' : i.1 < D.size := by rw [hsp.1]; exact i.2
    rw [← hi, ← t2 _ hi', ← s2 _ (t1 _ hi'), ← s2 _ hi', ← t2 _ (s1 _ hi'), hc _ hi']
  have flip : ∀ {ρ : Lw ws ≃o Lw ws} {w : Word}, (∀ x, ρ (ρ x) = x) → (∀ z, (ρ z).1 = permIso (wPerm 6 w) z.1) →
      ∀ a b : Lw ws, (∀ v, a.1 (v ∘ wPerm 6 w) = b.1 v) ↔ a = ρ b := by
    intro ρ w h3 h4 a b
    have e : (∀ v, a.1 (v ∘ wPerm 6 w) = b.1 v) ↔ ρ a = b := by
      rw [Subtype.ext_iff, h4]
      exact ⟨fun h => OrderHom.ext _ _ (funext h), fun h v => congrArg (fun k : E 6 => k v) h⟩
    rw [e]
    exact ⟨fun h => by rw [← h, h3], fun h => by rw [h, h3]⟩
  have hfix : ∀ f : Dedekind.D 10, (∀ g ∈ twoGens ws w1 w2, gEl 10 g • f = f) ↔
      ∃ hg : ∀ u, splitEquiv 6 f u ∈ Lw ws, Tw2 σ τ (liftA (Lw ws) ⟨splitEquiv 6 f, hg⟩) := by
    intro f
    unfold twoGens
    rw [List.forall_mem_cons, List.forall_mem_cons, fix_wg hsp.2.1, fix_flip1 hw1, fix_flip2 hw2]
    constructor
    · rintro ⟨h3, h4, h5⟩
      exact ⟨h5, fun p q r s => (flip hσ σv ⟨_, h5 _⟩ ⟨_, h5 _⟩).1 (h3 p q r s),
        fun p q r s => (flip hτ τv ⟨_, h5 _⟩ ⟨_, h5 _⟩).1 (h4 p q r s)⟩
    · rintro ⟨h5, h3, h4⟩
      exact ⟨fun p q r s => (flip hσ σv ⟨_, h5 _⟩ ⟨_, h5 _⟩).2 (h3 p q r s),
        fun p q r s => (flip hτ τv ⟨_, h5 _⟩ ⟨_, h5 _⟩).2 (h4 p q r s), h5⟩
  have e : {f : Dedekind.D 10 // ∀ g ∈ twoGens ws w1 w2, gEl 10 g • f = f} ≃ {g : (Fin 4 → Bool) →o Lw ws // Tw2 σ τ g} :=
    ((splitEquiv 6).subtypeEquiv (q := fun k => ∃ hg : ∀ u, k u ∈ Lw ws, Tw2 σ τ (liftA (Lw ws) ⟨k, hg⟩)) hfix).trans
      ((Equiv.subtypeSubtypeEquivSubtypeExists _ (fun k => Tw2 σ τ (liftA (Lw ws) k))).symm.trans
        ((liftA (Lw ws)).subtypeEquiv fun _ => Iff.rfl))
  rw [Nat.card_congr e, ← h]
  exact ((twoSum_modEq (mrep hl hN) (mrep' hl hN) σ τ hσ hτ hcomm s1 s2 t1 t2 h1 h2).symm).trans (Nat.mod_modEq _ _).symm

/-- the same modulo 128 -/
theorem card_twoL128 {ws : List Word} {w1 w2 : Word} {N v : ℕ} (h : (twoL ws N w1 w2).map (· % 128) = some v)
    (hN : Nat.card {f : Dedekind.D 6 // ∀ g ∈ wg ws, gEl 6 g • f = f} = N) :
    Nat.card {f : Dedekind.D 10 // ∀ g ∈ twoGens ws w1 w2, gEl 10 g • f = f} ≡ v [MOD 128] := by
  obtain ⟨u, h1, rfl⟩ := Option.map_eq_some_iff.1 h
  exact ((card_twoL h1 hN).of_dvd (by norm_num)).trans (Nat.mod_modEq _ _).symm

end Dedekind.Collapse
