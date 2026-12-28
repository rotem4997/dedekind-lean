import Dedekind.TwoLink
import DedekindTwo.TwoSym

/-! # Two commuting twists, with one representative for each orbit of the middle value -/

namespace Dedekind.Collapse

open Finset Dedekind.Gram Dedekind.Grid Dedekind.Fold

lemma redOk_spec {n : ℕ} {T : List (Array ℕ)} {R d : Array ℕ} (h : redOk n T R d = true) {F : ℕ → ℕ}
    (hT : ∀ s ∈ T, ∀ i < n, s[i]! < n ∧ F s[i]! = F i) : ∀ i < n, R[i]! < n ∧ R[R[i]!]! = R[i]! ∧ F R[i]! = F i := by
  simp only [redOk, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq, List.any_eq_true, Bool.and_eq_true,
    decide_eq_true_eq] at h
  have key : ∀ k, ∀ i < n, d[i]! ≤ k → R[i]! < n ∧ R[R[i]!]! = R[i]! ∧ F R[i]! = F i := by
    intro k
    induction k with
    | zero =>
      intro i hi hd
      rcases h i hi with h1 | ⟨s, _, _, h3⟩
      · rw [h1]; exact ⟨hi, h1, rfl⟩
      · omega
    | succ k ih =>
      intro i hi hd
      rcases h i hi with h1 | ⟨s, hs, h2, h3⟩
      · rw [h1]; exact ⟨hi, h1, rfl⟩
      · obtain ⟨h4, h5⟩ := hT s hs i hi
        have := ih s[i]! h4 (by omega)
        rwa [h2, h5] at this
  exact fun i hi => key _ i hi le_rfl

lemma redSum_modEq {n : ℕ} {T : List (Array ℕ)} {R d : Array ℕ} (h : redOk n T R d = true) {F G : ℕ → ℕ}
    (hT : ∀ s ∈ T, ∀ i < n, s[i]! < n ∧ G s[i]! = G i) (hF : ∀ i < n, F i ≡ G i [MOD 256]) :
    redSum n R F ≡ ∑ i ∈ range n, G i [MOD 256] := by
  unfold redSum
  simp only [sumTo_eq]
  refine sum_modEq fun i hi => ?_
  obtain ⟨h1, h2, h3⟩ := redOk_spec h hT i (mem_range.1 hi)
  rw [parr_get _ h1, h2]
  simp only [beq_self_eq_true, if_true]
  rw [← h3]
  exact (Nat.mod_modEq _ _).trans (hF _ h1)

section
variable {L : Type*} [Lattice L] [Fintype L]

open Classical in
/-- the term of the middle value `m` -/
noncomputable def FF2 (σ τ : L ≃o L) (m : L) : ℕ :=
  ∑ q : L, if σ q = q ∧ τ q = q then
      ∑ p : L, if σ p = p ∧ τ p = p then
        AA (fun x => σ x = x ∧ τ x = x) (fun c => σ c = c) (fun d => τ d = d) (m ⊓ q) (m ⊓ p) *
        AA (L := Lᵒᵈ) (fun x => σ x = x ∧ τ x = x) (fun d => τ d = d) (fun c => σ c = c)
          (OrderDual.toDual (m ⊔ q)) (OrderDual.toDual (m ⊔ p)) else 0 else 0

lemma bS_iso (ρ : L ≃o L) {S : L → Prop} (hS : ∀ c, S (ρ c) ↔ S c) (x u : L) : bS S (ρ x) (ρ u) = bS S x u := by
  classical
  unfold bS
  rw [← ρ.toEquiv.sum_comp]
  refine sum_congr rfl fun c _ => if_congr ?_ rfl rfl
  show S (ρ c) ∧ ρ x ≤ ρ c ∧ ρ c ≤ ρ u ↔ _
  rw [hS, ρ.le_iff_le, ρ.le_iff_le]

lemma AA_iso (ρ : L ≃o L) {S0 S1 S2 : L → Prop} (h0 : ∀ c, S0 (ρ c) ↔ S0 c) (h1 : ∀ c, S1 (ρ c) ↔ S1 c)
    (h2 : ∀ c, S2 (ρ c) ↔ S2 c) (u v : L) : AA S0 S1 S2 (ρ u) (ρ v) = AA S0 S1 S2 u v := by
  classical
  unfold AA
  rw [← ρ.toEquiv.sum_comp]
  refine sum_congr rfl fun x _ => if_congr (h0 x) ?_ rfl
  show bS S1 (ρ x) (ρ u) * bS S2 (ρ x) (ρ v) = _
  rw [bS_iso ρ h1, bS_iso ρ h2]

lemma FF2_iso (σ τ ρ : L ≃o L) (hs : ∀ x, σ (ρ x) = ρ (σ x)) (ht : ∀ x, τ (ρ x) = ρ (τ x)) (m : L) :
    FF2 σ τ (ρ m) = FF2 σ τ m := by
  classical
  have k1 : ∀ c, σ (ρ c) = ρ c ↔ σ c = c := fun c => by rw [hs, ρ.injective.eq_iff]
  have k2 : ∀ c, τ (ρ c) = ρ c ↔ τ c = c := fun c => by rw [ht, ρ.injective.eq_iff]
  have k0 : ∀ c, (σ (ρ c) = ρ c ∧ τ (ρ c) = ρ c) ↔ (σ c = c ∧ τ c = c) := fun c => and_congr (k1 c) (k2 c)
  unfold FF2
  rw [← ρ.toEquiv.sum_comp]
  refine sum_congr rfl fun q _ => if_congr (k0 q) ?_ rfl
  rw [← ρ.toEquiv.sum_comp]
  refine sum_congr rfl fun p _ => if_congr (k0 p) ?_ rfl
  show AA _ _ _ (ρ m ⊓ ρ q) (ρ m ⊓ ρ p) * AA (L := Lᵒᵈ) _ _ _ (OrderDual.toDual (ρ m ⊔ ρ q)) (OrderDual.toDual (ρ m ⊔ ρ p)) = _
  rw [← map_inf, ← map_inf, ← map_sup, ← map_sup]
  congr 1
  · exact AA_iso ρ k0 k1 k2 _ _
  · exact AA_iso (L := Lᵒᵈ) ρ.dual (fun c => k0 (OrderDual.ofDual c)) (fun c => k2 (OrderDual.ofDual c))
      (fun c => k1 (OrderDual.ofDual c)) (OrderDual.toDual (m ⊔ q)) (OrderDual.toDual (m ⊔ p))

variable {b : Bool} {D : Array UInt64} {H : Array ℕ} {φ : ℕ → L}

lemma twoIn_modEq (R : MRep true D H φ) (R' : MRep (L := Lᵒᵈ) false D H fun i => OrderDual.toDual (φ i))
    (σ τ : L ≃o L) (hσ : ∀ x, σ (σ x) = x) (hτ : ∀ x, τ (τ x) = x) (hc : ∀ x, σ (τ x) = τ (σ x))
    {sg tg ix1 ix2 : Array ℕ} (hs : ∀ i < D.size, sg[i]! < D.size) (hs' : ∀ i < D.size, φ sg[i]! = σ (φ i))
    (ht : ∀ i < D.size, tg[i]! < D.size) (ht' : ∀ i < D.size, φ tg[i]! = τ (φ i))
    (h1 : ixOk (fixd D.size sg) ix1 = true) (h2 : ixOk (fixd D.size tg) ix2 = true) {m : ℕ} (hm : m < D.size) :
    twoIn D H sg tg (sel D.size fun i => sg[i]! == i && tg[i]! == i) ix1 ix2
      (stab true D (sel D.size fun i => sg[i]! == i && tg[i]! == i) (fixd D.size sg) (fixd D.size tg))
      (stab false D (sel D.size fun i => sg[i]! == i && tg[i]! == i) (fixd D.size tg) (fixd D.size sg)) m ≡ FF2 σ τ (φ m) [MOD 256] := by
  classical
  have fx : ∀ {s : Array ℕ} {ρ : L ≃o L}, (∀ i < D.size, s[i]! < D.size) → (∀ i < D.size, φ s[i]! = ρ (φ i)) →
      ∀ i < D.size, (s[i]! == i) = true ↔ ρ (φ i) = φ i := by
    intro s ρ h h' i hi
    rw [beq_iff_eq, ← h' i hi]
    exact ⟨fun h => by rw [h], fun he => R.bij.injOn (by simpa using h i hi) (by simpa using hi) he⟩
  have g1 := fx hs hs'
  have g2 := fx ht ht'
  have g0 : ∀ i < D.size, (sg[i]! == i && tg[i]! == i) = true ↔ σ (φ i) = φ i ∧ τ (φ i) = φ i := fun i hi => by
    rw [Bool.and_eq_true, g1 i hi, g2 i hi]
  -- an invariant element is found in the list of invariant elements
  have loc : ∀ {s ix : Array ℕ} {ρ : L ≃o L}, (∀ i < D.size, (s[i]! == i) = true ↔ ρ (φ i) = φ i) →
      ixOk (fixd D.size s) ix = true → ∀ i < D.size, ρ (φ i) = φ i →
      ix[i]! < (sel D.size fun i => s[i]! == i).size ∧ (sel D.size fun i => s[i]! == i)[ix[i]!]! = i := by
    intro s ix ρ g h i hi hf
    obtain ⟨t, h3, h4⟩ := sel_ex (P := fun i => s[i]! == i) hi ((g i hi).2 hf)
    have := ixOk_get (f := sel D.size fun i => s[i]! == i) h h3
    rw [h4] at this
    rw [this]; exact ⟨h3, h4⟩
  unfold twoIn FF2
  simp only
  rw [sumTo_eq, R.sum]
  have e0 : ∀ F : ℕ → ℕ, ∑ i ∈ range D.size, (if σ (φ i) = φ i ∧ τ (φ i) = φ i then F i else 0) =
      ∑ t ∈ range (sel D.size fun i => sg[i]! == i && tg[i]! == i).size, F (sel D.size fun i => sg[i]! == i && tg[i]! == i)[t]! := by
    intro F
    rw [sel_sum]
    exact sum_congr rfl fun i hi => if_congr (g0 i (mem_range.1 hi)).symm rfl rfl
  rw [e0 fun q => ∑ p : L, if σ p = p ∧ τ p = p then
        AA (fun x => σ x = x ∧ τ x = x) (fun c => σ c = c) (fun d => τ d = d) (φ m ⊓ φ q) (φ m ⊓ p) *
        AA (L := Lᵒᵈ) (fun x => σ x = x ∧ τ x = x) (fun d => τ d = d) (fun c => σ c = c)
          (OrderDual.toDual (φ m ⊔ φ q)) (OrderDual.toDual (φ m ⊔ p)) else 0]
  refine sum_modEq fun t ht0 => ?_
  have ht0 := mem_range.1 ht0
  rw [rowLoop_eq, zero_add, R.sum, e0 fun p =>
        AA (fun x => σ x = x ∧ τ x = x) (fun c => σ c = c) (fun d => τ d = d)
          (φ m ⊓ φ (sel D.size fun i => sg[i]! == i && tg[i]! == i)[t]!) (φ m ⊓ φ p) *
        AA (L := Lᵒᵈ) (fun x => σ x = x ∧ τ x = x) (fun d => τ d = d) (fun c => σ c = c)
          (OrderDual.toDual (φ m ⊔ φ (sel D.size fun i => sg[i]! == i && tg[i]! == i)[t]!)) (OrderDual.toDual (φ m ⊔ φ p))]
  refine sum_modEq fun r hr => ?_
  have hr := mem_range.1 hr
  rw [zero_add, ofFn_get _ ht0, ofFn_get _ ht0, ofFn_get _ hr, ofFn_get _ hr]
  simp only
  obtain ⟨q1, q2⟩ := sel_get ht0
  obtain ⟨p1, p2⟩ := sel_get hr
  rw [g0 _ q1] at q2
  rw [g0 _ p1] at p2
  generalize (sel D.size fun i => sg[i]! == i && tg[i]! == i)[t]! = q at q1 q2 ⊢
  generalize (sel D.size fun i => sg[i]! == i && tg[i]! == i)[r]! = p at p1 p2 ⊢
  -- the places of the four bounds
  have low : ∀ {s ix : Array ℕ} {ρ : L ≃o L}, (∀ x, ρ (ρ x) = x) → (∀ i < D.size, s[i]! < D.size) → (∀ i < D.size, φ s[i]! = ρ (φ i)) →
      ixOk (fixd D.size s) ix = true → ∀ z < D.size, ρ (φ z) = φ z → ∃ k, k = ix[posOf H (D[posOf H (D[m]! &&& D[s[m]!]!)]! &&& D[z]!)]! ∧
        k < (sel D.size fun i => s[i]! == i).size ∧ φ (sel D.size fun i => s[i]! == i)[k]! = φ m ⊓ ρ (φ m) ⊓ φ z := by
    intro s ix ρ h3 h4 h5 h6 z hz hf
    have a1 := R.mtlt m hm _ (h4 m hm)
    have a2 := R.hmt m hm _ (h4 m hm)
    have a3 := R.mtlt _ a1 z hz
    have a4 := R.hmt _ a1 z hz
    rw [a2, h5 m hm] at a4
    simp only [opB, if_true] at a1 a2 a3 a4
    obtain ⟨a5, a6⟩ := loc (fx h4 h5) h6 _ a3 (by
      rw [a4, map_inf, map_inf, h3, hf, inf_comm (ρ (φ m))])
    exact ⟨_, rfl, a5, by rw [a6, a4]⟩
  have high : ∀ {s ix : Array ℕ} {ρ : L ≃o L}, (∀ x, ρ (ρ x) = x) → (∀ i < D.size, s[i]! < D.size) → (∀ i < D.size, φ s[i]! = ρ (φ i)) →
      ixOk (fixd D.size s) ix = true → ∀ z < D.size, ρ (φ z) = φ z → ∃ k, k = ix[posOf H (D[posOf H (D[m]! ||| D[s[m]!]!)]! ||| D[z]!)]! ∧
        k < (sel D.size fun i => s[i]! == i).size ∧ φ (sel D.size fun i => s[i]! == i)[k]! = φ m ⊔ ρ (φ m) ⊔ φ z := by
    intro s ix ρ h3 h4 h5 h6 z hz hf
    have a1 := R'.mtlt m hm _ (h4 m hm)
    have a2 : φ _ = φ m ⊔ φ s[m]! := congrArg OrderDual.ofDual (R'.hmt m hm _ (h4 m hm))
    have a3 := R'.mtlt _ a1 z hz
    have a4 : φ _ = φ _ ⊔ φ z := congrArg OrderDual.ofDual (R'.hmt _ a1 z hz)
    rw [a2, h5 m hm] at a4
    simp only [opB, Bool.false_eq_true, if_false] at a1 a2 a3 a4
    obtain ⟨a5, a6⟩ := loc (fx h4 h5) h6 _ a3 (by
      rw [a4, map_sup, map_sup, h3, hf, sup_comm (ρ (φ m))])
    exact ⟨_, rfl, a5, by rw [a6, a4]⟩
  have clo : ∀ {ρ : L ≃o L} {z : L}, ∀ c, ρ c = c → (c ≤ φ m ⊓ ρ (φ m) ⊓ z ↔ c ≤ φ m ⊓ z) := by
    intro ρ z c h3
    simp only [le_inf_iff]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, by have := ρ.monotone h.1; rwa [h3] at this⟩, h.2⟩⟩
  have chi : ∀ {ρ : L ≃o L} {z : L}, ∀ c, ρ c = c → (φ m ⊔ ρ (φ m) ⊔ z ≤ c ↔ φ m ⊔ z ≤ c) := by
    intro ρ z c h3
    simp only [sup_le_iff]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, by have := ρ.monotone h.1; rwa [h3] at this⟩, h.2⟩⟩
  obtain ⟨k1, e1, l1, m1⟩ := low hσ hs hs' h1 q q1 q2.1
  obtain ⟨k2, e2, l2, m2⟩ := low hτ ht ht' h2 p p1 p2.2
  obtain ⟨k3, e3, l3, m3⟩ := high hσ hs hs' h1 p p1 p2.1
  obtain ⟨k4, e4, l4, m4⟩ := high hτ ht ht' h2 q q1 q2.2
  rw [← e1, ← e2, ← e3, ← e4]
  refine Nat.ModEq.mul ?_ ?_
  · refine (stab_get R (S0 := fun x => σ x = x ∧ τ x = x) (S1 := fun c => σ c = c) (S2 := fun d => τ d = d) g0 g1 g2 l1 l2).trans ?_
    rw [m1, m2]
    exact congrArg (· % 256) (AA_core clo clo)
  · refine (stab_get R' (S0 := fun x => σ (OrderDual.ofDual x) = x ∧ τ (OrderDual.ofDual x) = x)
      (S1 := fun d => τ (OrderDual.ofDual d) = d) (S2 := fun c => σ (OrderDual.ofDual c) = c) g0 g2 g1 l4 l3).trans ?_
    rw [m4, m3]
    exact congrArg (· % 256) (AA_core (L := Lᵒᵈ) (fun c h => chi (OrderDual.ofDual c) h) (fun c h => chi (OrderDual.ofDual c) h))

end

/-- **Fixed points of a group that flips two pairs with twists, modulo 256, with symmetries.** -/
theorem card_twoLR {ws : List Word} {w1 w2 : Word} {sy : List Word} {N v : ℕ} (h : twoLR ws N w1 w2 sy = some v)
    (hN : Nat.card {f : Dedekind.D 6 // ∀ g ∈ wg ws, gEl 6 g • f = f} = N) :
    Nat.card {f : Dedekind.D 10 // ∀ g ∈ twoGens ws w1 w2, gEl 10 g • f = f} ≡ v [MOD 256] := by
  classical
  unfold twoLR at h
  simp only at h
  generalize mkD ws = D at h
  generalize mkH D = H at h
  generalize sgT D H w1 = sg at h
  generalize sgT D H w2 = tg at h
  generalize mkIx D.size (fixd D.size sg) = ix1 at h
  generalize mkIx D.size (fixd D.size tg) = ix2 at h
  generalize mkRed D.size (sy.map (sgT D H)) = Rd at h
  split_ifs at h with hl
  simp only [Bool.and_eq_true] at hl
  obtain ⟨⟨⟨⟨⟨⟨⟨hl, hs⟩, ht⟩, hc⟩, h1⟩, h2⟩, hy⟩, hR⟩ := hl
  simp only [commOk, List.all_eq_true, List.mem_range, beq_iff_eq] at hc
  simp only [List.all_eq_true, Bool.and_eq_true] at hy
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
  rw [count_two σ τ hσ hτ hcomm, (mrep hl hN).sum]
  refine (Nat.ModEq.trans (redSum_modEq hR (G := fun m => FF2 σ τ (φw ws D m)) ?_ fun m hm => ?_).symm
    (Nat.mod_modEq _ _).symm)
  · intro s hs'
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hs'
    obtain ⟨⟨h3, h4⟩, h5⟩ := hy w hw
    simp only [commOk, List.all_eq_true, List.mem_range, beq_iff_eq] at h4 h5
    obtain ⟨-, r1, ρ, -, -, r2⟩ := sg_iso hl hN h3
    refine fun i hi => ⟨r1 i hi, ?_⟩
    have ex : ∀ x, ∃ k < D.size, φw ws D k = x := fun x => by
      obtain ⟨k, hk⟩ := (φw_bij hl hN).2 x
      exact ⟨k.1, by rw [hsp.1]; exact k.2, hk⟩
    show FF2 σ τ (φw ws D _) = FF2 σ τ (φw ws D i)
    rw [r2 i hi]
    refine FF2_iso σ τ ρ (fun x => ?_) (fun x => ?_) _
    · obtain ⟨k, hk, rfl⟩ := ex x
      rw [← r2 k hk, ← s2 _ (r1 k hk), ← s2 k hk, ← r2 _ (s1 k hk), h4 k hk]
    · obtain ⟨k, hk, rfl⟩ := ex x
      rw [← r2 k hk, ← t2 _ (r1 k hk), ← t2 k hk, ← r2 _ (t1 k hk), h5 k hk]
  · exact twoIn_modEq (mrep hl hN) (mrep' hl hN) σ τ hσ hτ hcomm s1 s2 t1 t2 h1 h2 hm

/-- the same modulo 128 -/
theorem card_twoLR128 {ws : List Word} {w1 w2 : Word} {sy : List Word} {N v : ℕ} (h : (twoLR ws N w1 w2 sy).map (· % 128) = some v)
    (hN : Nat.card {f : Dedekind.D 6 // ∀ g ∈ wg ws, gEl 6 g • f = f} = N) :
    Nat.card {f : Dedekind.D 10 // ∀ g ∈ twoGens ws w1 w2, gEl 10 g • f = f} ≡ v [MOD 128] := by
  obtain ⟨u, h1, rfl⟩ := Option.map_eq_some_iff.1 h
  exact ((card_twoLR h1 hN).of_dvd (by norm_num)).trans (Nat.mod_modEq _ _).symm

end Dedekind.Collapse
