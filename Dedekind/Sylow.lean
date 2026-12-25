import Dedekind.Family
import Dedekind.Link

/-!
# Soundness of certificates

`Cert.sound`: if `Cert.check` accepts and the fixed-point counts of the representatives are proved,
then `M n ≡ ρ (mod p^k)`.
-/

namespace Dedekind

lemma wPerm_val {n : ℕ} {w : Word} (hw : WOk n w) (j : Fin n) : ((wPerm n w j : Fin n) : ℕ) = wIdx w j := by
  induction w with
  | nil => rfl
  | cons t w ih =>
    have ht := hw t (by simp)
    have := ih fun s hs => hw s (by simp [hs])
    simp only [wPerm, List.map_cons, List.prod_cons, dif_pos ht, Equiv.Perm.mul_apply, wIdx, List.foldr_cons] at this ⊢
    rw [Equiv.swap_apply_def, ← this]
    simp only [Fin.ext_iff]
    split_ifs <;> rfl

lemma wordOk_iff {n : ℕ} {w : Word} : wordOk n w = true ↔ WOk n w := by simp [wordOk, WOk]

lemma wIdx_lt {n : ℕ} {w : Word} (hw : WOk n w) {j : ℕ} (hj : j < n) : wIdx w j < n := by
  have := wPerm_val hw ⟨j, hj⟩
  simp only at this
  rw [← this]; exact Fin.is_lt _

lemma gEl_ext {n : ℕ} {a b : Word × Bool} (g : Γ n) (ha : WOk n a.1) (hd : a.2 = b.2)
    (hg : (gEl n b).2 = g.2) (h : ∀ x : Fin n, wIdx a.1 x = (g.1 x : ℕ)) : gEl n a = g := by
  apply Prod.ext
  · apply Equiv.ext
    intro x
    apply Fin.ext
    rw [← h x]
    exact wPerm_val ha x
  · rw [← hg]; simp [gEl, hd]

lemma gEl_snd_mul {n : ℕ} (a b : Word × Bool) (w : Word) :
    (gEl n (w, a.2 ^^ b.2)).2 = (gEl n a).2 * (gEl n b).2 := by
  obtain ⟨_, a⟩ := a
  obtain ⟨_, b⟩ := b
  cases a <;> cases b <;> simp [gEl]

section table
variable {n : ℕ} {words : Array (Word × Bool)} {T : Array (Array ℕ)}

lemma img_get {i x : ℕ} (hi : i < words.size) (hx : x < n) :
    (((words.map fun w => (Array.range n).map (wIdx w.1)).getD i #[]).getD x 0) = wIdx (words.getD i ([], false)).1 x := by
  simp [Array.getD, hi, hx]

lemma tableOk_spec (h : tableOk n words T = true) :
    0 < words.size ∧ (∀ i < words.size, WOk n (words.getD i ([], false)).1) ∧
    (∀ i < words.size, ∀ j < words.size, look T i j < words.size ∧
      gEl n (words.getD (look T i j) ([], false)) = gEl n (words.getD i ([], false)) * gEl n (words.getD j ([], false))) ∧
    (∀ i < words.size, ∀ j < words.size, gEl n (words.getD i ([], false)) = gEl n (words.getD j ([], false)) → i = j) := by
  simp only [tableOk, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq, beq_iff_eq,
    Bool.or_eq_true, bne_iff_ne, List.any_eq_true, wordOk_iff] at h
  obtain ⟨⟨⟨hpos, hw⟩, hmul⟩, hdist⟩ := h
  refine ⟨hpos, hw, fun i hi j hj => ?_, ?_⟩
  · obtain ⟨⟨hlt, hd⟩, hx⟩ := hmul i hi j hj
    refine ⟨hlt, gEl_ext (b := ([], (words.getD i ([], false)).2 ^^ (words.getD j ([], false)).2)) _ (hw _ hlt) hd
      (gEl_snd_mul _ _ _) fun x => ?_⟩
    have h1 := hx x x.2
    rw [img_get hlt x.2, img_get hj x.2, img_get hi (wIdx_lt (hw j hj) x.2)] at h1
    rw [h1]
    show _ = ((wPerm n _ (wPerm n _ x) : Fin n) : ℕ)
    rw [wPerm_val (hw i hi), wPerm_val (hw j hj)]
  · have key : ∀ i < words.size, ∀ j < i, gEl n (words.getD i ([], false)) ≠ gEl n (words.getD j ([], false)) := by
      intro i hi j hj he
      have hj' : j < words.size := by omega
      rcases hdist i hi j hj with h1 | ⟨x, hx, h1⟩
      · apply h1
        have := congrArg (fun g : Γ n => g.2 true) he
        simp only [(gEl_snd n _ _).1] at this
        simpa using this
      · rw [img_get hi hx, img_get hj' hx] at h1
        apply h1
        have := congrArg (fun g : Γ n => ((g.1 ⟨x, hx⟩ : Fin n) : ℕ)) he
        simp only [gEl] at this
        rw [wPerm_val (hw i hi), wPerm_val (hw j hj')] at this
        exact this
    intro i hi j hj he
    rcases lt_trichotomy i j with h1 | h1 | h1
    · exact absurd he.symm (key j hj i h1)
    · exact h1
    · exact absurd he (key i hi j h1)

/-- the listed elements form a subgroup of `Γ n` -/
lemma exists_group (h : tableOk n words T = true) : ∃ (H : Subgroup (Γ n)) (el : ℕ → H),
    EnumG el words.size T ∧ ∀ i < words.size, ((el i : H) : Γ n) = gEl n (words.getD i ([], false)) := by
  obtain ⟨hpos, -, hmul, hinj⟩ := tableOk_spec h
  let P : Subsemigroup (Γ n) :=
    { carrier := {g | ∃ i < words.size, gEl n (words.getD i ([], false)) = g}
      mul_mem' := by
        rintro _ _ ⟨i, hi, rfl⟩ ⟨j, hj, rfl⟩
        exact ⟨_, (hmul i hi j hj).1, (hmul i hi j hj).2⟩ }
  have hpow : ∀ g ∈ P, ∀ k : ℕ, g^(k+1) ∈ P := by
    intro g hg k
    induction k with
    | zero => simpa using hg
    | succ k ih => rw [pow_succ]; exact P.mul_mem ih hg
  have hinv : ∀ g ∈ P, g⁻¹ ∈ P ∧ 1 ∈ P := by
    intro g hg
    have ho := orderOf_pos g
    have h1 : (1 : Γ n) ∈ P := by
      have := hpow g hg (orderOf g - 1)
      rwa [Nat.sub_add_cancel ho, pow_orderOf_eq_one] at this
    refine ⟨?_, h1⟩
    rcases Nat.lt_or_ge 1 (orderOf g) with h2 | h2
    · have := hpow g hg (orderOf g - 2)
      have e : g^(orderOf g - 2 + 1) = g⁻¹ := by
        rw [eq_inv_iff_mul_eq_one, ← pow_succ, show orderOf g - 2 + 1 + 1 = orderOf g by omega, pow_orderOf_eq_one]
      rwa [e] at this
    · have : g = 1 := orderOf_eq_one_iff.1 (by omega)
      subst this; simpa using hg
  have h0 : gEl n (words.getD 0 ([], false)) ∈ P := ⟨0, hpos, rfl⟩
  let H : Subgroup (Γ n) := { P with one_mem' := (hinv _ h0).2, inv_mem' := fun {g} hg => (hinv g hg).1 }
  let el : ℕ → H := fun i => if hi : i < words.size then ⟨gEl n (words.getD i ([], false)), ⟨i, hi, rfl⟩⟩ else 1
  have hel : ∀ i < words.size, ((el i : H) : Γ n) = gEl n (words.getD i ([], false)) := by
    intro i hi; simp only [el, dif_pos hi]
  refine ⟨H, el, ⟨?_, ?_, ?_, ?_⟩, hel⟩
  · intro i hi j hj he
    exact hinj i hi j hj (by rw [← hel i hi, ← hel j hj, he])
  · rintro ⟨g, i, hi, rfl⟩
    exact ⟨i, hi, Subtype.ext (hel i hi)⟩
  · exact fun i hi j hj => (hmul i hi j hj).1
  · intro i hi j hj
    apply Subtype.ext
    rw [hel _ (hmul i hi j hj).1, (hmul i hi j hj).2, Subgroup.coe_mul, hel i hi, hel j hj]

end table

/-- A permutation-with-duality that maps a point to its complement has no fixed function (easy half of the
vanishing lemma; for a pure group this goes back to Isbell and Cameron–Frankl–Kantor 1989). -/
lemma no_fixed {n : ℕ} {w : Word × Bool} (hw : WOk n w.1) (hd : w.2 = true) {x : ℕ}
    (hx : ∀ j < n, x.testBit (wIdx w.1 j) ≠ x.testBit j) (f : D n) : gEl n w • f ≠ f := by
  intro h
  have h1 := congrArg (fun f : D n => f.1 (dec n x)) h
  simp only [smul_apply, (gEl_snd n w _).1, hd] at h1
  have e : (fun i => (gEl n w).2⁻¹ (dec n x ((gEl n w).1 i))) = dec n x := by
    funext i
    rw [(gEl_snd n w _).2, hd]
    show (x.testBit ((wPerm n w.1 i : Fin n) : ℕ) ^^ true) = x.testBit i
    rw [wPerm_val hw]
    have := hx i i.2
    cases h2 : x.testBit (wIdx w.1 i) <;> cases h3 : x.testBit i <;> simp_all
  rw [e] at h1
  cases h2 : f.1 (dec n x) <;> simp [h2] at h1

lemma foldl_sum {α : Type*} (l : List α) (f : α → ℤ) (s : ℤ) : l.foldl (fun s a => s + f a) s = s + (l.map f).sum := by
  induction l generalizing s with
  | nil => simp
  | cons a l ih => rw [List.foldl_cons, ih, List.map_cons, List.sum_cons, add_assoc]

lemma foldl_sum_if {α : Type*} (l : List α) (P : α → Prop) [DecidablePred P] (f : α → ℤ) (s : ℤ) :
    l.foldl (fun s a => if P a then s + f a else s) s = s + (l.map fun a => if P a then f a else 0).sum := by
  induction l generalizing s with
  | nil => simp
  | cons a l ih =>
    rw [List.foldl_cons, ih, List.map_cons, List.sum_cons]
    split_ifs <;> ring

lemma fixOk_sound {C : Cert} {R : Reps} {E : Entry} (h : C.fixOk R E = true)
    (hR : ∀ r ∈ R.toList, Nat.card {f : D C.n // ∀ g ∈ r.1, gEl C.n g • f = f} = r.2)
    {H : Subgroup (Γ C.n)} {el : ℕ → H} (_hen : EnumG el C.words.size T)
    (hel : ∀ i < C.words.size, ((el i : H) : Γ C.n) = gEl C.n (C.words.getD i ([], false)))
    (hW : ∀ i < C.words.size, WOk C.n (C.words.getD i ([], false)).1)
    {S : Subgroup H} (hS : Rep el C.words.size E.mask S)
    (hgs : ∀ g ∈ E.gens, g < C.words.size)
    (hcl : Subgroup.closure {g | ∃ i ∈ E.gens, el i = g} = S) :
    Nat.card (MulAction.fixedPoints S (D C.n)) = Cert.fix R E := by
  unfold Cert.fixOk at h
  unfold Cert.fix
  cases hr : E.rep with
  | none =>
    simp only [hr, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, bne_iff_ne, Cert.w] at h
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, -⟩, h5⟩ := h
    rw [Nat.card_eq_zero]
    refine Or.inl ⟨fun f => ?_⟩
    have h6 : (⟨el E.wit.1, (hS _ h1).1 h2⟩ : S) • f.1 = f.1 := f.2 _
    apply no_fixed (hW _ h1) h3 h5 f.1
    rw [← hel _ h1]; exact h6
  | some r =>
    simp only [hr, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, beq_iff_eq, Cert.w,
      wordOk_iff] at h
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
    simp only
    have hmem : R.getD r ([], 0) ∈ R.toList := by
      simp [Array.getD, h1]
    rw [← hR _ hmem]
    set K := (R.getD r ([], 0)).1 with hK
    -- the conjugating element
    let c : Γ C.n := gEl C.n (E.conj, false)
    have hKok : ∀ g ∈ K, WOk C.n g.1 := by
      intro g hg t ht
      simp only [gensOk, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h2
      exact h2 g hg t ht
    have hconj : ∀ p ∈ K.zip E.gens, c * gEl C.n p.1 = ((el p.2 : H) : Γ C.n) * c := by
      rintro ⟨a, g⟩ hp
      have hg := hgs g (List.of_mem_zip hp).2
      have ha := hKok a (List.of_mem_zip hp).1
      obtain ⟨h6, h7⟩ := h5 _ hp
      simp only at h6 h7 ⊢
      rw [hel g hg]
      apply Prod.ext
      · apply Equiv.ext
        intro x
        apply Fin.ext
        have := h7 x x.2
        show ((wPerm _ _ (wPerm _ _ x) : Fin C.n) : ℕ) = ((wPerm _ _ (wPerm _ _ x) : Fin C.n) : ℕ)
        rw [wPerm_val h3, wPerm_val ha, wPerm_val (hW g hg), wPerm_val h3]
        exact this
      · simp [c, gEl, h6]
    have hfix : ∀ f : D C.n, c • f ∈ MulAction.fixedPoints S (D C.n) ↔ ∀ g ∈ K, gEl C.n g • f = f := by
      intro f
      constructor
      · intro hf g hg
        obtain ⟨l, hl, rfl⟩ := List.getElem_of_mem hg
        have hl' : l < E.gens.length := h4 ▸ hl
        have hz : (K[l], E.gens[l]) ∈ K.zip E.gens := by
          rw [← List.getElem_zip (h := by simp [hl, hl'])]; exact List.getElem_mem _
        have h6 := hconj _ hz
        have hS' : el E.gens[l] ∈ S := hcl ▸ Subgroup.subset_closure ⟨_, List.getElem_mem hl', rfl⟩
        have h7 : (el E.gens[l] : Γ C.n) • c • f = c • f := hf ⟨_, hS'⟩
        rw [smul_smul, ← h6, mul_smul] at h7
        exact smul_left_cancel c h7
      · intro hf
        have hle : S ≤ (MulAction.stabilizer H (c • f)) := by
          rw [← hcl, Subgroup.closure_le]
          rintro _ ⟨i, hi, rfl⟩
          obtain ⟨l, hl', rfl⟩ := List.getElem_of_mem hi
          have hl : l < K.length := h4 ▸ hl'
          have hz : (K[l], E.gens[l]) ∈ K.zip E.gens := by
            rw [← List.getElem_zip (h := by simp [hl, hl'])]; exact List.getElem_mem _
          have h6 := hconj _ hz
          show (el E.gens[l] : Γ C.n) • c • f = c • f
          rw [smul_smul, ← h6, mul_smul, hf _ (List.getElem_mem hl)]
        rintro ⟨g, hg⟩
        exact hle hg
    refine Nat.card_congr (Equiv.symm ?_)
    exact (MulAction.toPerm c).subtypeEquiv fun f => (hfix f).symm

open Classical in
theorem Cert.sound (C : Cert) [hp : Fact C.p.Prime] (R : Reps) (ρ : ℤ) (h : C.check R ρ = true)
    (hR : ∀ r ∈ R.toList, Nat.card {f : D C.n // ∀ g ∈ r.1, gEl C.n g • f = f} = r.2) :
    (M C.n : ℤ) ≡ ρ [ZMOD (C.p : ℤ)^C.k] := by
  unfold Cert.check at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_map, forall_exists_index, and_imp,
    Prod.forall, Prod.mk.injEq, Bool.or_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hN, hT⟩, hid⟩, hfull⟩, hent⟩, hsum⟩ := h
  set T := mkTable C.n C.words with hTdef
  obtain ⟨hpos, hW, -, -⟩ := tableOk_spec hT
  obtain ⟨H, el, hen, hel⟩ := exists_group hT
  have hcard : Nat.card H = C.p ^ C.e := by
    have h1 : Rep el C.words.size (maskOf C.words.size fun _ => true) (⊤ : Subgroup H) :=
      fun i hi => by rw [testBit_maskOf]; simp [hi]
    have h2 := rep_card hen h1
    have h3 : bits C.words.size (maskOf C.words.size fun _ => true) = List.range C.words.size := by
      unfold bits
      rw [List.filter_eq_self]
      intro i hi
      rw [testBit_maskOf]; exact ⟨List.mem_range.1 hi, rfl⟩
    rw [h3, List.length_range, hN] at h2
    rw [← h2]; exact (Nat.card_congr Subgroup.topEquiv.toEquiv).symm
  have hG : IsPGroup C.p H := IsPGroup.of_card hcard
  have hid1 : el 0 = 1 := by
    have := hen.mul 0 hpos 0 hpos
    rw [hid] at this
    exact (mul_eq_left.1 this.symm)
  have hent' := fun E (hE : E ∈ C.entries.toList) => hent E _ E hE rfl rfl
  have hrep : ∀ E ∈ C.entries.toList, ∃ S : Subgroup H, Rep el C.words.size E.mask S :=
    fun E hE => exists_rep hen (hent' E hE).1.1.1.1.1.1
  -- the family indexed by positions in the list
  let L := C.entries.toList
  let K : Fin L.length → Subgroup H := fun i => (hrep L[i] (List.getElem_mem _)).choose
  have hK : ∀ i, Rep el C.words.size (L[i]).mask (K i) := fun i => (hrep L[i] (List.getElem_mem _)).choose_spec
  have hindex : ∀ (E) (hE : E ∈ L) (S : Subgroup H), Rep el C.words.size E.mask S →
      S.index * (bits C.words.size E.mask).length = C.words.size := by
    intro E hE S hS
    rw [← rep_card hen hS, mul_comm, S.card_mul_index, hcard, hN]
  have hbpos : ∀ (E) (hE : E ∈ L) (S : Subgroup H), Rep el C.words.size E.mask S →
      0 < (bits C.words.size E.mask).length := by
    intro E hE S hS
    rw [← rep_card hen hS]; exact Nat.card_pos
  have hknown : ∀ m, ((C.entries.toList.map Entry.mask).any (· == m)) = true ↔ ∃ E ∈ L, E.mask = m := by
    intro m
    rw [List.any_eq_true]
    constructor
    · rintro ⟨x, hx, h1⟩
      obtain ⟨E, hE, rfl⟩ := List.mem_map.1 hx
      exact ⟨E, hE, beq_iff_eq.1 h1⟩
    · rintro ⟨E, hE, h1⟩
      exact ⟨_, List.mem_map.2 ⟨E, hE, rfl⟩, beq_iff_eq.2 h1⟩
  have hcomplete := family_complete (k := C.k) hen hG hpos hid1
    (known := fun m => (C.entries.toList.map Entry.mask).any (· == m)) hfull (by
      intro m hm M hM hlt
      obtain ⟨E, hE, rfl⟩ := (hknown m).1 hm
      have h1 := hent' E hE
      refine ⟨E.gens, labFun (label C.words.size C.p T 0 E.gens), h1.1.1.1.1.2, ?_⟩
      rcases h1.1.1.2 with h2 | h2
      · exfalso
        have h3 := hindex E hE M hM
        have h4 := hbpos E hE M hM
        have h2 : C.p ^ C.k * (bits C.words.size E.mask).length ≤ M.index * (bits C.words.size E.mask).length * C.p := by
          rw [h3]; exact h2
        have h5 : M.index * C.p * (bits C.words.size E.mask).length < C.p^C.k * (bits C.words.size E.mask).length :=
          Nat.mul_lt_mul_of_pos_right hlt h4
        have h6 : M.index * (bits C.words.size E.mask).length * C.p = M.index * C.p * (bits C.words.size E.mask).length := by ring
        omega
      · exact h2)
  have hmain := small_orbit (X := D C.n) (k := C.k) hG (Finset.univ : Finset (Fin L.length)) K
    (fun i => (L[i]).wt) (by
      intro i _
      have h1 := (hent' L[i] (List.getElem_mem _)).1.1.1.2
      have h2 : (K i).index * (bits C.words.size (L[i]).mask).length < C.p ^ C.k * (bits C.words.size (L[i]).mask).length := by
        exact lt_of_eq_of_lt (hindex _ (List.getElem_mem _) _ (hK i)) h1
      exact lt_of_mul_lt_mul_right h2 (Nat.zero_le _)) (by
      intro S hS
      obtain ⟨j, hj⟩ := hG.index S
      have hjk : j < C.k := by
        rw [hj] at hS; exact (Nat.pow_lt_pow_iff_right hp.out.one_lt).1 hS
      obtain ⟨m, hm, hmS⟩ := hcomplete j hjk S hj
      obtain ⟨E, hE, rfl⟩ := (hknown m).1 hm
      have h1 := (hent' E hE).1.2
      rw [foldl_sum_if, zero_add] at h1
      rw [← h1, Finset.sum_filter, ← Fin.sum_univ_fun_getElem]
      apply Finset.sum_congr rfl
      intro i _
      have h2 : K i ≤ S ↔ (L[i]).mask &&& E.mask = (L[i]).mask := by
        rw [rep_le hen (hK i) hmS]
        constructor
        · intro h3
          apply Nat.eq_of_testBit_eq
          intro b
          rw [Nat.testBit_and]
          by_cases hb : (L[i]).mask.testBit b = true
          · have hbN : b < C.words.size := by
              have h4 := (hent' L[i] (List.getElem_mem _)).1.1.1.1.1.2
              by_contra hc
              rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le h4 (Nat.pow_le_pow_right (by norm_num) (not_lt.1 hc)))] at hb
              simp at hb
            rw [h3 b hbN hb, hb]; rfl
          · rw [Bool.not_eq_true] at hb; rw [hb]; rfl
        · intro h3 b _ hb
          rw [← h3, Nat.testBit_and, Bool.and_eq_true] at hb
          exact hb.2
      simp only [h2]
      rfl)
  -- replace the fixed-point numbers by the certified values
  have hterm : ∀ i : Fin L.length, (L[i]).wt * (Nat.card (MulAction.fixedPoints (K i) (D C.n)) : ℤ) ≡
      ((L[i]).wt % ((C.p ^ C.k : ℕ) : ℤ)) * (Cert.fix R L[i] : ℤ) [ZMOD (C.p : ℤ)^C.k] := by
    intro i
    have hE : L[i] ∈ C.entries.toList := List.getElem_mem _
    have h1 := hent' L[i] hE
    push_cast at h1 ⊢
    rcases h1.2 with h2 | h2
    · rw [h2, zero_mul]
      exact (Int.modEq_zero_iff_dvd.2 (Dvd.dvd.mul_right (Int.dvd_of_emod_eq_zero h2) _))
    · have hgen := h1.1.1.1.1.2
      have hgs : ∀ g ∈ (L[i]).gens, g < C.words.size := by
        have := hgen
        simp only [genOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at this
        exact fun g hg => (this.1 g hg).1
      rw [fixOk_sound h2 hR hen hel hW (hK i) hgs (gen_closure hen hpos hid1 (hK i) hgen)]
      exact Int.ModEq.mul_right _ (Int.mod_modEq _ _).symm
  rw [foldl_sum, zero_add, ← Fin.sum_univ_fun_getElem] at hsum
  have h9 : (M C.n : ℤ) ≡ ∑ i : Fin L.length, ((L[i]).wt % ((C.p ^ C.k : ℕ) : ℤ)) * (Cert.fix R L[i] : ℤ)
      [ZMOD (C.p : ℤ)^C.k] :=
    hmain.trans (by
      rw [Int.modEq_iff_dvd, ← Finset.sum_sub_distrib]
      exact Finset.dvd_sum fun i _ => Int.modEq_iff_dvd.1 (hterm i))
  refine h9.trans ?_
  rw [Int.modEq_iff_dvd]
  have h10 := Int.dvd_of_emod_eq_zero hsum
  push_cast at h10 ⊢
  rw [← dvd_neg, neg_sub]
  exact h10

end Dedekind
