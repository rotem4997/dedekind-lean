import Dedekind.Orbit
import DedekindCompute
import Mathlib.GroupTheory.IndexNormal

/-!
# Subgroups as bitmasks

`EnumG el N T` says that `el 0, …, el (N-1)` are the elements of `G`, with multiplication table `T`.
The main result is `family_complete`: a list of masks that passes `maxOk` contains every subgroup of small index.
-/

namespace Dedekind

structure EnumG {G : Type*} [Group G] (el : ℕ → G) (N : ℕ) (T : Array (Array ℕ)) : Prop where
  inj : ∀ i < N, ∀ j < N, el i = el j → i = j
  surj : ∀ g, ∃ i < N, el i = g
  lt : ∀ i < N, ∀ j < N, look T i j < N
  mul : ∀ i < N, ∀ j < N, el (look T i j) = el i * el j

lemma mem_bits {N m i : ℕ} : i ∈ bits N m ↔ i < N ∧ m.testBit i = true := by
  simp [bits, List.mem_filter]

lemma getD_get {l : List ℕ} {i : ℕ} (h : i < l.length) : l.getD i 0 = l[i] := by simp [h]

lemma testBit_foldl_or (l : List ℕ) (f : ℕ → Bool) (s x : ℕ) :
    (l.foldl (fun s i => if f i then s ||| 2^i else s) s).testBit x = true ↔
      s.testBit x = true ∨ (x ∈ l ∧ f x = true) := by
  induction l generalizing s with
  | nil => simp
  | cons a l ih =>
    rw [List.foldl_cons, ih]
    split_ifs with h
    · rw [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq, List.mem_cons]
      constructor
      · rintro ((h1 | rfl) | h1)
        · exact Or.inl h1
        · exact Or.inr ⟨Or.inl rfl, h⟩
        · exact Or.inr ⟨Or.inr h1.1, h1.2⟩
      · rintro (h1 | ⟨rfl | h1, h2⟩)
        · exact Or.inl (Or.inl h1)
        · exact Or.inl (Or.inr rfl)
        · exact Or.inr ⟨h1, h2⟩
    · rw [List.mem_cons]
      constructor
      · rintro (h1 | h1)
        · exact Or.inl h1
        · exact Or.inr ⟨Or.inr h1.1, h1.2⟩
      · rintro (h1 | ⟨rfl | h1, h2⟩)
        · exact Or.inl h1
        · exact absurd h2 h
        · exact Or.inr ⟨h1, h2⟩

lemma testBit_maskOf {N : ℕ} {f : ℕ → Bool} {x : ℕ} : (maskOf N f).testBit x = true ↔ x < N ∧ f x = true := by
  unfold maskOf
  rw [testBit_foldl_or]; simp

section
variable {G : Type*} [Group G] [Finite G] {el : ℕ → G} {N : ℕ} {T : Array (Array ℕ)}

/-- the mask `m` describes the subgroup `S` -/
def Rep (el : ℕ → G) (N m : ℕ) (S : Subgroup G) : Prop := ∀ i < N, (m.testBit i = true ↔ el i ∈ S)

lemma exists_rep (h : EnumG el N T) {m : ℕ} (hm : subOk N T m = true) : ∃ S : Subgroup G, Rep el N m S := by
  simp only [subOk, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, mem_bits, and_imp] at hm
  obtain ⟨hne, hmul⟩ := hm
  obtain ⟨i0, hi0⟩ : ∃ i, i ∈ bits N m := by
    cases hb : bits N m with
    | nil => simp [hb] at hne
    | cons a l => exact ⟨a, by simp⟩
  rw [mem_bits] at hi0
  let P : Subsemigroup G :=
    { carrier := {g | ∃ i < N, m.testBit i = true ∧ el i = g}
      mul_mem' := by
        rintro _ _ ⟨i, hi, hi', rfl⟩ ⟨j, hj, hj', rfl⟩
        exact ⟨_, h.lt i hi j hj, hmul i hi hi' j hj hj', h.mul i hi j hj⟩ }
  have hpow : ∀ g ∈ P, ∀ k : ℕ, g^(k+1) ∈ P := by
    intro g hg k
    induction k with
    | zero => simpa using hg
    | succ k ih => rw [pow_succ]; exact P.mul_mem ih hg
  have hinv : ∀ g ∈ P, g⁻¹ ∈ P ∧ 1 ∈ P := by
    intro g hg
    have ho := orderOf_pos g
    have h1 : (1:G) ∈ P := by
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
  have h0 : el i0 ∈ P := ⟨i0, hi0.1, hi0.2, rfl⟩
  refine ⟨{ P with one_mem' := (hinv _ h0).2, inv_mem' := fun {g} hg => (hinv g hg).1 }, fun i hi => ?_⟩
  constructor
  · intro hb; exact ⟨i, hi, hb, rfl⟩
  · rintro ⟨j, hj, hb, he⟩
    rwa [← h.inj j hj i hi he]

omit [Finite G] in
lemma rep_card (h : EnumG el N T) {m : ℕ} {S : Subgroup G} (hS : Rep el N m S) :
    Nat.card S = (bits N m).length := by
  classical
  have hnd : (bits N m).Nodup := List.nodup_range.filter _
  rw [← List.toFinset_card_of_nodup hnd, ← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  have hmem : ∀ i, i ∈ (bits N m).toFinset ↔ i < N ∧ m.testBit i = true := fun i => by rw [List.mem_toFinset, mem_bits]
  refine (Nat.card_congr (Equiv.ofBijective
    (fun i : (bits N m).toFinset => (⟨el i.1, (hS _ ((hmem _).1 i.2).1).1 ((hmem _).1 i.2).2⟩ : S)) ⟨?_, ?_⟩)).symm
  · rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
    exact Subtype.ext (h.inj _ ((hmem _).1 hi).1 _ ((hmem _).1 hj).1 (congrArg Subtype.val hij))
  · rintro ⟨g, hg⟩
    obtain ⟨i, hi, rfl⟩ := h.surj g
    exact ⟨⟨i, (hmem _).2 ⟨hi, (hS _ hi).2 hg⟩⟩, rfl⟩

omit [Finite G] in
lemma rep_le (h : EnumG el N T) {m m' : ℕ} {S S' : Subgroup G} (hS : Rep el N m S) (hS' : Rep el N m' S') :
    S ≤ S' ↔ ∀ i < N, m.testBit i = true → m'.testBit i = true := by
  constructor
  · intro hle i hi hb; exact (hS' i hi).2 (hle ((hS i hi).1 hb))
  · intro hle g hg
    obtain ⟨i, hi, rfl⟩ := h.surj g
    exact (hS' i hi).1 (hle i hi ((hS i hi).2 hg))

omit [Finite G] in
lemma rep_unique (h : EnumG el N T) {m : ℕ} {S S' : Subgroup G} (hS : Rep el N m S) (hS' : Rep el N m S') : S = S' :=
  le_antisymm ((rep_le h hS hS').2 fun _ _ => id) ((rep_le h hS' hS).2 fun _ _ => id)

omit [Finite G] in
lemma grow_sound (h : EnumG el N T) {gs : List ℕ} (hgs : ∀ g ∈ gs, g < N) (k : ℕ) (m : ℕ) (todo : List ℕ)
    (S : Subgroup G) (hS : ∀ g ∈ gs, el g ∈ S)
    (hm : ∀ i, m.testBit i = true → i < N ∧ el i ∈ S) (ht : ∀ i ∈ todo, i < N ∧ el i ∈ S) :
    ∀ i, (grow N T gs k m todo).testBit i = true → i < N ∧ el i ∈ S := by
  induction k generalizing m todo with
  | zero => exact hm
  | succ k ih =>
    cases todo with
    | nil => exact hm
    | cons a todo =>
      unfold grow
      have hnew : ∀ j ∈ (gs.map (look T a)).filter (fun j => !m.testBit j), j < N ∧ el j ∈ S := by
        intro j hj
        simp only [List.mem_filter, List.mem_map] at hj
        obtain ⟨⟨g, hg, rfl⟩, -⟩ := hj
        have ha := ht a (by simp)
        exact ⟨h.lt _ ha.1 _ (hgs g hg), by rw [h.mul _ ha.1 _ (hgs g hg)]; exact S.mul_mem ha.2 (hS g hg)⟩
      apply ih
      · intro i hi
        have := (testBit_foldl_or _ (fun _ => true) m i).1 (by simpa using hi)
        rcases this with h1 | ⟨h1, -⟩
        · exact hm i h1
        · exact hnew i h1
      · intro i hi
        rcases List.mem_append.1 hi with h1 | h1
        · exact hnew i h1
        · exact ht i (by simp [h1])

omit [Finite G] in
lemma gen_closure (h : EnumG el N T) {id m : ℕ} {gs : List ℕ} (hid : id < N) (hid1 : el id = 1) {S : Subgroup G}
    (hS : Rep el N m S) (hg : genOk N id T m gs = true) : Subgroup.closure {g | ∃ i ∈ gs, el i = g} = S := by
  simp only [genOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hg
  obtain ⟨h1, h2⟩ := hg
  apply le_antisymm
  · rw [Subgroup.closure_le]
    rintro _ ⟨i, hi, rfl⟩
    exact (hS i (h1 i hi).1).1 (h1 i hi).2
  · intro g hgS
    obtain ⟨i, hi, rfl⟩ := h.surj g
    have := (hS i hi).2 hgS
    rw [← h2] at this
    refine (grow_sound h (fun g hg => (h1 g hg).1) _ _ _ (Subgroup.closure {g | ∃ i ∈ gs, el i = g})
      (fun g hg => Subgroup.subset_closure ⟨g, hg, rfl⟩) ?_ ?_ i this).2
    · intro j hj
      rw [Nat.testBit_two_pow, decide_eq_true_eq] at hj
      subst hj; exact ⟨hid, hid1 ▸ Subgroup.one_mem _⟩
    · intro j hj
      rw [List.mem_singleton] at hj
      subst hj; exact ⟨hid, hid1 ▸ Subgroup.one_mem _⟩

/-- a subgroup of index `p` in a finite `p`-group is the kernel of a homomorphism to `Z/p` -/
lemma exists_hom {p : ℕ} [hp : Fact p.Prime] {M : Type*} [Group M] [Finite M] (hM : IsPGroup p M) (S : Subgroup M)
    (hS : S.index = p) : ∃ χ : M →* Multiplicative (ZMod p), ∀ g, χ g = 1 ↔ g ∈ S := by
  have hcard : (Nat.card M).minFac = p := by
    obtain ⟨n, hn⟩ := IsPGroup.iff_card.1 hM
    have : n ≠ 0 := by
      rintro rfl
      have := S.index_dvd_card
      rw [hn, hS, pow_zero, Nat.dvd_one] at this
      exact hp.out.one_lt.ne' this
    rw [hn, hp.out.pow_minFac this]
  have hN : S.Normal := Subgroup.normal_of_index_eq_minFac_card (by rw [hS, hcard])
  have hq : Nat.card (M ⧸ S) = p := by rw [← Subgroup.index_eq_card, hS]
  have hc : IsCyclic (M ⧸ S) := isCyclic_of_prime_card hq
  have hc2 : Nat.card (Multiplicative (ZMod p)) = p := by simp
  have e : (M ⧸ S) ≃* Multiplicative (ZMod p) := mulEquivOfPrimeCardEq hq hc2
  exact ⟨e.toMonoidHom.comp (QuotientGroup.mk' S), fun g => by simp⟩

lemma dot_cast (p : ℕ) (V : ℕ → ℕ → ℕ) (r : ℕ) (v : List ℕ) (i : ℕ) :
    ((dot V r v i : ℕ) : ZMod p) = ∑ l ∈ Finset.range r, (v.getD l 0 : ZMod p) * (V i l : ZMod p) := by
  have : ∀ r, dot V r v i = ∑ l ∈ Finset.range r, v.getD l 0 * V i l := by
    intro r
    induction r with
    | zero => rfl
    | succ r ih =>
      unfold dot at ih ⊢
      rw [List.range_succ, List.foldl_append, ih, Finset.sum_range_succ]; rfl
  rw [this]; push_cast; rfl

lemma mem_allVecs {p r : ℕ} {f : ℕ → ℕ} (hf : ∀ l, f l < p) : (List.range r).map f ∈ allVecs p r := by
  induction r generalizing f with
  | zero => simp [allVecs]
  | succ r ih =>
    simp only [allVecs, List.mem_flatMap, List.mem_map, List.mem_range]
    refine ⟨(List.range r).map (fun l => f (l+1)), ih fun l => hf _, f 0, hf 0, ?_⟩
    rw [List.range_succ_eq_map]; simp [Function.comp_def]

/-- all index-`p` subgroups of `⟨gs⟩` are found -/
lemma max_complete {p : ℕ} [hp : Fact p.Prime] (h : EnumG el N T) (hG : IsPGroup p G) {id m : ℕ} {gs : List ℕ}
    (hid : id < N) (hid1 : el id = 1) {M S : Subgroup G} (hM : Rep el N m M) (hg : genOk N id T m gs = true)
    {known : ℕ → Bool} {V : ℕ → ℕ → ℕ} (hmax : maxOk N p id T known V m gs = true)
    (hle : S ≤ M) (hidx : S.relIndex M = p) : ∃ m', known m' = true ∧ Rep el N m' S := by
  have hgs : ∀ g ∈ gs, g < N ∧ m.testBit g = true := by
    simp only [genOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hg
    exact hg.1
  have hcl := gen_closure h hid hid1 hM hg
  obtain ⟨χ, hχ⟩ := exists_hom (hG.to_subgroup M) (S.subgroupOf M) hidx
  simp only [maxOk, Bool.and_eq_true, List.all_eq_true, List.mem_range, mem_bits, beq_iff_eq, and_imp] at hmax
  obtain ⟨⟨h0, hstep⟩, hall⟩ := hmax
  have hgetlt : ∀ l < gs.length, gs.getD l 0 ∈ gs := by
    intro l hl; rw [getD_get hl]; exact List.getElem_mem hl
  -- the values of `χ` on the generators
  let val : ℕ → ZMod p := fun l => if hl : l < gs.length then
    Multiplicative.toAdd (χ ⟨el (gs.getD l 0), (hM _ (hgs _ (hgetlt l hl)).1).1 (hgs _ (hgetlt l hl)).2⟩) else 0
  let v := (List.range gs.length).map fun l => (val l).val
  have hv : v ∈ allVecs p gs.length := mem_allVecs fun l => ZMod.val_lt _
  have hvl : ∀ l < gs.length, ((v.getD l 0 : ℕ) : ZMod p) = val l := by
    intro l hl
    have : v.getD l 0 = (val l).val := by simp [v, hl]
    rw [this, ZMod.natCast_val, ZMod.cast_id]
  -- `χ` is given by the labels
  have key : ∀ g ∈ Subgroup.closure {g | ∃ i ∈ gs, el i = g}, ∀ (hgM : g ∈ M) (i : ℕ), i < N → el i = g →
      Multiplicative.toAdd (χ ⟨g, hgM⟩) = ((dot V gs.length v i : ℕ) : ZMod p) := by
    have hmulgen : ∀ i < N, m.testBit i = true → ∀ l < gs.length,
        ((dot V gs.length v (look T i (gs.getD l 0)) : ℕ) : ZMod p) = ((dot V gs.length v i : ℕ) : ZMod p) + val l := by
      intro i hi hb l hl
      rw [dot_cast, dot_cast]
      have : ∀ l' ∈ Finset.range gs.length, ((v.getD l' 0 : ℕ) : ZMod p) * ((V (look T i (gs.getD l 0)) l' : ℕ) : ZMod p)
          = ((v.getD l' 0 : ℕ) : ZMod p) * ((V i l' : ℕ) : ZMod p) + if l' = l then val l else 0 := by
        intro l' hl'
        rw [Finset.mem_range] at hl'
        rw [hstep i hi hb l hl l' hl', ZMod.natCast_mod]
        push_cast
        split_ifs with hll
        · subst hll; rw [hvl _ hl']; ring
        · ring
      rw [Finset.sum_congr rfl this, Finset.sum_add_distrib]
      congr 1
      simp [hl]
    intro g hg
    induction hg using Subgroup.closure_induction_right with
    | one =>
      intro hgM i hi hei
      have : i = id := h.inj i hi id hid (by rw [hei, hid1])
      subst this
      have e : (⟨1, hgM⟩ : M) = 1 := rfl
      rw [e, map_one, dot_cast]
      symm
      apply Finset.sum_eq_zero
      intro l hl
      rw [h0 l (Finset.mem_range.1 hl)]; simp
    | mul_right x hx y hy ih =>
      obtain ⟨j, hj, rfl⟩ := hy
      intro hgM i hi hei
      have hxM : x ∈ M := hcl ▸ hx
      obtain ⟨a, ha, hax⟩ := h.surj x
      obtain ⟨l, hl, hlj⟩ := List.getElem_of_mem hj
      have hlj' : gs.getD l 0 = j := by rw [getD_get hl, hlj]
      have hi' : i = look T a (gs.getD l 0) := by
        rw [hlj']
        exact h.inj _ hi _ (h.lt _ ha _ (hgs j hj).1) (by rw [hei, h.mul _ ha _ (hgs j hj).1, hax])
      rw [hi', hmulgen a ha ((hM a ha).2 (hax ▸ hxM)) l hl, ← ih hxM a ha hax]
      have hjM : el j ∈ M := (hM j (hgs j hj).1).1 (hgs j hj).2
      have e : (⟨x * el j, hgM⟩ : M) = ⟨x, hxM⟩ * ⟨el j, hjM⟩ := rfl
      rw [e, map_mul, toAdd_mul]
      congr 1
      simp only [val, dif_pos hl]
      congr 2
      exact Subtype.ext (congrArg el hlj'.symm)
    | mul_inv_cancel x hx y hy ih =>
      obtain ⟨j, hj, rfl⟩ := hy
      intro hgM i hi hei
      have hxM : x ∈ M := hcl ▸ hx
      obtain ⟨l, hl, hlj⟩ := List.getElem_of_mem hj
      have hlj' : gs.getD l 0 = j := by rw [getD_get hl, hlj]
      have h1 := hmulgen i hi ((hM i hi).2 (hei ▸ hgM)) l hl
      have h2 := ih hxM (look T i (gs.getD l 0)) (h.lt _ hi _ (hlj' ▸ (hgs j hj).1))
        (by rw [hlj', h.mul _ hi _ (hgs j hj).1, hei]; simp)
      have hjM : el j ∈ M := (hM j (hgs j hj).1).1 (hgs j hj).2
      have e : (⟨x, hxM⟩ : M) = ⟨x * (el j)⁻¹, hgM⟩ * ⟨el j, hjM⟩ := Subtype.ext (by simp)
      have h3 : val l = Multiplicative.toAdd (χ ⟨el j, hjM⟩) := by
        simp only [val, dif_pos hl]
        congr 2
        exact Subtype.ext (congrArg el hlj')
      rw [e, map_mul, toAdd_mul, h1, h3] at h2
      exact add_right_cancel h2
  refine ⟨_, hall v hv, fun i hi => ?_⟩
  rw [testBit_maskOf, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨-, hb, hd⟩
    have hiM := (hM i hi).1 hb
    have h1 := key (el i) (hcl ▸ hiM) hiM i hi rfl
    have h2 : ((dot V gs.length v i : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 (Nat.dvd_of_mod_eq_zero hd)
    rw [h2] at h1
    have := (hχ ⟨el i, hiM⟩).1 (by rw [← toAdd_eq_zero]; exact h1)
    exact Subgroup.mem_subgroupOf.1 this
  · intro hiS
    have hiM := hle hiS
    refine ⟨hi, (hM i hi).2 hiM, ?_⟩
    have h1 := key (el i) (hcl ▸ hiM) hiM i hi rfl
    have := (hχ ⟨el i, hiM⟩).2 (Subgroup.mem_subgroupOf.2 hiS)
    rw [this, toAdd_one] at h1
    exact Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).1 h1.symm)

lemma prime_index_le {p : ℕ} [hp : Fact p.Prime] (hG : IsPGroup p G) {j : ℕ} {S : Subgroup G} (hS : S.index = p^(j+1)) :
    ∃ M : Subgroup G, S ≤ M ∧ M.index = p^j ∧ S.relIndex M = p := by
  obtain ⟨e, he⟩ := IsPGroup.iff_card.1 hG
  obtain ⟨a, ha⟩ := IsPGroup.iff_card.1 (hG.to_subgroup S)
  have h1 := S.card_mul_index
  rw [ha, hS, he, ← pow_add] at h1
  have h2 : a + (j+1) = e := Nat.pow_right_injective hp.out.two_le h1
  obtain ⟨M, hM, hle⟩ := Sylow.exists_subgroup_card_pow_succ (G := G) (p := p) (n := a)
    (by rw [he]; exact pow_dvd_pow p (by omega)) ha
  have hpos : 0 < p := hp.out.pos
  refine ⟨M, hle, ?_, ?_⟩
  · have h3 := M.card_mul_index
    rw [hM, he, ← h2, show a + (j+1) = (a+1) + j by ring, pow_add p (a+1) j] at h3
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hpos _) h3
  · have h3 := Subgroup.relIndex_mul_index hle
    have h4 := Subgroup.card_mul_index (S.subgroupOf M)
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle).toEquiv, ha, hM, pow_succ] at h4
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hpos _) h4

/-- **Completeness.** If the full group is known and every known subgroup of index `< p^(k-1)` passes `maxOk`,
then all subgroups of index `< p^k` are known. -/
theorem family_complete {p k : ℕ} [hp : Fact p.Prime] (h : EnumG el N T) (hG : IsPGroup p G) {id : ℕ}
    (hid : id < N) (hid1 : el id = 1) {known : ℕ → Bool}
    (hfull : known (maskOf N fun _ => true) = true)
    (hstep : ∀ m, known m = true → ∀ M : Subgroup G, Rep el N m M → M.index * p < p^k →
      ∃ gs V, genOk N id T m gs = true ∧ maxOk N p id T known V m gs = true) :
    ∀ j < k, ∀ S : Subgroup G, S.index = p^j → ∃ m, known m = true ∧ Rep el N m S := by
  intro j
  induction j with
  | zero =>
    intro _ S hS
    rw [pow_zero, Subgroup.index_eq_one] at hS
    subst hS
    exact ⟨_, hfull, fun i hi => by rw [testBit_maskOf]; simp [hi]⟩
  | succ j ih =>
    intro hj S hS
    obtain ⟨M, hle, hMi, hrel⟩ := prime_index_le hG hS
    obtain ⟨m, hm, hrep⟩ := ih (by omega) M hMi
    obtain ⟨gs, V, hg, hmax⟩ := hstep m hm M hrep (by
      rw [hMi, ← pow_succ]; exact Nat.pow_lt_pow_right hp.out.one_lt hj)
    exact max_complete h hG hid hid1 hrep hg hmax hle hrel

end

end Dedekind
