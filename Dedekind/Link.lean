import Dedekind.Count
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Algebra.Group.Action.Prod

/-!
# Monotone Boolean functions, the symmetry group with duality, and fixed-point counts

`M n` agrees with the definition in `google-deepmind/formal-conjectures`
(`FormalConjectures/Wikipedia/DedekindNumber.lean`), see `M_eq_fintype_card`.
-/

namespace Dedekind

/-- `M n` is the number of monotone Boolean functions on `n` variables (Dedekind number). -/
noncomputable def M (n : ℕ) : ℕ := Nat.card {f : (Fin n → Bool) → Bool // Monotone f}

/-- the `Fintype.card` form, for any instance -/
lemma M_eq_fintype_card (n : ℕ) [Fintype {f : (Fin n → Bool) → Bool // Monotone f}] :
    M n = Fintype.card {f : (Fin n → Bool) → Bool // Monotone f} := Nat.card_eq_fintype_card

/-- monotone Boolean functions -/
abbrev D (n : ℕ) := {f : (Fin n → Bool) → Bool // Monotone f}

/-- coordinate permutations times `Perm Bool ≅ C₂`; the swap of `Bool` acts by duality -/
abbrev Γ (n : ℕ) := Equiv.Perm (Fin n) × Equiv.Perm Bool

lemma permBool_cases (e : Equiv.Perm Bool) : e = 1 ∨ e = Equiv.swap true false := by
  revert e; decide

lemma mono_act {n : ℕ} (g : Γ n) {f : (Fin n → Bool) → Bool} (hf : Monotone f) :
    Monotone fun x : Fin n → Bool => g.2 (f fun i => g.2⁻¹ (x (g.1 i))) := by
  obtain ⟨σ, e⟩ := g
  intro x y hxy
  rcases permBool_cases e with rfl | rfl
  · exact hf fun i => hxy (σ i)
  · have : f (fun i => (Equiv.swap true false)⁻¹ (y (σ i))) ≤ f (fun i => (Equiv.swap true false)⁻¹ (x (σ i))) := by
      apply hf
      intro i
      have := hxy (σ i)
      revert this
      show x (σ i) ≤ y (σ i) → (Equiv.swap true false)⁻¹ (y (σ i)) ≤ (Equiv.swap true false)⁻¹ (x (σ i))
      generalize x (σ i) = a
      generalize y (σ i) = b
      revert a b; decide
    revert this
    show _ → (Equiv.swap true false) _ ≤ (Equiv.swap true false) _
    generalize f (fun i => (Equiv.swap true false)⁻¹ (y (σ i))) = a
    generalize f (fun i => (Equiv.swap true false)⁻¹ (x (σ i))) = b
    revert a b; decide

/-- `(σ, 1)` permutes the coordinates; `(1, swap)` sends `f` to its dual `¬ f (¬ ·)` -/
instance (n : ℕ) : MulAction (Γ n) (D n) where
  smul g f := ⟨_, mono_act g f.2⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

lemma smul_apply {n : ℕ} (g : Γ n) (f : D n) (x : Fin n → Bool) : (g • f).1 x = g.2 (f.1 fun i => g.2⁻¹ (x (g.1 i))) := rfl

/-- duality really is `f ↦ ¬ f (¬ ·)` -/
lemma dual_apply {n : ℕ} (f : D n) (x : Fin n → Bool) : (((1, Equiv.swap true false) : Γ n) • f).1 x = !(f.1 fun i => !(x i)) := by
  rw [smul_apply]
  have h : ∀ b : Bool, (Equiv.swap true false) b = !b := by decide
  have h' : ∀ b : Bool, (Equiv.swap true false)⁻¹ b = !b := by decide
  simp only [h, h']; rfl

/-- the point of the cube with number `x` -/
def dec (n : ℕ) (x : ℕ) : Fin n → Bool := fun i => x.testBit i

noncomputable def decEquiv (n : ℕ) : Fin (2^n) ≃ (Fin n → Bool) :=
  Equiv.ofBijective (fun x => dec n x) <| by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun x y h => ?_, by simp⟩
    apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < n
    · exact congrFun h ⟨i, hi⟩
    · have hp := Nat.pow_le_pow_right (n := 2) (by norm_num) (not_lt.1 hi)
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le x.2 hp), Nat.testBit_lt_two_pow (lt_of_lt_of_le y.2 hp)]

lemma decEquiv_apply (n) (x : Fin (2^n)) : decEquiv n x = dec n x := rfl

/-- the permutation of a word of transpositions -/
def wPerm (n : ℕ) (w : List (ℕ × ℕ)) : Equiv.Perm (Fin n) :=
  (w.map fun t => if h : t.1 < n ∧ t.2 < n then Equiv.swap (⟨t.1, h.1⟩ : Fin n) ⟨t.2, h.2⟩ else 1).prod

def gEl (n : ℕ) (g : List (ℕ × ℕ) × Bool) : Γ n := (wPerm n g.1, if g.2 then Equiv.swap true false else 1)

lemma dec_wP {n : ℕ} {w : List (ℕ × ℕ)} (hw : WOk n w) (x : ℕ) : dec n (wP w x) = dec n x ∘ wPerm n w := by
  induction w generalizing x with
  | nil => rfl
  | cons t w ih =>
    have ht := hw t (by simp)
    simp only [wP, List.foldl_cons] at ih ⊢
    rw [ih (fun s hs => hw s (by simp [hs]))]
    simp only [wPerm, List.map_cons, List.prod_cons, dif_pos ht]
    funext i
    simp only [Function.comp, Equiv.Perm.mul_apply, dec, testBit_swapP]
    congr 1
    rw [Equiv.swap_apply_def]
    simp only [Fin.ext_iff]
    split_ifs <;> rfl

lemma dec_neg {n : ℕ} (d : Bool) (x : ℕ) : dec n (negP n d x) = fun i => (dec n x i ^^ d) := by
  funext i
  cases d <;> simp [dec, negP, Nat.testBit_two_pow_sub_one]

lemma gEl_snd (n g) (b : Bool) : (gEl n g).2 b = (b ^^ g.2) ∧ (gEl n g).2⁻¹ b = (b ^^ g.2) := by
  obtain ⟨w, d⟩ := g
  cases d <;> cases b <;> simp [gEl]

/-- being fixed by a generator, in terms of numbered points -/
lemma fix_iff {n : ℕ} {g : List (ℕ × ℕ) × Bool} (hw : WOk n g.1) (f : D n) :
    gEl n g • f = f ↔ ∀ x < 2^n, f.1 (dec n (negP n g.2 (wP g.1 x))) = (f.1 (dec n x) ^^ g.2) := by
  have key : ∀ x, f.1 (dec n (negP n g.2 (wP g.1 x))) = f.1 (fun i => (gEl n g).2⁻¹ (dec n x ((gEl n g).1 i))) := by
    intro x
    have e : dec n (negP n g.2 (wP g.1 x)) = fun i => (gEl n g).2⁻¹ (dec n x ((gEl n g).1 i)) := by
      rw [dec_neg, dec_wP hw]
      funext i
      rw [(gEl_snd n g _).2]; rfl
    rw [e]
  constructor
  · intro h x _
    have := congrArg (fun f : D n => f.1 (dec n x)) h
    simp only [smul_apply, (gEl_snd n g _).1] at this
    rw [key, ← this]; simp
  · intro h
    apply Subtype.ext
    funext y
    obtain ⟨x, rfl⟩ := (decEquiv n).surjective y
    rw [decEquiv_apply, smul_apply, ← key, h x x.2, (gEl_snd n g _).1]; simp

lemma mono_iff {n : ℕ} (f : (Fin n → Bool) → Bool) :
    Monotone f ↔ ∀ x < 2^n, ∀ b < n, x.testBit b = false → f (dec n x) = true → f (dec n (x ^^^ 2^b)) = true := by
  constructor
  · intro h x _ b hb hx h1
    have : dec n x ≤ dec n (x ^^^ 2^b) := by
      intro i
      simp only [dec, Nat.testBit_xor, Nat.testBit_two_pow]
      by_cases hi : b = i
      · subst hi; simp [hx]
      · simp [hi]
    have := h this
    rw [h1] at this
    exact Bool.eq_true_of_true_le this
  · intro h
    -- it suffices to go up one coordinate at a time
    have up : ∀ (s : Finset (Fin n)) (x : Fin n → Bool), f x = true → f (fun i => if i ∈ s then true else x i) = true := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro x hx; simpa using hx
      | insert a s _ ih =>
        intro x hx
        have h1 := ih x hx
        set y : Fin n → Bool := fun i => if i ∈ s then true else x i with hy
        obtain ⟨z, hz⟩ := (decEquiv n).surjective y
        rw [decEquiv_apply] at hz
        cases hya : y a
        · have h2 := h z z.2 a a.2 (by rw [← hya, ← hz]; rfl) (by rw [hz]; exact h1)
          convert h2 using 2
          funext i
          have hzi : z.1.testBit i.1 = y i := by rw [← hz]; rfl
          simp only [dec, Nat.testBit_xor, Nat.testBit_two_pow, hzi, Finset.mem_insert]
          by_cases hi : i = a
          · subst hi; simp [hya]
          · have : ¬ (a.1 = i.1) := fun h => hi (Fin.ext h.symm)
            simp [hi, this, hy]
        · convert h1 using 2
          funext i
          by_cases hi : i = a
          · subst hi; simp [hya]
          · simp [hi, hy]
    intro x y hxy
    cases hfx : f x
    · exact Bool.false_le _
    · have := up (Finset.univ.filter fun i => y i = true) x hfx
      have e : (fun i => if i ∈ Finset.univ.filter (fun i => y i = true) then true else x i) = y := by
        funext i
        have := hxy i
        revert this
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        cases x i <;> cases y i <;> simp
      rw [e] at this
      rw [this]

theorem N_univ {n : ℕ} {gens : Gens} (hok : gensOk n gens = true) :
    (sys n gens hok).N Finset.univ = Nat.card {f : D n // ∀ g ∈ gens, gEl n g • f = f} := by
  classical
  rw [ImpSys.N, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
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
  refine Nat.card_congr (Equiv.symm ?_)
  refine
    { toFun := fun f => ⟨fun x => f.1.1 (dec n x), (hequiv _).2 ⟨f.1.2, f.2⟩⟩
      invFun := fun F => ⟨⟨fun y => F.1 ((decEquiv n).symm y), ?_⟩, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · have h1 : (fun x : Fin (2^n) => (fun y => F.1 ((decEquiv n).symm y)) (dec n x)) = F.1 := by
      funext x; rw [← decEquiv_apply]; simp
    exact ((hequiv (fun y => F.1 ((decEquiv n).symm y))).1 (by rw [h1]; exact F.2)).1
  · have h1 : (fun x : Fin (2^n) => (fun y => F.1 ((decEquiv n).symm y)) (dec n x)) = F.1 := by
      funext x; rw [← decEquiv_apply]; simp
    exact ((hequiv (fun y => F.1 ((decEquiv n).symm y))).1 (by rw [h1]; exact F.2)).2
  · intro f
    apply Subtype.ext; apply Subtype.ext; funext y
    show f.1.1 (decEquiv n ((decEquiv n).symm y)) = _
    simp
  · intro F
    apply Subtype.ext; funext x
    show F.1 ((decEquiv n).symm (decEquiv n x)) = _
    simp

/-- **Certified fixed-point count.** -/
theorem card_fixed {n : ℕ} {gens : Gens} {piv : ℕ → ℕ} {v : ℕ} (h : countWith n gens piv = some v) :
    Nat.card {f : D n // ∀ g ∈ gens, gEl n g • f = f} = v := by
  have hok : gensOk n gens = true := by
    unfold countWith at h
    split_ifs at h with h1
    exact h1
  rw [← N_univ hok, count_sound hok h]

theorem M_eq {n : ℕ} {piv : ℕ → ℕ} {v : ℕ} (h : countWith n [] piv = some v) : M n = v := by
  rw [← card_fixed h, M]
  exact Nat.card_congr (Equiv.subtypeUnivEquiv (by simp)).symm

end Dedekind
