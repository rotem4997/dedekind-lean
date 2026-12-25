import Dedekind.Link

/-!
# Lemma Z: when does a group with duality fix a monotone function?

For a subgroup `K` of `Γ n`, there is a monotone function fixed by `K` unless some element of `K` that involves
duality maps a point to itself (that is, its permutation part maps a point to the complement).
For groups of the form `K₀ × ⟨duality⟩` this is Cameron–Frankl–Kantor 1989, Prop. 2.3 (after Isbell).
-/

namespace Dedekind

variable {n : ℕ}

/-- action on points: `(σ, e) · x = e ∘ x ∘ σ⁻¹` -/
instance : MulAction (Γ n) (Fin n → Bool) where
  smul g x := fun i => g.2 (x (g.1⁻¹ i))
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

lemma pt_smul (g : Γ n) (x : Fin n → Bool) (i : Fin n) : (g • x) i = g.2 (x (g.1⁻¹ i)) := rfl

lemma fixed_iff (g : Γ n) (f : D n) : g • f = f ↔ ∀ x, f.1 (g • x) = g.2 (f.1 x) := by
  have key : ∀ x, (g • f).1 (g • x) = g.2 (f.1 x) := by
    intro x
    have e : (fun i => g.2⁻¹ ((g • x) (g.1 i))) = x := by funext i; simp [pt_smul]
    rw [smul_apply, e]
  constructor
  · intro h x; rw [← key x, h]
  · intro h
    apply Subtype.ext
    funext y
    have := key (g⁻¹ • y)
    rw [smul_inv_smul] at this
    rw [this, ← h, smul_inv_smul]

/-- number of ones -/
def wt (x : Fin n → Bool) : ℕ := (Finset.univ.filter fun i => x i = true).card

lemma wt_le (x : Fin n → Bool) : wt x ≤ n := (Finset.card_le_univ _).trans (by simp)

lemma wt_smul (g : Γ n) (x : Fin n → Bool) : wt (g • x) = if g.2 = 1 then wt x else n - wt x := by
  have hperm : ∀ y : Fin n → Bool, (Finset.univ.filter fun i => y (g.1⁻¹ i) = true).card = wt y := by
    intro y
    unfold wt
    refine Finset.card_bij (fun i _ => g.1⁻¹ i) (by simp) (fun a _ b _ h => g.1⁻¹.injective h) ?_
    intro b hb
    exact ⟨g.1 b, by simpa using hb, by simp⟩
  rcases permBool_cases g.2 with h | h
  · rw [if_pos h]
    show (Finset.univ.filter fun i => g.2 (x (g.1⁻¹ i)) = true).card = _
    rw [h]; exact hperm x
  · have hne : g.2 ≠ 1 := by rw [h]; decide
    rw [if_neg hne]
    show (Finset.univ.filter fun i => g.2 (x (g.1⁻¹ i)) = true).card = _
    have h1 : ∀ b : Bool, (Equiv.swap true false) b = true ↔ ¬ b = true := by decide
    simp only [h, h1]
    have h2 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n))) (fun i => x (g.1⁻¹ i) = true)
    rw [hperm x, Finset.card_univ, Fintype.card_fin] at h2
    omega

theorem exists_fixed_iff (K : Subgroup (Γ n)) :
    (∃ f : D n, ∀ g ∈ K, g • f = f) ↔ ∀ g ∈ K, g.2 ≠ 1 → ∀ x : Fin n → Bool, g • x ≠ x := by
  classical
  have hsw : ∀ e : Equiv.Perm Bool, e ≠ 1 → ∀ b, e b ≠ b := by decide
  constructor
  · rintro ⟨f, hf⟩ g hg hne x hx
    have := (fixed_iff g f).1 (hf g hg) x
    rw [hx] at this
    exact hsw _ hne _ this.symm
  · intro hfree
    let rep : (Fin n → Bool) → (Fin n → Bool) := fun x => Quotient.out (⟦x⟧ : Quotient (MulAction.orbitRel K (Fin n → Bool)))
    have hrep : ∀ x, ∃ g ∈ K, g • rep x = x := by
      intro x
      have h1 : (MulAction.orbitRel K (Fin n → Bool)).r (rep x) x := Quotient.exact (Quotient.out_eq _)
      obtain ⟨g, hg⟩ := MulAction.mem_orbit_symm.1 (MulAction.orbitRel_apply.1 h1)
      exact ⟨g.1, g.2, hg⟩
    have hrepg : ∀ g ∈ K, ∀ x, rep (g • x) = rep x := by
      intro g hg x
      have : (⟦g • x⟧ : Quotient (MulAction.orbitRel K (Fin n → Bool))) = ⟦x⟧ :=
        Quotient.sound (MulAction.orbitRel_apply.2 ⟨⟨g, hg⟩, rfl⟩)
      simp only [rep, this]
    choose c hcK hc using hrep
    let F : (Fin n → Bool) → Bool := fun x =>
      if n < 2 * wt x then true else if 2 * wt x < n then false else (c x).2 true
    have hmono : Monotone F := by
      intro x y hxy
      have hsub : (Finset.univ.filter fun i => x i = true) ⊆ (Finset.univ.filter fun i => y i = true) := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        have := hxy i
        rw [hi] at this
        exact Bool.eq_true_of_true_le this
      have hle : wt x ≤ wt y := Finset.card_le_card hsub
      by_cases heq : wt x = wt y
      · have h1 := Finset.eq_of_subset_of_card_le hsub (le_of_eq heq.symm)
        have : x = y := by
          funext i
          have h2 := Finset.ext_iff.1 h1 i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h2
          cases hx : x i <;> cases hy : y i <;> simp_all
        rw [this]
      · have hlt : wt x < wt y := lt_of_le_of_ne hle heq
        simp only [F]
        split_ifs <;> first | exact le_rfl | exact Bool.false_le _ | exact Bool.le_true _ | omega
    refine ⟨⟨F, hmono⟩, fun g hg => (fixed_iff g _).2 fun x => ?_⟩
    show F (g • x) = g.2 (F x)
    have hw := wt_smul g x
    have hwx := wt_le x
    have h2 : (c (g • x)).2 true = g.2 ((c x).2 true) := by
      -- both `c (g • x)` and `g * c x` move the representative to `g • x`
      have h3 : ((g * c x)⁻¹ * c (g • x)) • rep x = rep x := by
        rw [mul_smul, inv_smul_eq_iff, mul_smul, hc x, ← hrepg g hg x, hc (g • x)]
      have h4 : ((g * c x)⁻¹ * c (g • x)).2 = 1 := by
        by_contra hne
        exact hfree _ (K.mul_mem (K.inv_mem (K.mul_mem hg (hcK x))) (hcK _)) hne _ h3
      have h5 : (c (g • x)).2 = g.2 * (c x).2 := by
        rw [Prod.snd_mul, Prod.snd_inv, inv_mul_eq_one] at h4
        rw [← h4]; rfl
      rw [h5]; rfl
    rcases permBool_cases g.2 with h | h
    · rw [if_pos h] at hw
      simp only [F, hw, h2]
      rw [h]; split_ifs <;> rfl
    · have hne : g.2 ≠ 1 := by rw [h]; decide
      rw [if_neg hne] at hw
      simp only [F, hw, h2]
      rw [h]
      split_ifs <;> first | rfl | (exfalso; omega)

end Dedekind
