import Dedekind.Half

/-!
# Groups with isomorphic orbit posets have equally many fixed points

A map `φ` sends each point of the cube to a point with a sign.  If it respects the order, the group `E` and the group `G`, up to the
action of `G`, then `f ↦ f ∘ φ` (with the signs) sends functions fixed by `G` to functions fixed by `E`.
-/

namespace Dedekind

variable {n : ℕ}

/-- a point after a group element -/
def movP (n : ℕ) (w : List (ℕ × ℕ) × Bool) (y : ℕ) : ℕ := negP n w.2 (wP w.1 y)

/-- `f y + s ≤ f y' + s'` for all `f` fixed by the elements `W` -/
def leLit (n : ℕ) (W : Gens) (a b : ℕ × Bool) : Bool :=
  W.any fun w => (w.2 == (a.2 ^^ b.2)) &&
    (if b.2 then b.1 &&& movP n w a.1 == b.1 else movP n w a.1 &&& b.1 == movP n w a.1)

/-- `f y + s = f y' + s'` for all `f` fixed by the elements `W` -/
def eqLit (n : ℕ) (W : Gens) (a b : ℕ × Bool) : Bool :=
  W.any fun w => (w.2 == (a.2 ^^ b.2)) && movP n w a.1 == b.1

def mapOk (n : ℕ) (E G : Gens) (ws : List (List ℕ)) (φ : Array (ℕ × Bool)) (ψ : Array ℕ) : Bool :=
  let W := ws.map fun l => prodW G l
  ws.all (fun l => l.all fun i => decide (i < G.length)) && gensOk n E && gensOk n G &&
  (List.range (2^n)).all (fun x => decide (φ[x]!.1 < 2^n) && decide (ψ[x]! < 2^n) &&
    (eqLit n W φ[ψ[x]!]! (x, false) || eqLit n W φ[ψ[x]!]! (x, true))) &&
  (List.range (2^n)).all (fun x => (List.range n).all fun b => x.testBit b || leLit n W φ[x]! φ[x ^^^ 2^b]!) &&
  E.all fun g => (List.range (2^n)).all fun x => eqLit n W (φ[x]!.1, φ[x]!.2 ^^ g.2) φ[movP n g x]!

/-- a value with a sign -/
def evL (f : D n) (a : ℕ × Bool) : Bool := ev f a.1 ^^ a.2

lemma ev_mov {f : D n} {w : List (ℕ × ℕ) × Bool} (hw : WOk n w.1) (hf : gEl n w • f = f) {y : ℕ} (hy : y < 2^n) :
    ev f (movP n w y) = (ev f y ^^ w.2) := (fix_iff hw f).1 hf y hy

section
variable {W : Gens} {f : D n} (hW : ∀ w ∈ W, WOk n w.1) (hf : ∀ w ∈ W, gEl n w • f = f)
include hW hf

lemma leLit_ev {a b : ℕ × Bool} (ha : a.1 < 2^n) (h : leLit n W a b = true) : evL f a ≤ evL f b := by
  simp only [leLit, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨w, hw, h1, h2⟩ := h
  have e := ev_mov (hW w hw) (hf w hw) ha
  obtain ⟨y, s⟩ := a
  obtain ⟨z, t⟩ := b
  unfold evL
  simp only at h1 h2 e ⊢
  cases t
  · rw [if_neg (by simp), beq_iff_eq] at h2
    have := ev_mono f h2
    rw [e, h1] at this
    simpa using this
  · rw [if_pos rfl, beq_iff_eq] at h2
    have := ev_mono f h2
    rw [e, h1] at this
    revert this
    cases ev f y <;> cases ev f z <;> cases s <;> decide

lemma eqLit_ev {a b : ℕ × Bool} (ha : a.1 < 2^n) (h : eqLit n W a b = true) : evL f a = evL f b := by
  simp only [eqLit, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨w, hw, h1, h2⟩ := h
  have e := ev_mov (hW w hw) (hf w hw) ha
  unfold evL
  rw [← h2, e, h1]
  cases ev f a.1 <;> cases a.2 <;> cases b.2 <;> rfl
end

/-- the number of a point -/
noncomputable def encP (v : Fin n → Bool) : ℕ := ((decEquiv n).symm v).1
lemma encP_lt (v : Fin n → Bool) : encP v < 2^n := ((decEquiv n).symm v).2
lemma encP_dec {x : ℕ} (hx : x < 2^n) : encP (dec n x) = x :=
  congrArg Fin.val ((decEquiv n).symm_apply_apply ⟨x, hx⟩)

lemma movP_lt {w : List (ℕ × ℕ) × Bool} (hw : WOk n w.1) {x : ℕ} (hx : x < 2^n) : movP n w x < 2^n :=
  negP_lt (wP_lt hw hx)

/-- **One inequality from a map.** -/
theorem card_le_of_map {E G : Gens} {ws : List (List ℕ)} {φ : Array (ℕ × Bool)} {ψ : Array ℕ}
    (h : mapOk n E G ws φ ψ = true) :
    Nat.card {f : D n // ∀ g ∈ G, gEl n g • f = f} ≤ Nat.card {f : D n // ∀ g ∈ E, gEl n g • f = f} := by
  simp only [mapOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.mem_range, Bool.or_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hws, hE⟩, hG⟩, hs⟩, hm⟩, hi⟩ := h
  have hW : ∀ w ∈ ws.map fun l => prodW G l, WOk n w.1 := by
    intro w hw
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hw
    exact prodW_wok hG l (hws l hl)
  have hWf : ∀ f : D n, (∀ g ∈ G, gEl n g • f = f) → ∀ w ∈ ws.map fun l => prodW G l, gEl n w • f = f := by
    intro f hf w hw
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hw
    exact gEl_prodW_smul f hf l (hws l hl)
  let F : {f : D n // ∀ g ∈ G, gEl n g • f = f} → {f : D n // ∀ g ∈ E, gEl n g • f = f} := fun f =>
    ⟨⟨fun v => evL f.1 φ[encP v]!, by
      rw [mono_iff]
      intro x hx b hb hxb h1
      simp only [encP_dec hx] at h1
      simp only [encP_dec (xor_two_pow_lt hb hx)]
      have := leLit_ev hW (hWf f.1 f.2) (hs x hx).1.1 ((hm x hx b hb).resolve_left (by simp [hxb]))
      rw [h1] at this
      revert this
      cases evL f.1 φ[x ^^^ 2^b]! <;> decide⟩, by
      intro g hg
      rw [fix_iff (wok_of_gensOk hE g hg)]
      intro x hx
      show evL f.1 φ[encP (dec n (movP n g x))]! = (evL f.1 φ[encP (dec n x)]! ^^ g.2)
      rw [encP_dec hx, encP_dec (movP_lt (wok_of_gensOk hE g hg) hx),
        ← eqLit_ev (a := (φ[x]!.1, φ[x]!.2 ^^ g.2)) hW (hWf f.1 f.2) (hs x hx).1.1 (hi g hg x hx)]
      simp only [evL, Bool.xor_assoc]⟩
  refine Nat.card_le_card_of_injective F fun f f' he => ?_
  have hv : ∀ x < 2^n, evL f.1 φ[x]! = evL f'.1 φ[x]! := by
    intro x hx
    have := congrArg (fun k => k.1.1 (dec n x)) he
    show _
    have h2 : evL f.1 φ[encP (dec n x)]! = evL f'.1 φ[encP (dec n x)]! := this
    rwa [encP_dec hx] at h2
  apply Subtype.ext; apply Subtype.ext; funext v
  have e : dec n (encP v) = v := (decEquiv n).apply_symm_apply v
  rw [← e]
  have hx := encP_lt v
  obtain ⟨⟨_, h1⟩, h2⟩ := hs _ hx
  have h3 := hv _ h1
  have h4 := (hs _ h1).1.1
  show ev f.1 (encP v) = ev f'.1 (encP v)
  rcases h2 with h2 | h2 <;>
  · rw [eqLit_ev hW (hWf f.1 f.2) h4 h2, eqLit_ev hW (hWf f'.1 f'.2) h4 h2] at h3
    simpa [evL] using h3

/-- **Isomorphic orbit posets.** -/
theorem card_transfer {E G : Gens} {ws ws' : List (List ℕ)} {φ φ' : Array (ℕ × Bool)} {ψ ψ' : Array ℕ}
    (h : mapOk n E G ws φ ψ = true) (h' : mapOk n G E ws' φ' ψ' = true) :
    Nat.card {f : D n // ∀ g ∈ E, gEl n g • f = f} = Nat.card {f : D n // ∀ g ∈ G, gEl n g • f = f} :=
  le_antisymm (card_le_of_map h') (card_le_of_map h)

end Dedekind
