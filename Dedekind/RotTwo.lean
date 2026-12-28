import Dedekind.RotZeta

/-!
# The program for two and three 3-cycles computes the sum of `count_rot`
-/

namespace Dedekind.Rot

open Finset Dedekind.Gram Dedekind.Grid Dedekind.Collapse Dedekind.Fold

/-! ### The words as automorphisms -/

/-- a word acts on the lattice -/
abbrev pw (w : Word) : E 6 ≃o E 6 := permIso (wPerm 6 w)

lemma pw_apply {w : Word} (hw : WOk 6 w) (z : E 6) (v) : pw w z v = z (dec 6 (wP w (enc v))) := by
  rw [← enc_perm hw, dec_enc]; rfl

lemma enc_pw {w : Word} (hw : WOk 6 w) (v) : enc (dec 6 (wP w (enc v))) = wP w (enc v) := enc_dec (wP_lt (n := 6) hw (enc_lt v))

lemma pw_neg (w : Word) (z : E 6) : neg (pw w z) = pw w (neg z) := rfl

/-- the conditions on `s` -/
structure SW (s : Word) : Prop where
  ok : WOk 6 s
  up : Up s
  cube : ∀ x < 64, wP s (wP s (wP s x)) = x

/-- the conditions on a symmetry -/
structure GW (s g : Word) : Prop where
  ok : WOk 6 g
  up : Up g
  com : (∀ x < 64, wP g (wP s x) = wP s (wP g x)) ∨ ∀ x < 64, wP g (wP s x) = wP s (wP s (wP g x))

section
variable {s : Word} (hs : SW s)
include hs

lemma SW.three (z : E 6) : pw s (pw s (pw s z)) = z := by
  refine OrderHom.ext _ _ (funext fun v => ?_)
  rw [pw_apply hs.ok, pw_apply hs.ok, pw_apply hs.ok, enc_pw hs.ok, enc_pw hs.ok, hs.cube _ (enc_lt v), dec_enc]

lemma SW.symm (z : E 6) : (pw s).symm z = pw s (pw s z) := by
  rw [OrderIso.symm_apply_eq, hs.three]

omit hs in
lemma pw2 {g h : Word} (hg : WOk 6 g) (hh : WOk 6 h) (z : E 6) (v) : pw g (pw h z) v = z (dec 6 (wP h (wP g (enc v)))) := by
  rw [pw_apply hg, pw_apply hh, enc_pw hg]

lemma GW.fix {g : Word} (hg : GW s g) (z : E 6) : pw s (pw g z) = pw g z ↔ pw s z = z := by
  rcases hg.com with h | h
  · have e : pw s (pw g z) = pw g (pw s z) := OrderHom.ext _ _ (funext fun v => by
      rw [pw2 hs.ok hg.ok, pw2 hg.ok hs.ok, h _ (enc_lt v)])
    rw [e, (pw g).injective.eq_iff]
  · have e : pw s (pw g z) = pw g (pw s (pw s z)) := OrderHom.ext _ _ (funext fun v => by
      rw [pw2 hs.ok hg.ok, h _ (enc_lt v), pw_apply hg.ok, pw2 hs.ok hs.ok, enc_pw hg.ok])
    rw [e, (pw g).injective.eq_iff]
    constructor
    · intro h1
      have := congrArg (pw s) h1
      rw [hs.three] at this; exact this.symm
    · intro h1; rw [h1, h1]

/-- the largest fixed element below `z` -/
noncomputable def flr (s : Word) (z : E 6) : E 6 := z ⊓ (pw s z ⊓ pw s (pw s z))

lemma flr_fix (z : E 6) : pw s (flr s z) = flr s z := by
  unfold flr
  rw [map_inf, map_inf, hs.three]
  ac_rfl

omit hs in
lemma le_flr {e z : E 6} (he : pw s e = e) : e ≤ flr s z ↔ e ≤ z := by
  refine ⟨fun h => h.trans inf_le_left, fun h => ?_⟩
  have h1 : e ≤ pw s z := by have := (pw s).monotone h; rwa [he] at this
  have h2 : e ≤ pw s (pw s z) := by have := (pw s).monotone h1; rwa [he] at this
  exact le_inf h (le_inf h1 h2)

lemma IsM.fl {m : UInt64} {z : E 6} (h : IsM m z) : IsM (flM s m) (flr s z) := by
  have h1 := h.perm hs.ok hs.up
  have := (h.inf h1).inf (h1.perm hs.ok hs.up)
  rwa [inf_assoc] at this

lemma IsM.c {m : UInt64} {z : E 6} (h : IsM m z) : IsM (cM s m) (neg z ⊓ (pw s).symm (neg z)) := by
  rw [hs.symm]
  exact h.dual.inf ((h.dual.perm hs.ok hs.up).perm hs.ok hs.up)

lemma IsM.w {m : UInt64} {z : E 6} (h : IsM m z) : IsM (Fold.wM s m) (neg (z ⊔ pw s z)) :=
  (h.sup (h.perm hs.ok hs.up)).dual

end

/-! ### What the checks give -/

lemma mem_of_lt {α : Type} [Inhabited α] {a : Array α} {i : ℕ} (h : i < a.size) : a[i]! ∈ a.toList := by
  rw [getElem!_pos a i h]; exact Array.getElem_mem_toList _

lemma all_get {α : Type} [Inhabited α] {a : Array α} {f : α → Bool} (h : a.all f = true) {i : ℕ} (hi : i < a.size) : f a[i]! = true := by
  have := Array.all_eq_true_iff_forall_mem.1 h
  exact this _ (by simpa using mem_of_lt hi)

lemma wP_eq (w : Word) (x : ℕ) : wQ w x = wP w x := rfl

lemma words_spec {s : Word} {Gc Gn : Array Word} (h : wordsOk s Gc Gn = true) : SW s ∧
    (∀ i < Gc.size, WOk 6 Gc[i]! ∧ Up Gc[i]! ∧ ∀ x < 64, wP Gc[i]! (wP s x) = wP s (wP Gc[i]! x)) ∧ ∀ i < Gn.size, GW s Gn[i]! := by
  unfold wordsOk at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  refine ⟨⟨wordOk_iff.1 h1, fun t ht => ?_, ?_⟩, fun i hi => ?_, fun i hi => ?_⟩
  · exact of_decide_eq_true (List.all_eq_true.1 h2 t ht)
  · simpa [wP_eq] using h3
  · have := all_get h4 hi
    simp only [Bool.and_eq_true] at this
    obtain ⟨⟨a1, a2⟩, a3⟩ := this
    refine ⟨wordOk_iff.1 a1, fun t ht => of_decide_eq_true (List.all_eq_true.1 a2 t ht), ?_⟩
    simpa [wP_eq] using a3
  · have := all_get h5 hi
    simp only [Bool.and_eq_true, Bool.or_eq_true] at this
    obtain ⟨⟨a1, a2⟩, a3⟩ := this
    refine ⟨wordOk_iff.1 a1, fun t ht => of_decide_eq_true (List.all_eq_true.1 a2 t ht), ?_⟩
    simpa [wP_eq] using a3

section
variable {N : ℕ} {s : Word} {Gc Gn : Array Word} {d : Dat}

/-- the accepted data -/
structure DOk (N : ℕ) (s : Word) (Gc Gn : Array Word) (d : Dat) : Prop where
  L : LOk d.A N
  X : ∀ f < d.X.size, d.X[f]! < N ∧ pw s (Ψ d.A d.X[f]!) = Ψ d.A d.X[f]! ∧ d.fl[d.X[f]!]! = f
  cl : ∀ f < d.X.size, d.kx[f]! < d.Rk.size ∧ d.gx[f]! < Gn.size ∧ d.Rk[d.kx[f]!]! < d.X.size ∧
    pw Gn[d.gx[f]!]! (Ψ d.A d.X[f]!) = Ψ d.A d.X[d.Rk[d.kx[f]!]!]!
  st0 : d.st[0]! = 0
  stN : d.st[d.X.size]! = N
  Clt : ∀ c < d.C.size, d.C[c]! < N
  st : ∀ f < d.X.size, d.st[f]! ≤ d.st[f + 1]! ∧ ∀ k < d.st[f + 1]! - d.st[f]!, d.fl[d.st[f]! + k]! = f
  gu : ∀ q < d.gw.size, d.gw[q]! < N ∧ ∀ i < d.gu[q]!.size, (d.gu[q]!)[i]! < N ∧
    Ψ d.A d.gw[q]! = neg (Ψ d.A (d.gu[q]!)[i]! ⊔ pw s (Ψ d.A (d.gu[q]!)[i]!))
  fl : ∀ t < N, d.fl[t]! < d.X.size ∧ Ψ d.A d.X[d.fl[t]!]! = flr s (Ψ d.A t)
  c : ∀ t < N, d.cid[t]! < d.C.size ∧ d.C[d.cid[t]!]! < N ∧
    Ψ d.A d.C[d.cid[t]!]! = neg (Ψ d.A t) ⊓ (pw s).symm (neg (Ψ d.A t))
  r : ∀ t < N, d.ru[t]! < Gc.size ∧ d.gp[t]! < d.gw.size ∧ d.gs[t]! < d.gu[d.gp[t]!]!.size ∧
    Ψ d.A (d.gu[d.gp[t]!]!)[d.gs[t]!]! = pw Gc[d.ru[t]!]! (Ψ d.A t)

lemma dOk (hw : wordsOk s Gc Gn = true) (h : datOk N s Gc Gn d = true) (hN : Fintype.card (E 6) = N) : DOk N s Gc Gn d := by
  obtain ⟨hs, hc, hn⟩ := words_spec hw
  unfold datOk at h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true, List.mem_range, pall_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h8⟩, h6⟩, h7⟩ := h
  have L := lok h1 hN
  refine ⟨L, fun f hf => ?_, fun f hf => ?_, h3, h4, fun c hc => of_decide_eq_true (all_get h8 hc), h5, fun q hq => ?_, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · obtain ⟨⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, a7⟩ := h2 f hf
    have m := L.isM _ a1
    exact ⟨a1, (m.perm hs.ok hs.up).inj (by rw [a2]; exact m), a3⟩
  · obtain ⟨⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, a7⟩ := h2 f hf
    have g := hn _ a5
    refine ⟨a4, a5, a6, ?_⟩
    rw [← a7]
    exact (L.get ((L.isM _ a1).perm g.ok g.up)).2.1.symm
  · obtain ⟨a1, a2⟩ := h6 q hq
    refine ⟨a1, fun i hi => ?_⟩
    have := all_get a2 hi
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at this
    refine ⟨this.1, ?_⟩
    rw [← this.2]
    exact (L.get ((L.isM _ this.1).w hs)).2.1
  · obtain ⟨⟨⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, a7⟩, a8⟩ := h7 t ht
    refine ⟨a1, ?_⟩
    rw [a2]; exact (L.get ((L.isM _ ht).fl hs)).2.1
  · obtain ⟨⟨⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, a7⟩, a8⟩ := h7 t ht
    have g := L.get ((L.isM _ ht).c hs)
    refine ⟨a3, ?_⟩
    rw [a4]; exact ⟨g.1, g.2.1⟩
  · obtain ⟨⟨⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, a7⟩, a8⟩ := h7 t ht
    obtain ⟨g1, g2, -⟩ := hc _ a5
    refine ⟨a5, a6, a7, ?_⟩
    rw [a8]; exact (L.get ((L.isM _ ht).perm g1 g2)).2.1

variable (O : DOk N s Gc Gn d) (hs : SW s)
include O

open Classical in
/-- sums over the fixed elements -/
lemma DOk.fixsum (hs : SW s) (F : E 6 → ℕ) : ∑ e : E 6, (if pw s e = e then F e else 0) = ∑ f ∈ range d.X.size, F (Ψ d.A d.X[f]!) := by
  rw [← sum_filter]
  refine (sum_nbij (fun f => Ψ d.A d.X[f]!) (fun f hf => ?_) (fun f hf f' hf' e => ?_) (fun z hz => ?_) fun _ _ => rfl).symm
  · simpa using (O.X f (mem_range.1 hf)).2.1
  · have hf : f < d.X.size := by simpa using hf
    have hf' : f' < d.X.size := by simpa using hf'
    rw [← (O.X f hf).2.2, ← (O.X f' hf').2.2, O.L.inj (O.X f hf).1 (O.X f' hf').1 e]
  · obtain ⟨t, ht, rfl⟩ := O.L.surj z
    have hz : pw s (Ψ d.A t) = Ψ d.A t := by simpa using hz
    obtain ⟨a1, a2⟩ := O.fl t ht
    refine ⟨d.fl[t]!, by simpa using a1, ?_⟩
    show Ψ d.A d.X[d.fl[t]!]! = _
    rw [a2]; unfold flr; rw [hz, hz, inf_idem, inf_idem]

/-- a value of `A`, moved to the representative of its class -/
lemma DOk.move (hs : SW s) (hn : ∀ i < Gn.size, GW s Gn[i]!) {t : ℕ} (ht : t < N) (y : E 6) : A (pw s) (Ψ d.A t) y =
    A (pw s) (Ψ d.A d.X[d.Rk[d.kx[d.fl[t]!]!]!]!) (pw Gn[d.gx[d.fl[t]!]!]! y) := by
  obtain ⟨a1, a2⟩ := O.fl t ht
  obtain ⟨-, b2, -, b4⟩ := O.cl _ a1
  rw [← b4, A_iso _ (GW.fix hs (hn _ b2)), a2]
  exact A_key inf_le_left (fun e he h => (le_flr he).2 h) y

end

/-! ### Loops -/

lemma modify_get {W : Array ℕ} {q x : ℕ} (f : ℕ → ℕ) (hq : q < W.size) : (W.modify q f)[x]! = if x = q then f W[q]! else W[x]! := by
  by_cases hx : x < W.size
  · rw [getElem!_pos _ x (by simpa using hx), Array.getElem_modify, getElem!_pos W x hx]
    by_cases h : x = q
    · subst h; simp [getElem!_pos W x hx]
    · rw [if_neg (Ne.symm h), if_neg h]
  · rw [getElem!_neg _ x (by simpa using hx), getElem!_neg W x hx, if_neg (by rintro rfl; exact hx hq)]

lemma addW_get (P : ByteArray) (T RA RB l h c : Array ℕ) : ∀ (k i : ℕ) (W : Array ℕ), (∀ j < k, c[i + j]! < W.size) →
    (addW P T RA RB l h c k i W).size = W.size ∧ ∀ q, (addW P T RA RB l h c k i W)[q]! =
      W[q]! + ∑ j ∈ range k, if c[i + j]! = q then bget P T[RB[h[i + j]!]! + RA[l[i + j]!]!]! else 0
  | 0, i, W, _ => ⟨rfl, fun q => by simp [addW]⟩
  | k + 1, i, W, hc => by
    rw [addW]
    have h0 : c[i]! < W.size := hc 0 (by omega)
    obtain ⟨h1, h2⟩ := addW_get P T RA RB l h c k (i + 1) (W.modify c[i]! (· + bget P T[RB[h[i]!]! + RA[l[i]!]!]!)) (fun j hj => by
      rw [Array.size_modify, add_assoc, add_comm 1 j]; exact hc (j + 1) (by omega))
    refine ⟨by rw [h1, Array.size_modify], fun q => ?_⟩
    rw [h2, modify_get _ h0, sum_range_succ']
    simp only [add_zero, add_assoc, add_comm 1]
    by_cases h3 : q = c[i]!
    · subst h3; simp only [if_true]; ring
    · rw [if_neg h3, if_neg (Ne.symm h3)]; ring

lemma dotW_eq (P : ByteArray) (T RA RB l h W : Array ℕ) (k i a : ℕ) : dotW P T RA RB l h W k i a =
    a + ∑ j ∈ range k, W[i + j]! * bget P T[RB[h[i + j]!]! + RA[l[i + j]!]!]! := by
  induction k generalizing i a with
  | zero => simp [dotW]
  | succ k ih =>
    rw [dotW, ih, sum_range_succ']
    simp only [add_zero, add_assoc, add_comm 1]
    ring

/-- sums over blocks -/
lemma sum_blocks {st : ℕ → ℕ} (H : ℕ → ℕ) (h0 : st 0 = 0) : ∀ (k : ℕ), (∀ f < k, st f ≤ st (f + 1)) →
    ∑ f ∈ range k, ∑ m ∈ range (st (f + 1) - st f), H (st f + m) = ∑ t ∈ range (st k), H t
  | 0, _ => by simp [h0]
  | k + 1, h => by
    rw [sum_range_succ, sum_blocks H h0 k fun f hf => h f (by omega), ← sum_range_add, Nat.add_sub_cancel' (h k (by omega))]

lemma allW_get (d : Dat) (Tb : Array ByteArray) (rw' : Array (Array ℕ × Array ℕ)) (xl xh : Array ℕ) : ∀ (k f : ℕ) (W : Array ℕ),
    (∀ j < k, ∀ m < d.st[f + j + 1]! - d.st[f + j]!, d.cid[d.st[f + j]! + m]! < W.size) →
    (allW d Tb rw' xl xh k f W).size = W.size ∧ ∀ q, (allW d Tb rw' xl xh k f W)[q]! =
      W[q]! + ∑ j ∈ range k, ∑ m ∈ range (d.st[f + j + 1]! - d.st[f + j]!), if d.cid[d.st[f + j]! + m]! = q then
        bget Tb[d.kx[f + j]!]! d.A.T[(rw'[d.gx[f + j]!]!).2[xh[d.st[f + j]! + m]!]! + (rw'[d.gx[f + j]!]!).1[xl[d.st[f + j]! + m]!]!]! else 0
  | 0, f, W, _ => ⟨rfl, fun q => by simp [allW]⟩
  | k + 1, f, W, hc => by
    rw [allW]
    obtain ⟨a1, a2⟩ := addW_get Tb[d.kx[f]!]! d.A.T (rw'[d.gx[f]!]!).1 (rw'[d.gx[f]!]!).2 xl xh d.cid (d.st[f + 1]! - d.st[f]!)
      d.st[f]! W (hc 0 (by omega))
    obtain ⟨h1, h2⟩ := allW_get d Tb rw' xl xh k (f + 1) _ (fun j hj => by
      rw [a1, add_assoc f 1 j, add_comm 1 j]; exact hc (j + 1) (by omega))
    refine ⟨h1.trans a1, fun q => ?_⟩
    rw [h2, a2, sum_range_succ']
    simp only [add_zero, add_assoc, add_comm 1]
    ring_nf

/-! ### The tables -/

open Classical in
/-- the part of `A_sum` that depends on `w` only through the largest fixed element below it -/
noncomputable def inn (s : Word) (u w : E 6) : ℕ := ∑ e : E 6, if e ≤ w then (if pw s e = e then ∑ e' : E 6, (if e ≤ e' then
  (if pw s e' = e' ∧ e' ≤ u then 1 else 0) else 0) else 0) else 0

lemma inn_flr {s : Word} (u w : E 6) : inn s u (flr s w) = inn s u w := by
  classical
  unfold inn
  refine sum_congr rfl fun e _ => ?_
  by_cases h : pw s e = e
  · exact if_congr (le_flr h) rfl rfl
  · simp [h]

section
variable {N : ℕ} {s : Word} {Gc Gn : Array Word} {d : Dat} (O : DOk N s Gc Gn d) (hs : SW s)
include O hs

lemma DOk.gm {r k : ℕ} (hr : r < d.X.size) (hk : k < d.X.size) :
    (gmT (d.X.map d.A.msk) (d.X.map d.A.msk)[r]!)[k]! = inn s (Ψ d.A d.X[r]!) (Ψ d.A d.X[k]!) % 243 := by
  classical
  have hY : ∀ f < d.X.size, IsM (d.X.map d.A.msk)[f]! (Ψ d.A d.X[f]!) := fun f hf => by
    rw [get_map _ _ hf]; exact O.L.isM _ (O.X f hf).1
  have hz : (d.X.map d.A.msk).size = d.X.size := by simp
  unfold gmT
  simp only
  rw [ofFn_get _ (hz.symm ▸ hk)]
  simp only [sumTo_eq, hz]
  congr 1
  unfold inn
  have e := O.fixsum hs fun e => if e ≤ Ψ d.A d.X[k]! then ∑ e' : E 6, (if e ≤ e' then
    (if pw s e' = e' ∧ e' ≤ Ψ d.A d.X[r]! then 1 else 0) else 0) else 0
  refine Eq.trans (sum_congr rfl fun a ha => ?_) (e.symm.trans (sum_congr rfl fun e _ => by split_ifs <;> rfl))
  have ha := mem_range.1 ha
  refine if_congr ((hY a ha).le (hY k hk)) ?_ rfl
  rw [ofFn_get _ (hz.symm ▸ ha)]
  simp only [hz]
  have e2 := O.fixsum hs fun e' => if Ψ d.A d.X[a]! ≤ e' ∧ e' ≤ Ψ d.A d.X[r]! then 1 else 0
  refine Eq.trans ?_ (e2.symm.trans (sum_congr rfl fun e' _ => by split_ifs <;> simp_all))
  split_ifs with h
  · refine sum_congr rfl fun b hb => ?_
    have hb := mem_range.1 hb
    exact if_congr (by rw [Bool.and_eq_true, (hY a ha).le (hY b hb), (hY b hb).le (hY r hr)]) rfl rfl
  · refine (sum_eq_zero fun b hb => if_neg fun hc => h ?_).symm
    exact ((hY a ha).le (hY r hr)).2 (hc.1.trans hc.2)

lemma DOk.tab {S : Array ℕ} (hS : SOk true d.A.D S) {r t : ℕ} (hr : r < d.X.size) (ht : t < N) :
    bget (tabA d (d.X.map d.A.msk) S r) t ≡ A (pw s) (Ψ d.A d.X[r]!) (Ψ d.A t) [MOD 243] := by
  classical
  unfold tabA
  simp only
  rw [bget_crow _ (O.L.eqN.symm ▸ ht)]
  refine (Nat.mod_modEq _ _).trans ?_
  refine (zetaC_get hS hS (g := fun i j => if leB true d.A.D[i]! d.A.D[j]! = true then
    inn s (Ψ d.A d.X[r]!) (Ψ d.A d.A.T[j * d.A.D.size + i]!) else 0) (fun j hj i hi => ?_) (O.L.lo t ht) (O.L.hi t ht)).trans ?_
  · rw [ofFn_get _ hj, bget_crow _ hi]
    refine (Nat.mod_modEq _ _).trans ?_
    split_ifs with hv
    · obtain ⟨t', ht', rfl, rfl⟩ := O.L.valid hi hj hv
      rw [O.L.T_get ht', O.gm hs hr (O.fl t' ht').1, (O.fl t' ht').2, inn_flr]
      exact Nat.mod_modEq _ _
    · rfl
  · rw [O.L.below _ ht, A_sum]
    exact congrArg (· % 243) (sum_congr rfl fun w _ => by unfold inn; congr!)

end

/-! ### The main sum -/

section
variable {N : ℕ} {s : Word} {Gc Gn : Array Word} {d : Dat} (O : DOk N s Gc Gn d) (hs : SW s) (hn : ∀ i < Gn.size, GW s Gn[i]!)
include O hs hn

omit O hs hn in
lemma Tb_get {S : Array ℕ} {k : ℕ} (hk : k < d.Rk.size) : (mkAux d Gn S).Tb[k]! = tabA d (d.X.map d.A.msk) S d.Rk[k]! := by
  have : (mkAux d Gn S).Tb = parr d.Rk.size fun k => tabA d (d.X.map d.A.msk) S d.Rk[k]! := rfl
  rw [this, parr_get _ hk]

/-- one lookup: the value `A z (z ⊓ w)` for `z = Ψ t` -/
lemma DOk.look {S : Array ℕ} (hS : SOk true d.A.D S) {t t' : ℕ} (ht : t < N) (ht' : t' < N) {m : UInt64} {w : E 6} (hm : IsM m w) :
    bget (mkAux d Gn S).Tb[d.kx[d.fl[t]!]!]! d.A.T[(rowB d.A (permM Gn[d.gx[d.fl[t]!]!]! m))[hiP d.A (permM Gn[d.gx[d.fl[t]!]!]! (d.A.msk t'))]! +
      (rowA d.A (permM Gn[d.gx[d.fl[t]!]!]! m))[loP d.A (permM Gn[d.gx[d.fl[t]!]!]! (d.A.msk t'))]!]! ≡ A (pw s) (Ψ d.A t) (Ψ d.A t' ⊓ w) [MOD 243] := by
  obtain ⟨a1, -⟩ := O.fl t ht
  obtain ⟨b1, b2, b3, -⟩ := O.cl _ a1
  have G : GW s Gn[d.gx[d.fl[t]!]!]! := hn _ b2
  have m1 := (O.L.isM _ ht').perm G.ok G.up
  have m2 := hm.perm G.ok G.up
  rw [O.L.meet m1 m2]
  obtain ⟨c1, c2, -⟩ := O.L.get (m1.inf m2)
  rw [Tb_get b1]
  refine (O.tab hs hS b3 c1).trans ?_
  rw [c2, ← map_inf, ← O.move hs hn ht]

/-- the values for one group of representatives -/
lemma DOk.grp {S : Array ℕ} (hS : SOk true d.A.D S) {q i : ℕ} (hq : q < d.gw.size) (hi : i < d.gu[q]!.size) :
    (grpV d (mkAux d Gn S).gn (mkAux d Gn S).Tb (mkAux d Gn S).xl (mkAux d Gn S).xh (mkAux d Gn S).Cl (mkAux d Gn S).Ch q)[i]! ≡
      hh (pw s) neg (Ψ d.A (d.gu[q]!)[i]!) [MOD 243] := by
  classical
  obtain ⟨w1, w2⟩ := O.gu q hq
  obtain ⟨u1, u2⟩ := w2 i hi
  have mw := O.L.isM _ w1
  unfold grpV
  simp only
  rw [get_map _ _ hi]
  refine (Nat.mod_modEq _ _).trans ?_
  rw [dotW_eq, zero_add]
  simp only [zero_add]
  generalize hrw : (mkAux d Gn S).gn.map (fun g => (rowA d.A (permM g (d.A.msk d.gw[q]!)), rowB d.A (permM g (d.A.msk d.gw[q]!)))) = rw'
  have hcid : ∀ j < d.X.size, ∀ m < d.st[0 + j + 1]! - d.st[0 + j]!, d.cid[d.st[0 + j]! + m]! < (Array.replicate d.C.size 0).size := by
    intro j hj m hm
    rw [zero_add] at hm ⊢
    rw [Array.size_replicate]
    refine (O.c _ ?_).1
    have h1 : ∀ k ≤ d.X.size, ∀ j < k, d.st[j + 1]! ≤ d.st[k]! := by
      intro k
      induction k with
      | zero => intro _ j hj; omega
      | succ k ih =>
        intro hk j hj
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | h
        · exact (ih (by omega) j h).trans (O.st k (by omega)).1
        · rw [h]
    have := h1 _ le_rfl j hj
    rw [O.stN] at this
    omega
  obtain ⟨z1, z2⟩ := allW_get d (mkAux d Gn S).Tb rw' (mkAux d Gn S).xl (mkAux d Gn S).xh d.X.size 0 (Array.replicate d.C.size 0) hcid
  rw [Array.size_replicate] at z1
  -- the collected values
  have hW : ∀ c < d.C.size, ((allW d (mkAux d Gn S).Tb rw' (mkAux d Gn S).xl (mkAux d Gn S).xh d.X.size 0 (Array.replicate d.C.size 0)).map (· % 243))[c]! ≡
      ∑ t ∈ range N, (if d.cid[t]! = c then A (pw s) (Ψ d.A t) (Ψ d.A t ⊓ Ψ d.A d.gw[q]!) else 0) [MOD 243] := by
    intro c hc
    rw [get_map _ _ (z1.symm ▸ hc), z2]
    refine (Nat.mod_modEq _ _).trans ?_
    have e0 : (Array.replicate d.C.size 0)[c]! = 0 := by rw [getElem!_pos _ c (by simpa using hc)]; simp
    rw [e0, zero_add]
    simp only [zero_add]
    have eb := sum_blocks (st := fun f => d.st[f]!) (fun t => if d.cid[t]! = c then A (pw s) (Ψ d.A t) (Ψ d.A t ⊓ Ψ d.A d.gw[q]!) else 0)
      O.st0 d.X.size fun f hf => (O.st f hf).1
    simp only [O.stN] at eb
    rw [← eb]
    refine sum_modEq fun f hf => sum_modEq fun m hm => ?_
    have hf := mem_range.1 hf
    have hm := mem_range.1 hm
    have hlt : d.st[f]! + m < N := by
      have := hcid f hf m (by simpa using hm)
      have h1 : ∀ k ≤ d.X.size, ∀ j < k, d.st[j + 1]! ≤ d.st[k]! := by
        intro k
        induction k with
        | zero => intro _ j hj; omega
        | succ k ih =>
          intro hk j hj
          rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | h
          · exact (ih (by omega) j h).trans (O.st k (by omega)).1
          · rw [h]
      have := h1 _ le_rfl f hf
      rw [O.stN] at this
      omega
    have hfl := (O.st f hf).2 m hm
    generalize d.st[f]! + m = t at hlt hfl
    subst hfl
    split_ifs with hc'
    · have g1 := (O.cl _ hf).2.1
      have r1 : rw'[d.gx[d.fl[t]!]!]! = (rowA d.A (permM Gn[d.gx[d.fl[t]!]!]! (d.A.msk d.gw[q]!)), rowB d.A (permM Gn[d.gx[d.fl[t]!]!]! (d.A.msk d.gw[q]!))) := by
        rw [← hrw]; exact get_map _ _ g1
      have r2 : (mkAux d Gn S).xl[t]! = loP d.A (permM Gn[d.gx[d.fl[t]!]!]! (d.A.msk t)) := ofFn_get _ (O.L.eqN.symm ▸ hlt)
      have r3 : (mkAux d Gn S).xh[t]! = hiP d.A (permM Gn[d.gx[d.fl[t]!]!]! (d.A.msk t)) := ofFn_get _ (O.L.eqN.symm ▸ hlt)
      rw [r1, r2, r3]
      exact O.look hs hn hS hlt hlt mw
    · rfl
  -- the scalar product
  have hB : ∀ c < d.C.size, bget (mkAux d Gn S).Tb[d.kx[d.fl[(d.gu[q]!)[i]!]!]!]!
      d.A.T[(rowB d.A (permM (mkAux d Gn S).gn[d.gx[d.fl[(d.gu[q]!)[i]!]!]!]! (d.A.msk (d.gu[q]!)[i]!)))[((mkAux d Gn S).Ch[d.gx[d.fl[(d.gu[q]!)[i]!]!]!]!)[c]!]! +
        (rowA d.A (permM (mkAux d Gn S).gn[d.gx[d.fl[(d.gu[q]!)[i]!]!]!]! (d.A.msk (d.gu[q]!)[i]!)))[((mkAux d Gn S).Cl[d.gx[d.fl[(d.gu[q]!)[i]!]!]!]!)[c]!]!]! ≡
      A (pw s) (Ψ d.A (d.gu[q]!)[i]!) (Ψ d.A (d.gu[q]!)[i]! ⊓ Ψ d.A d.C[c]!) [MOD 243] := by
    intro c hc
    have g1 := (O.cl _ (O.fl _ u1).1).2.1
    have r2 : ((mkAux d Gn S).Cl[d.gx[d.fl[(d.gu[q]!)[i]!]!]!]!)[c]! = loP d.A (permM Gn[d.gx[d.fl[(d.gu[q]!)[i]!]!]!]! (d.A.msk d.C[c]!)) := by
      have : (mkAux d Gn S).Cl[d.gx[d.fl[(d.gu[q]!)[i]!]!]!]! = d.C.map fun c => loP d.A (permM Gn[d.gx[d.fl[(d.gu[q]!)[i]!]!]!]! (d.A.msk c)) :=
        get_map _ _ g1
      rw [this, get_map _ _ hc]
    have r3 : ((mkAux d Gn S).Ch[d.gx[d.fl[(d.gu[q]!)[i]!]!]!]!)[c]! = hiP d.A (permM Gn[d.gx[d.fl[(d.gu[q]!)[i]!]!]!]! (d.A.msk d.C[c]!)) := by
      have : (mkAux d Gn S).Ch[d.gx[d.fl[(d.gu[q]!)[i]!]!]!]! = d.C.map fun c => hiP d.A (permM Gn[d.gx[d.fl[(d.gu[q]!)[i]!]!]!]! (d.A.msk c)) :=
        get_map _ _ g1
      rw [this, get_map _ _ hc]
    rw [r2, r3, inf_comm]
    exact O.look hs hn hS u1 (O.Clt c hc) (O.L.isM _ u1)
  refine (sum_modEq fun c hc => (hW c (mem_range.1 hc)).mul (hB c (mem_range.1 hc))).trans ?_
  -- exchange the sums
  refine congrArg (· % 243) ?_
  unfold hh
  rw [O.L.sum]
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun t ht => ?_
  have ht := mem_range.1 ht
  obtain ⟨c1, c2, c3⟩ := O.c t ht
  rw [sum_eq_single d.cid[t]! (fun c _ hc => by rw [if_neg (Ne.symm hc), zero_mul]) (fun h => absurd (mem_range.2 c1) h), if_pos rfl, c3, u2,
    mul_comm]

end

theorem card_rotTwo {s : Word} {Gc Gn : Array Word} {N v : ℕ} (h : rotTwo s Gc Gn N = some v) (hN : Fintype.card (E 6) = N) :
    ∃ σ : E 6 ≃o E 6, σ = pw s ∧ Nat.card {g : (Fin 4 → Bool) →o E 6 // Eqv σ g} ≡ v [MOD 243] := by
  unfold rotTwo at h
  simp only at h
  generalize mkDat s Gc Gn = d at h
  generalize mkStC d.A.D (posOf d.A.H) = S at h
  split_ifs at h with hl
  simp only [Bool.and_eq_true] at hl
  obtain ⟨⟨h1, h2⟩, h3⟩ := hl
  obtain ⟨hs, hc, hn⟩ := words_spec h1
  have O := dOk h1 h2 hN
  have hS := sOk h3
  simp only [Option.some.injEq] at h
  refine ⟨pw s, rfl, ?_⟩
  rw [count_rot (pw s) hs.three (δ := neg) neg_neg' (fun _ _ h => neg_le h) (fun _ => rfl), ← h]
  refine Nat.ModEq.trans (Nat.ModEq.symm ?_) (Nat.mod_modEq _ _).symm
  rw [sumTo_eq]
  show _ ≡ ∑ u : E 6, hh (pw s) neg u [MOD 243]
  rw [O.L.sum]
  refine sum_modEq fun t ht => ?_
  obtain ⟨r1, r2, r3, r4⟩ := O.r t (mem_range.1 ht)
  unfold mainV
  rw [parr_get _ r2]
  refine (O.grp hs hn hS r2 r3).trans ?_
  obtain ⟨g1, -, g3⟩ := hc _ r1
  rw [r4, hh_iso]
  · intro z
    exact OrderHom.ext _ _ (funext fun v => by rw [pw2 hs.ok g1, pw2 g1 hs.ok, g3 _ (enc_lt v)])
  · intro z; rfl

end Dedekind.Rot
