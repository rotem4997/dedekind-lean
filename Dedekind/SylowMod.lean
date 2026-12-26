import Dedekind.Sylow

/-!
# Certificates whose fixed-point counts are only known modulo `p ^ k`
-/

namespace Dedekind

open Classical in
/-- `Cert.sound` with congruences in place of equalities for the fixed-point counts -/
theorem Cert.sound_mod (C : Cert) [hp : Fact C.p.Prime] (R : Reps) (ρ : ℤ) (h : C.check R ρ = true)
    (hR : ∀ r ∈ R.toList, Nat.card {f : D C.n // ∀ g ∈ r.1, gEl C.n g • f = f} ≡ r.2 [MOD C.p ^ C.k]) :
    (M C.n : ℤ) ≡ ρ [ZMOD (C.p : ℤ)^C.k] := by
  let F : Gens × ℕ → Gens × ℕ := fun r => (r.1, Nat.card {f : D C.n // ∀ g ∈ r.1, gEl C.n g • f = f})
  let R' : Reps := R.map F
  have hsize : R'.size = R.size := Array.size_map
  have hget : ∀ r < R.size, R'.getD r ([], 0) = F (R.getD r ([], 0)) := by
    intro r hr
    simp [R', Array.getD, hr]
  have hget' : ∀ r, ¬ r < R.size → R'.getD r ([], 0) = R.getD r ([], 0) := by
    intro r hr
    simp [R', Array.getD, hr]
  have h1 : ∀ r, (R'.getD r ([], 0)).1 = (R.getD r ([], 0)).1 := by
    intro r
    by_cases hr : r < R.size
    · rw [hget r hr]
    · rw [hget' r hr]
  have h2 : ∀ r, (R'.getD r ([], 0)).2 ≡ (R.getD r ([], 0)).2 [MOD C.p ^ C.k] := by
    intro r
    by_cases hr : r < R.size
    · rw [hget r hr]
      exact hR _ (by simp [Array.getD, hr])
    · rw [hget' r hr]
  have hfixOk : ∀ E, C.fixOk R' E = C.fixOk R E := by
    intro E
    unfold Cert.fixOk
    cases E.rep with
    | none => rfl
    | some r => simp only [h1, hsize]
  have hfix : ∀ E, Cert.fix R' E ≡ Cert.fix R E [MOD C.p ^ C.k] := by
    intro E
    unfold Cert.fix
    cases E.rep with
    | none => rfl
    | some r => exact h2 r
  refine Cert.sound C R' ρ ?_ ?_
  · unfold Cert.check at h ⊢
    simp only [hfixOk]
    rw [Bool.and_eq_true] at h ⊢
    refine ⟨h.1, ?_⟩
    have h3 := of_decide_eq_true h.2
    apply decide_eq_true
    rw [foldl_sum, zero_add] at h3 ⊢
    have key : ∀ l : List Entry, (l.map fun K => (K.wt % ((C.p ^ C.k : ℕ) : ℤ)) * (Cert.fix R' K : ℤ)).sum ≡
        (l.map fun K => (K.wt % ((C.p ^ C.k : ℕ) : ℤ)) * (Cert.fix R K : ℤ)).sum [ZMOD ((C.p ^ C.k : ℕ) : ℤ)] := by
      intro l
      induction l with
      | nil => rfl
      | cons K l ih =>
        simp only [List.map_cons, List.sum_cons]
        exact Int.ModEq.add (Int.ModEq.mul_left _ (Int.natCast_modEq_iff.2 (hfix K))) ih
    have := (key C.entries.toList).sub_right ρ
    exact Int.emod_eq_zero_of_dvd (Int.modEq_zero_iff_dvd.1 (this.trans (Int.modEq_zero_iff_dvd.2 (Int.dvd_of_emod_eq_zero h3))))
  · intro r hr
    simp only [R', Array.toList_map, List.mem_map] at hr
    obtain ⟨s, -, rfl⟩ := hr
    rfl

end Dedekind
